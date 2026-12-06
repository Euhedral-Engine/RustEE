use euhedral_core::frames::Failure;
use euhedral_core::generics::{AbstractExecutor, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;

use super::*;

struct Owner {
    station: Station<Owner>,
}

impl Drive for Owner {
    type Event = u32;

    fn station(&self) -> &Station<Self> {
        &self.station
    }

    fn run(self: &Arc<Self>, _event: u32) {}
}

impl LatticeSource for Owner {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.station.add_downstream(self.clone(), downstream);
    }

    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        0
    }

    fn request(&self, demand: u64) {
        self.station.request(demand);
    }

    fn complete(&self) {
        self.station.complete();
    }

    fn is_complete(&self) -> bool {
        self.station.is_complete()
    }
}

#[test]
fn posts_are_unordered_and_routed_by_hashes_of_their_own() {
    let owner = Arc::new_cyclic(|me| Owner {
        station: Station::new(me.clone(), Clock::wall()),
    });
    let first = Post::new(owner.clone(), 1);
    let second = Post::new(owner.clone(), 2);
    assert!(!first.header().is_ordered(), "a post must be unordered");
    assert!(!second.header().is_ordered(), "a post must be unordered");
    assert_ne!(
        first.header().routing_hash(),
        second.header().routing_hash(),
        "two posts must not share a routing hash"
    );
}

#[test]
fn two_stations_spread_key_frame_routing_hashes() {
    const PUSHES: usize = 8;

    struct Capture {
        producer: Producer<FrameBox, Multi>,
    }

    impl LatticeTerminal for Capture {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for Capture {
        fn push(&self, frame: FrameBox) {
            let _ = self.producer.offer(frame);
        }

        fn on_complete(&self) {}

        fn on_error(&self, _error: Failure) {}
    }

    let a = Arc::new_cyclic(|me| Owner {
        station: Station::new(me.clone(), Clock::wall()),
    });
    let b = Arc::new_cyclic(|me| Owner {
        station: Station::new(me.clone(), Clock::wall()),
    });
    let qa = MpscQueue::<FrameBox>::with_pool(16, 2);
    let qb = MpscQueue::<FrameBox>::with_pool(16, 2);
    let mut rx_a = qa.consumer();
    let mut rx_b = qb.consumer();
    let cap_a = Arc::new(Capture {
        producer: qa.producer(),
    });
    let cap_b = Arc::new(Capture {
        producer: qb.producer(),
    });
    a.clone().add_downstream(cap_a);
    b.clone().add_downstream(cap_b);

    let mut seq_a = Vec::with_capacity(PUSHES);
    let mut seq_b = Vec::with_capacity(PUSHES);
    let mut id_a = None;
    let mut id_b = None;

    for _ in 0..PUSHES {
        // Running a key frame drains its inbox, so each round has an event of its own.
        a.station.post(1);
        b.station.post(2);
        a.request(1);
        b.request(1);
        let fa = rx_a.poll().expect("station A pushed its key frame");
        let fb = rx_b.poll().expect("station B pushed its key frame");
        assert!(rx_a.poll().is_none());
        assert!(rx_b.poll().is_none());

        assert!(!fa.header().is_ordered(), "key frame must be unordered");
        assert!(!fb.header().is_ordered(), "key frame must be unordered");
        assert_ne!(fa.header().id_hash(), 0);
        assert_ne!(fb.header().id_hash(), 0);
        if let Some(expected) = id_a {
            assert_eq!(fa.header().id_hash(), expected);
        } else {
            id_a = Some(fa.header().id_hash());
        }
        if let Some(expected) = id_b {
            assert_eq!(fb.header().id_hash(), expected);
        } else {
            id_b = Some(fb.header().id_hash());
        }
        seq_a.push(fa.header().routing_hash());
        seq_b.push(fb.header().routing_hash());

        // Running a key frame homes it.
        DefaultExecutor::new().run(fa);
        DefaultExecutor::new().run(fb);
    }

    assert_ne!(
        id_a.unwrap(),
        id_b.unwrap(),
        "distinct stations must not share a key-frame id hash"
    );
    for k in 0..PUSHES {
        assert_ne!(seq_a[k], seq_b[k], "two stations collided on push {k}");
    }
    for k in 1..PUSHES {
        assert_ne!(
            seq_a[k - 1],
            seq_a[k],
            "station A must advance routing hash"
        );
        assert_ne!(
            seq_b[k - 1],
            seq_b[k],
            "station B must advance routing hash"
        );
    }
    let first_xor = seq_a[0] ^ seq_b[0];
    assert!(
        (1..PUSHES).any(|k| (seq_a[k] ^ seq_b[k]) != first_xor),
        "routing hashes across stations must not differ only by a constant XOR"
    );

    // Dropping a key frame without running homes a replacement keeping the station's id hash.
    a.station.post(1);
    a.request(1);
    let dropped = rx_a.poll().expect("station A pushed key frame");
    drop(dropped);
    a.request(1);
    let replacement = rx_a.poll().expect("station A pushed replacement key frame");
    assert_eq!(replacement.header().id_hash(), id_a.unwrap());
    DefaultExecutor::new().run(replacement);
}
