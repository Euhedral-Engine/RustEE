//! A source of the lattice that is driven by an inbox: the shape of one connection and of the listener.
//!
//! A [`Station`] is the part of a [`LatticeSource`] that every such source repeats. Anything may push an event
//! into its inbox (an MPSC queue) from any thread and returns at once: the frame an I/O continuation returns
//! (see [`Post`]), a `Responder`, the stop. The source's `request`, which only a worker calls, pushes the
//! station's one *key frame* to the lattice while the inbox holds something and the key is home. The key's
//! `execute` drains the inbox and hands each event to the owner's [`Drive::run`]; its `recycle` sends it home.
//! So **at most one worker is ever inside an owner's
//! `run`**, the owner's state can be plain (a `SourceCell` that only `run` enters), and two owners are two sources
//! that run in parallel. This is how `AsyncIo` is built (`euhedral-io`, `ReapFrame` and its `key`), and the
//! rules in the `LatticeSource` documentation hold: `pull` hands out nothing, the key leaves only through
//! `request`, and nothing in the owner's visits is heavy.
//!
//! A station completes with its owner ([`Station::complete`]): the lattice then lets go of the source. Events
//! pushed after that are never run.
//!
//! The cost of the shape: an event waits for the next visit of a worker to its source (the lattice calls `request`
//! on every source at every visit, so the cost of a visit grows with the number of live sources, by one atomic read
//! for each that has nothing), and a source is attached to and detached from the lattice at run time (a lock of
//! the registry and a pass over its handles, once per connection).

use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Weak};

use euhedral_core::frames::{Frame, FrameError, FrameHeader};
use euhedral_core::generics::{
    DownstreamSlot, KeySlot, LatticeReceiver, LatticeSource, SourceCell,
};
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_hashing::hasher_api::mix_with_zero_check;

/// Derives a non-zero per-station hash from the owner's allocation address.
fn owner_id<T>(owner: &Weak<T>) -> u64 {
    mix_with_zero_check(owner.as_ptr().cast::<()>().addr() as u64)
}

/// What a station's owner does with an event.
pub(crate) trait Drive: Send + Sync + 'static {
    type Event: Send + 'static;

    /// The owner's station.
    fn station(&self) -> &Station<Self>
    where
        Self: Sized;

    /// Runs one event. Called by the key frame only, so never twice at once.
    fn run(self: &Arc<Self>, event: Self::Event);
}

/// The inbox, the key and the downstream of one source.
pub(crate) struct Station<T: Drive> {
    producer: Producer<T::Event, Multi>,
    inbox: SourceCell<Consumer<T::Event, Single>>,
    key: KeySlot<Key<T>>,
    downstream: DownstreamSlot,
    /// Counts the pushes of the key and the frames of [`Post`], so that each is routed by a hash of its own.
    seed: AtomicU64,
}

impl<T: Drive> Station<T> {
    pub(crate) fn new(owner: Weak<T>) -> Self {
        let id = owner_id(&owner);
        let queue = MpscQueue::<T::Event>::with_pool(16, 2);
        Self {
            producer: queue.producer(),
            inbox: SourceCell::new(queue.consumer()),
            key: KeySlot::with_key(Key::new(owner)),
            downstream: DownstreamSlot::new(),
            seed: AtomicU64::new(id),
        }
    }

    /// Pushes `event` into the inbox; the key runs it at a later visit. Never waits.
    pub(crate) fn post(&self, event: T::Event) {
        // The queue is unbounded: it refuses nothing.
        let _ = self.producer.offer(event);
    }

    /// The source's `add_downstream`.
    pub(crate) fn add_downstream(
        &self,
        me: Arc<dyn LatticeSource>,
        downstream: Arc<dyn LatticeReceiver>,
    ) {
        self.downstream.attach(me, downstream);
    }

    /// The source's `request`: pushes the key if the inbox holds something and the key is home.
    pub(crate) fn request(&self, demand: u64) {
        if demand == 0 || self.producer.is_empty() {
            return;
        }
        let Some(downstream) = self.downstream.receiver() else {
            return;
        };
        let Some(mut key) = self.key.take() else {
            return;
        };
        key.arm(self.seed.fetch_add(1, Ordering::Relaxed));
        downstream.push(key);
    }

    /// Finishes the source: the lattice lets go of it. Atomics only, callable from the key itself.
    pub(crate) fn complete(&self) {
        self.downstream.complete();
    }

    pub(crate) fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    /// The next event of the inbox, taken by the test that stands in for the key.
    #[cfg(test)]
    pub(crate) fn take_event(&self) -> Option<T::Event> {
        self.inbox.enter().poll()
    }

    /// Whether the inbox holds an event.
    #[cfg(test)]
    pub(crate) fn has_event(&self) -> bool {
        !self.producer.is_empty()
    }
}

/// The key frame of a station: its `execute` runs the owner's events. Its id hash and the
/// station's starting routing seed derive from the owner's address so distinct stations spread
/// independently across workers.
struct Key<T: Drive> {
    header: FrameHeader,
    owner: Weak<T>,
}

impl<T: Drive> Key<T> {
    fn new(owner: Weak<T>) -> Box<Self> {
        let id = owner_id(&owner);
        Box::new(Self {
            header: FrameHeader::new(id),
            owner,
        })
    }

    /// Unordered, and a new routing hash for each push: the key may run on any worker.
    fn arm(&mut self, seed: u64) {
        self.header.randomize_hash(seed.wrapping_add(1));
    }
}

impl<T: Drive> Frame for Key<T> {
    fn header(&self) -> &FrameHeader {
        &self.header
    }

    fn header_mut(&mut self) -> &mut FrameHeader {
        &mut self.header
    }

    fn execute(&mut self) -> Result<(), FrameError> {
        let Some(owner) = self.owner.upgrade() else {
            return Ok(());
        };
        // The key is one, and it is away while this runs: the entry cannot find the cell taken.
        let mut inbox = owner.station().inbox.enter();
        while let Some(event) = inbox.poll() {
            owner.run(event);
        }
        Ok(())
    }

    /// The key goes home. (An owner that is gone has no home: the frame is dropped.)
    fn recycle(self: Box<Self>) {
        if let Some(owner) = self.owner.upgrade() {
            owner.station().key.home(self);
        }
    }
}

impl<T: Drive> Drop for Key<T> {
    /// A key dropped without having run (a lattice that discarded it) must not strand the owner: a new one goes
    /// home. A key that is homed does not get here, and there is no other: the slot is empty.
    fn drop(&mut self) {
        if let Some(owner) = self.owner.upgrade() {
            owner
                .station()
                .key
                .home_replacement(Key::new(self.owner.clone()), |key| key.owner = Weak::new());
        }
    }
}

/// An unordered frame (like the station's key) that pushes an event into an owner's inbox when it runs: what a
/// timer or an I/O continuation hands the lattice for an event of a station. An I/O continuation posts nothing
/// itself: the owner hears that the operation ended only when this frame runs, which is after the `AsyncIo` handed
/// it out and stopped counting the operation as pending. A frame dropped without having run (a lattice that
/// discarded it) posts its event as it goes, so that the operation's end is never lost.
///
/// The frame is unordered, with a routing hash of its own, so that it may run on any worker: the events of different
/// owners, and of one owner, are independent as far as the lattice is concerned. Running one only pushes into the
/// inbox; the inbox keeps the order of the pushes and the key runs the events one at a time.
pub(crate) struct Post<T: Drive> {
    header: FrameHeader,
    owner: Arc<T>,
    event: Option<T::Event>,
}

impl<T: Drive> Post<T> {
    pub(crate) fn new(owner: Arc<T>, event: T::Event) -> Box<Self> {
        let mut header = FrameHeader::new(0x5747_4154_494F_4E01);
        // The owner's address spreads the frames of different owners, its counter those of one owner.
        let owner_bits = Arc::as_ptr(&owner).cast::<()>().addr() as u64;
        let count = owner.station().seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(count.wrapping_add(owner_bits).wrapping_add(1));
        Box::new(Self {
            header,
            owner,
            event: Some(event),
        })
    }
}

impl<T: Drive> Drop for Post<T> {
    fn drop(&mut self) {
        if let Some(event) = self.event.take() {
            self.owner.station().post(event);
        }
    }
}

impl<T: Drive> Frame for Post<T> {
    fn header(&self) -> &FrameHeader {
        &self.header
    }

    fn header_mut(&mut self) -> &mut FrameHeader {
        &mut self.header
    }

    fn execute(&mut self) -> Result<(), FrameError> {
        if let Some(event) = self.event.take() {
            self.owner.station().post(event);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use euhedral_core::frames::Failure;
    use euhedral_core::generics::LatticeTerminal;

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
            _consumer: &mut dyn FnMut(Box<dyn Frame>),
            _stop: &mut dyn FnMut(&dyn Frame) -> bool,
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
            station: Station::new(me.clone()),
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
            producer: Producer<Box<dyn Frame>, Multi>,
        }

        impl LatticeTerminal for Capture {
            fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
        }

        impl LatticeReceiver for Capture {
            fn push(&self, frame: Box<dyn Frame>) {
                let _ = self.producer.offer(frame);
            }

            fn on_complete(&self) {}

            fn on_error(&self, _error: Failure) {}
        }

        let a = Arc::new_cyclic(|me| Owner {
            station: Station::new(me.clone()),
        });
        let b = Arc::new_cyclic(|me| Owner {
            station: Station::new(me.clone()),
        });
        let qa = MpscQueue::<Box<dyn Frame>>::with_pool(16, 2);
        let qb = MpscQueue::<Box<dyn Frame>>::with_pool(16, 2);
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

        a.station.post(1);
        b.station.post(2);

        let mut seq_a = Vec::with_capacity(PUSHES);
        let mut seq_b = Vec::with_capacity(PUSHES);
        let mut id_a = None;
        let mut id_b = None;

        for _ in 0..PUSHES {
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

            // Recycling homes each key frame without draining its inbox.
            fa.do_finally();
            fb.do_finally();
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
        a.request(1);
        let dropped = rx_a.poll().expect("station A pushed key frame");
        drop(dropped);
        a.request(1);
        let replacement = rx_a.poll().expect("station A pushed replacement key frame");
        assert_eq!(replacement.header().id_hash(), id_a.unwrap());
        replacement.do_finally();
    }
}
