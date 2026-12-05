
use super::*;
use loom::cell::UnsafeCell as LoomCell;
use loom::sync::Arc;
use loom::thread;

/// A value the claim protects. Loom tracks its plain accesses, so a claim that did not pass the
/// previous holder's writes on shows up as a data race.
struct Payload {
    value: LoomCell<u32>,
}

// SAFETY: the payload is reached only while a claim is held.
unsafe impl Send for Payload {}

// The wakeup handshake (a flag set before a failed claim, read after `release_seq_cst`) needs
// sequentially consistent ordering across a store and a later load, which loom's model of
// `SeqCst` (acquire-release) does not check; `a_wakeup_set_before_a_failed_claim_...` runs it on
// real threads.
#[test]
fn loom_two_claimers_exclude_each_other_and_see_prior_writes() {
    loom::model(|| {
        let cell = Arc::new(ClaimCell::new(Payload {
            value: LoomCell::new(0),
        }));
        let claimers: Vec<_> = (0..2)
            .map(|_| {
                let cell = cell.clone();
                thread::spawn(move || match cell.try_claim() {
                    Some(guard) => {
                        // SAFETY: the claim is held.
                        guard.value.with_mut(|slot| unsafe { *slot += 1 });
                        true
                    }
                    None => false,
                })
            })
            .collect();
        let wins = claimers
            .into_iter()
            .map(|t| t.join().unwrap())
            .filter(|&won| won)
            .count();
        assert!(wins >= 1, "a free cell is won by someone");
        let guard = cell.try_claim().expect("both claimers are done");
        // SAFETY: the claim is held.
        let total = guard.value.with(|slot| unsafe { *slot });
        assert_eq!(total as usize, wins);
    });
}
