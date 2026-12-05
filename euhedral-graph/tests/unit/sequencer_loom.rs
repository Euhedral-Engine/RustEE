
use super::*;
use loom::sync::Mutex;
use loom::thread;

fn model_sequencer() -> (Arc<Sequencer<Arc<Ticket<u32>>>>, Arc<Mutex<Vec<u32>>>) {
    let out = Arc::new(Mutex::new(Vec::new()));
    let sink = out.clone();
    let sequencer = Sequencer::ordered(move |value| sink.lock().unwrap().push(value));
    (sequencer, out)
}

// The holder of the first entry completes it while another thread offers a second entry and completes that: the
// offer and the two drains race, and the entries conclude once each, in offer order, with nothing left behind.
//
// The tickets are made before the threads start: the order queue is not modelled, so a ticket made on one thread
// and found in the queue by another would look unpublished to the checker. Each ticket's value and state, which
// are modelled, are written by the thread that completes it and read by the one that concludes it.
#[test]
fn loom_an_offer_racing_a_drain_concludes_every_entry_once_in_order() {
    loom::model(|| {
        let (sequencer, out) = model_sequencer();
        let (first, second) = (Arc::new(Ticket::new()), Arc::new(Ticket::new()));
        sequencer.offer(first.clone());
        let other = {
            let (sequencer, second) = (sequencer.clone(), second.clone());
            thread::spawn(move || {
                sequencer.offer(second.clone());
                second.complete(2);
                sequencer.drain();
            })
        };
        first.complete(1);
        sequencer.drain();
        other.join().unwrap();
        assert_eq!(*out.lock().unwrap(), [1, 2]);
        assert!(sequencer.is_empty(), "no entry is left behind a drain");
    });
}

// Two completions race on entries offered in order: whichever drains concludes both, in order, once.
#[test]
fn loom_two_completions_conclude_in_order_whoever_drains() {
    loom::model(|| {
        let (sequencer, out) = model_sequencer();
        let (a, b) = (sequencer.register(), sequencer.register());
        let t = thread::spawn(move || b.complete(2));
        a.complete(1);
        t.join().unwrap();
        assert_eq!(*out.lock().unwrap(), [1, 2]);
        assert!(sequencer.is_empty());
    });
}

// An abandoned slot (dropped) races a completion behind it.
#[test]
fn loom_a_dropped_slot_never_stalls_the_order() {
    loom::model(|| {
        let (sequencer, out) = model_sequencer();
        let (a, b) = (sequencer.register(), sequencer.register());
        let t = thread::spawn(move || drop(a));
        b.complete(2);
        t.join().unwrap();
        assert_eq!(*out.lock().unwrap(), [2]);
        assert!(sequencer.is_empty());
    });
}
