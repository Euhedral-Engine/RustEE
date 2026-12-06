use super::*;
use crate::sync::UnsafeCell;
use loom::sync::Arc;
use loom::thread;

// Two threads take the one handle and use what it stands for (a cell): at most one has it, and the next user sees what
// the last wrote.
#[test]
fn loom_one_handle_is_used_by_one_thread_and_its_contents_are_ordered() {
    loom::model(|| {
        let pool = Arc::new(HandlePool::new(1));
        let cell = Arc::new(UnsafeCell::new(0u32));
        pool.created();
        pool.give(1).unwrap();
        let user = |pool: Arc<HandlePool>, cell: Arc<UnsafeCell<u32>>| {
            move || {
                if let Some(h) = pool.take() {
                    // SAFETY: the handle is this thread's alone until it is given back.
                    cell.with_mut(|c| unsafe { *c += 1 });
                    pool.give(h).unwrap();
                }
            }
        };
        let a = thread::spawn(user(pool.clone(), cell.clone()));
        let b = thread::spawn(user(pool.clone(), cell.clone()));
        a.join().unwrap();
        b.join().unwrap();
        assert!(pool.take().is_some(), "the handle is back");
    });
}
