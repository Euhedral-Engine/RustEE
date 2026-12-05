use std::sync::Arc;

use super::*;

#[test]
fn kept_values_release_in_order_through_a_seq() {
    let mut kept = Kept::default();
    let (a, b, c) = (Arc::new(()), Arc::new(()), Arc::new(()));
    kept.push(1, Box::new(a.clone()));
    kept.push(1, Box::new(b.clone()));
    kept.push(2, Box::new(c.clone()));
    kept.release_through(1);
    assert_eq!(
        (
            Arc::strong_count(&a),
            Arc::strong_count(&b),
            Arc::strong_count(&c)
        ),
        (1, 1, 2)
    );
    kept.clear();
    assert_eq!(Arc::strong_count(&c), 1);
}
