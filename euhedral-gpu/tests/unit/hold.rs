use super::*;

#[test]
fn frozen_values_live_until_the_last_handle_drops() {
    let token = Arc::new(());
    let frozen = freeze(vec![Box::new(token.clone())]);
    assert!(
        freeze(Vec::new()).is_none(),
        "nothing kept, nothing allocated"
    );
    let second = frozen.clone();
    drop(frozen);
    assert_eq!(Arc::strong_count(&token), 2);
    drop(second);
    assert_eq!(Arc::strong_count(&token), 1);
}

#[test]
fn a_hold_keeps_what_it_was_given_until_it_is_released_or_dropped() {
    let (a, b, c) = (Arc::new(()), Arc::new(()), Arc::new(()));
    let fa = freeze(vec![Box::new(a.clone())]);
    let fb = freeze(vec![Box::new(b.clone())]);
    let mut hold = GraphHold::new();
    assert!(hold.is_empty());
    hold.add_frozen(&fa);
    hold.add_frozen(&fb);
    hold.add_value(Box::new(c.clone()));
    drop((fa, fb));
    assert!(!hold.is_empty());
    assert_eq!(
        (
            Arc::strong_count(&a),
            Arc::strong_count(&b),
            Arc::strong_count(&c)
        ),
        (2, 2, 2)
    );
    hold.release();
    assert!(hold.is_empty());
    assert_eq!(
        (
            Arc::strong_count(&a),
            Arc::strong_count(&b),
            Arc::strong_count(&c)
        ),
        (1, 1, 1)
    );
    let mut again = GraphHold::new();
    again.add_value(Box::new(c.clone()));
    drop(again);
    assert_eq!(Arc::strong_count(&c), 1);
}
