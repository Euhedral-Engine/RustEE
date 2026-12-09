use std::sync::Arc;

use super::ArcCell;

#[test]
fn an_empty_cell_loads_nothing_and_a_store_replaces_the_current_value() {
    let cell = ArcCell::empty();
    assert!(cell.load().is_none());
    let (first, second) = (Arc::new(1u32), Arc::new(2u32));
    cell.store(first.clone());
    let loaded = cell.load().expect("the first value is stored");
    assert!(Arc::ptr_eq(&loaded, &first));
    cell.store(second.clone());
    assert!(Arc::ptr_eq(&cell.load().expect("stored"), &second));
    assert_eq!(*loaded, 1, "a value loaded before the store stays valid");
}

#[test]
fn a_value_stored_again_is_not_held_twice_and_dropping_the_cell_releases_every_value() {
    let cell = ArcCell::empty();
    let (first, second) = (Arc::new(1u32), Arc::new(2u32));
    for value in [&first, &second, &first, &first] {
        cell.store(value.clone());
    }
    assert_eq!(Arc::strong_count(&first), 2, "the caller's and the cell's");
    assert_eq!(Arc::strong_count(&second), 2);
    drop(cell);
    assert_eq!(Arc::strong_count(&first), 1);
    assert_eq!(Arc::strong_count(&second), 1);
}
