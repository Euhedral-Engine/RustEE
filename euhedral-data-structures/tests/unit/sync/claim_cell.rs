use super::*;

#[test]
fn a_released_claim_can_be_taken_again() {
    let cell = ClaimCell::new(String::from("a"));
    let mut guard = cell.try_claim().expect("free");
    guard.push('b');
    drop(guard);
    assert!(!cell.is_claimed());
    let mut guard = cell.try_claim().expect("freed by the drop");
    assert_eq!(*guard, "ab");
    guard.push('c');
    guard.release_seq_cst();
    assert!(!cell.is_claimed());
    assert_eq!(*cell.try_claim().expect("freed by release_seq_cst"), "abc");
}

#[test]
fn get_mut_and_into_inner_need_no_claim() {
    let mut cell = ClaimCell::new(String::from("a"));
    cell.get_mut().push('b');
    assert_eq!(cell.into_inner(), "ab");
    assert_eq!(*ClaimCell::<u8>::default().try_claim().unwrap(), 0);
    assert_eq!(
        format!("{:?}", ClaimCell::new(0)),
        "ClaimCell { claimed: false, .. }"
    );
}
