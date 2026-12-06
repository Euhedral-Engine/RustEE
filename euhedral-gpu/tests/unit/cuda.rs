use super::*;

#[test]
fn fault_codes_are_classified() {
    assert!(is_fault(700) && is_fault(719) && is_fault(710));
    for sticky in [214, 220, 226, 702, 709, 714, 715, 716, 717, 718, 721, 999] {
        assert!(is_fault(sticky), "{sticky}");
    }
    assert!(!is_fault(1) && !is_fault(600) && !is_fault(0) && !is_fault(101) && !is_fault(222));
    assert!(matches!(
        classify("k", 700, "X".into()),
        GpuError::Fault { code: 700, .. }
    ));
    assert!(matches!(
        classify("k", 1, "X".into()),
        GpuError::Call { code: 1, .. }
    ));
}

#[test]
fn only_faults_poison_by_default_but_an_unrecoverable_failure_always_does() {
    let poison = Poison::new();
    note_fault(&poison, &classify("k", 101, "INVALID_DEVICE".into()));
    assert_eq!(
        poison.get(),
        None,
        "an ordinary error leaves the device usable"
    );
    note_fault(&poison, &classify("k", 700, "ILLEGAL_ADDRESS".into()));
    let cause = Some(GpuError::Fault {
        call: FAULT_CALL,
        code: 700,
        name: "ILLEGAL_ADDRESS".into(),
    });
    assert_eq!(poison.get(), cause);
    // The cause does not name the call that noticed: the same fault from another call records the same value.
    let again = Poison::new();
    note_unrecoverable(
        &again,
        &classify("cuEventQuery", 700, "ILLEGAL_ADDRESS".into()),
    );
    assert_eq!(again.get(), cause);
    let other = Poison::new();
    note_unrecoverable(
        &other,
        &classify("cuEventQuery", 101, "INVALID_DEVICE".into()),
    );
    assert!(matches!(
        other.get(),
        Some(GpuError::Call { code: 101, .. })
    ));
}
