use super::*;

fn fault(code: i32) -> GpuError {
    GpuError::Fault {
        call: "test",
        code,
        name: "X".into(),
    }
}

#[test]
fn poison_keeps_the_first_cause() {
    let p = Poison::new();
    assert_eq!(p.get(), None);
    assert_eq!(p.check(), Ok(()));
    p.set(fault(1));
    p.set(fault(2));
    assert_eq!(p.get(), Some(fault(1)));
    assert_eq!(p.check(), Err(GpuError::Poisoned(Box::new(fault(1)))));
}
