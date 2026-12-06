use super::*;
use std::sync::{Arc, Mutex};

#[derive(Default)]
struct Calls {
    applied: Vec<Vec<u64>>,
    restored: Vec<Vec<u64>>,
    localities: Vec<u32>,
    released: usize,
}

struct Fake {
    capability: AffinityCapability,
    mask: Mutex<Vec<u64>>,
    calls: Arc<Mutex<Calls>>,
    fail_apply: bool,
    cpu: Option<usize>,
}

impl Fake {
    fn new(capability: AffinityCapability, calls: &Arc<Mutex<Calls>>) -> Self {
        Self {
            capability,
            mask: Mutex::new(vec![0b1111]),
            calls: Arc::clone(calls),
            fail_apply: false,
            cpu: None,
        }
    }
}

impl AffinityProvider for Fake {
    fn capability(&self) -> AffinityCapability {
        self.capability
    }

    fn current_cpu(&self) -> Option<usize> {
        self.cpu
    }

    fn capture_affinity(&self) -> Option<Vec<u64>> {
        Some(self.mask.lock().unwrap().clone())
    }

    fn apply_exact(&self, mask: &[u64]) -> bool {
        self.calls.lock().unwrap().applied.push(mask.to_vec());
        if !self.fail_apply {
            *self.mask.lock().unwrap() = mask.to_vec();
        }
        !self.fail_apply
    }

    fn restore_exact(&self, mask: &[u64]) -> bool {
        self.calls.lock().unwrap().restored.push(mask.to_vec());
        *self.mask.lock().unwrap() = mask.to_vec();
        true
    }

    fn locality_for_cpu(&self, cpu: usize) -> Option<u32> {
        Some(cpu as u32 + 1)
    }

    fn apply_locality(&self, locality: u32) -> bool {
        self.calls.lock().unwrap().localities.push(locality);
        true
    }

    fn release_locality(&self) -> bool {
        self.calls.lock().unwrap().released += 1;
        true
    }

    fn set_timer_resolution(&self, _nanos: u64) -> bool {
        true
    }
}

fn controller(provider: Fake) -> AffinityController {
    let supported: CpuSet = [0, 1, 3].into_iter().collect();
    AffinityController::new(Some(Box::new(provider)), &supported, 4).unwrap()
}

#[test]
fn exact_requests_lease_the_first_mask_and_release_restores_it() {
    let calls = Arc::default();
    let controller = controller(Fake::new(AffinityCapability::Exact, &calls));
    assert_eq!(controller.capability(), AffinityCapability::Exact);
    assert!(controller.set_affinity(1));
    assert!(controller.set_affinity_cpus(&[0, 3]));
    assert!(controller.has_affinity_lease());
    controller.release_affinity();
    assert!(!controller.has_affinity_lease());
    let calls = calls.lock().unwrap();
    assert_eq!(calls.applied, [vec![0b10], vec![0b1001]]);
    assert_eq!(calls.restored, [vec![0b1111]]);
}

#[test]
fn invalid_requests_are_refused_before_the_provider() {
    let calls = Arc::default();
    let controller = controller(Fake::new(AffinityCapability::Exact, &calls));
    assert!(!controller.set_affinity(2), "a hole");
    assert!(!controller.set_affinity(4), "outside the span");
    assert!(!controller.set_affinity_cpus(&[]));
    assert!(!controller.set_affinity_cpus(&[0, 2]));
    assert!(!controller.set_affinity_mask(&[0]));
    assert!(!controller.set_affinity_set(&CpuSet::new()));
    assert!(calls.lock().unwrap().applied.is_empty());
    assert!(!controller.has_affinity_lease());
}

#[test]
fn a_failed_first_apply_drops_the_lease() {
    let calls = Arc::default();
    let controller = controller(Fake {
        fail_apply: true,
        ..Fake::new(AffinityCapability::Exact, &calls)
    });
    assert!(!controller.set_affinity(0));
    assert!(!controller.has_affinity_lease());
}

#[test]
fn locality_hints_need_one_shared_locality() {
    let calls = Arc::default();
    let controller = controller(Fake::new(AffinityCapability::LocalityHint, &calls));
    assert!(controller.set_affinity(3));
    assert!(!controller.set_affinity_cpus(&[0, 1]), "two localities");
    controller.release_affinity();
    controller.release_affinity();
    let calls = calls.lock().unwrap();
    assert_eq!(calls.localities, [4]);
    assert_eq!(calls.released, 1);
}

#[test]
fn unsupported_providers_refuse_everything() {
    let calls = Arc::default();
    let controller = controller(Fake::new(AffinityCapability::Unsupported, &calls));
    assert_eq!(controller.capability(), AffinityCapability::Unsupported);
    assert!(!controller.set_affinity(0));
    assert_eq!(controller.base_mask(), &[0, 1, 3].into_iter().collect());
    let none = AffinityController::new(None, &CpuSet::range(0, 1), 1).unwrap();
    assert!(!none.set_timer_resolution(1));
    assert_eq!(none.current_cpu(), None);
}

#[test]
fn managed_bindings_nest_and_report_the_innermost_cpu() {
    let calls = Arc::default();
    let controller = controller(Fake::new(AffinityCapability::Exact, &calls));
    assert!(controller.bind_managed_cpu(2).is_none());
    let outer = controller.bind_managed_cpu(1).unwrap();
    let inner = controller.bind_managed_cpu(3).unwrap();
    assert_eq!(controller.current_cpu(), Some(3));
    assert!(controller.set_affinity_current());
    drop(inner);
    assert_eq!(controller.current_cpu(), Some(1));
    drop(outer);
    assert_eq!(controller.current_cpu(), None);
    assert!(!controller.has_managed_owner());
    // Out-of-order drops remove only the dropped binding.
    let first = controller.bind_managed_cpu(0).unwrap();
    let second = controller.bind_managed_cpu(1).unwrap();
    drop(first);
    assert_eq!(controller.current_cpu(), Some(1));
    drop(second);
    assert!(!controller.has_managed_owner());
}

#[test]
fn a_truthful_provider_cpu_wins_over_the_managed_cpu() {
    let calls = Arc::default();
    let controller = controller(Fake {
        cpu: Some(3),
        ..Fake::new(AffinityCapability::Exact, &calls)
    });
    let _binding = controller.bind_managed_cpu(0).unwrap();
    assert_eq!(controller.current_cpu(), Some(3));
}

#[test]
fn construction_validates_the_span() {
    assert_eq!(
        AffinityController::new(None, &CpuSet::range(0, 1), 0).unwrap_err(),
        ControllerError::InvalidSpan(0)
    );
    assert_eq!(
        AffinityController::new(None, &CpuSet::range(0, 3), 2).unwrap_err(),
        ControllerError::InvalidSupportedSet
    );
}
