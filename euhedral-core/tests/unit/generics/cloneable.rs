use super::*;
use euhedral_hardware_utils::affinity;
use euhedral_hardware_utils::util::CpuSet;
use std::sync::Mutex;

/// Implements only what a clone must, and logs every placement it is cloned to.
#[derive(Default)]
struct Minimal {
    placements: Arc<Mutex<Vec<CloneConfig>>>,
}

impl CloneableObject for Minimal {
    fn clone_object(&self, config: &CloneConfig) -> Arc<dyn CloneableObject> {
        self.placements.lock().unwrap().push(config.clone());
        Arc::new(Minimal {
            placements: self.placements.clone(),
        })
    }
}

#[test]
fn the_defaults_describe_an_object_without_lifecycle_concerns() {
    let object: Arc<dyn CloneableObject> = Arc::new(Minimal::default());
    object.first_touch();
    object.start();
    assert!(object.is_started());
    assert!(object.ready());
    assert!(object.output().is_none());
    assert!(object.is_drained());
    object.set_drain_mode(true);
    assert_eq!(object.reset(Instant::now()), 0);
    object.dump_locks();
    assert_eq!(object.core(), None);
    assert!(object.liveness_registry().is_none());
    assert!(object.metrics_registry().is_none());
    object.close();
}

#[test]
fn clones_are_new_objects_placed_by_their_config() {
    let config = CloneConfig::new("shard", 2, CpuSet::from_iter([4, 5]));
    let original: Arc<dyn CloneableObject> = Arc::new(Minimal::default());
    let placements = Arc::new(Mutex::new(Vec::new()));
    let original_with_log = Minimal {
        placements: placements.clone(),
    };
    let clone = original_with_log.clone_object(&config);
    assert!(!Arc::ptr_eq(&original, &clone));
    assert_eq!(*placements.lock().unwrap(), [config]);
}

#[test]
fn clone_object_on_defaults_to_clone_object() {
    let Some(cpu) = affinity::base_mask().first() else {
        return;
    };
    let _turn = crate::control_plane::testing::pinned_turn();
    let executor = PinnedThreadExecutor::get_or_create(cpu, "clone-test").unwrap();
    let config = CloneConfig::new("shard", 0, CpuSet::from_iter([cpu]));
    let original = Minimal::default();
    original.clone_object_on(&config, &executor);
    assert_eq!(*original.placements.lock().unwrap(), [config]);
}
