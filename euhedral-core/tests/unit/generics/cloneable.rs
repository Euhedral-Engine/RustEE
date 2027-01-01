use super::*;
use crate::control_plane::testing::pinned_turn;
use euhedral_hardware_utils::affinity;
use euhedral_hardware_utils::util::CpuSet;
use std::sync::Mutex;

/// Implements only what a clone must, and logs every placement it is cloned to.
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
fn clones_are_new_objects_placed_by_their_config() {
    let Some(cpu) = affinity::base_mask().first() else {
        return;
    };
    let _turn = pinned_turn();
    let executor = PinnedThreadExecutor::get_or_create(cpu, "clone-test").unwrap();
    let config = CloneConfig::new("shard", 2, CpuSet::from_iter([cpu]));
    let placements = Arc::new(Mutex::new(Vec::new()));
    let original: Arc<dyn CloneableObject> = Arc::new(Minimal {
        placements: placements.clone(),
    });
    let clone = original.clone_object_on(&config, &executor);
    assert!(!Arc::ptr_eq(&original, &clone));
    assert_eq!(*placements.lock().unwrap(), [config]);
}
