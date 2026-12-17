//! Public-API integration tests for `euhedral-memory` planner queries and CUDA submodules.

use euhedral_memory::{LocationKind, LocationSpec, OwnerSpec, Planner, Priority, Scope};

#[test]
fn planner_priority_of_returns_live_priority_and_none_for_ended_or_foreign_owners() {
    let planner = Planner::with_owners(
        [LocationSpec {
            kind: LocationKind::HostPinned,
            capacity: 4096,
            reserve: 512,
        }],
        4,
    );
    let live = planner.open_owner(OwnerSpec::new("live", Priority(77), Scope::Process));
    assert_eq!(planner.priority_of(live), Some(Priority(77)));

    // Ended owner returns None rather than stale priority or panicking.
    assert!(planner.end_owner(live).is_clean());
    assert_eq!(planner.priority_of(live), None);

    // Reusing the same slot bumps generation: the old OwnerId still resolves to None.
    let reused = planner.open_owner(OwnerSpec::new("reused", Priority(123), Scope::Process));
    assert_eq!(planner.priority_of(reused), Some(Priority(123)));
    assert_eq!(planner.priority_of(live), None);

    // Owner from a planner with more slots (slot index >= 4) returns None instead of panicking.
    let bigger = Planner::with_owners(
        [LocationSpec {
            kind: LocationKind::HostPinned,
            capacity: 4096,
            reserve: 0,
        }],
        16,
    );
    let mut foreign = None;
    for _ in 0..8 {
        foreign = Some(bigger.open_owner(OwnerSpec::new("big", Priority(50), Scope::Process)));
    }
    let out_of_range = foreign.unwrap();
    assert_eq!(planner.priority_of(out_of_range), None);
}

#[test]
fn planner_room_reports_free_and_reclaimable_bytes_per_location() {
    let planner = Planner::new([
        LocationSpec {
            kind: LocationKind::Device { ordinal: 0 },
            capacity: 10_000,
            reserve: 1_000,
        },
        LocationSpec {
            kind: LocationKind::HostPinned,
            capacity: 20_000,
            reserve: 0,
        },
    ]);
    let dev = planner
        .location(LocationKind::Device { ordinal: 0 })
        .unwrap();
    let low = planner.open_owner(OwnerSpec::new("low", Priority(10), Scope::Process));
    let _elastic = planner.elastic(low, dev, 3_000, 3_000, "cache").unwrap();

    // Higher priority sees the 3000 elastic bytes as reclaimable; lower priority does not.
    assert_eq!(
        planner.room(Priority(20)),
        vec![(6_000, 3_000), (20_000, 0)]
    );
    assert_eq!(planner.room(Priority(10)), vec![(6_000, 0), (20_000, 0)]);
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_backends_and_copier_submodules_are_public() {
    use euhedral_memory::cuda::backends::{
        DeviceMemory, PINNED_MIN_CLASS, PinnedHost, StreamPool, Vmm, VmmBlock,
    };
    use euhedral_memory::cuda::copier::StreamCopier;
    use euhedral_memory::cuda::external_semaphore::ExternalSemaphore;
    use euhedral_memory::cuda::pitched::PitchedAllocation;
    use euhedral_memory::cuda::{
        Device, ExternalSemaphore as ReExportedSemaphore, PitchedAllocation as ReExportedPitched,
    };

    const {
        assert!(PINNED_MIN_CLASS == 64 << 10);
    }

    // Verify public types and Device::reclaim_deferred method signature compile through submodule paths.
    let names = [
        std::any::type_name::<DeviceMemory>(),
        std::any::type_name::<PinnedHost>(),
        std::any::type_name::<StreamPool>(),
        std::any::type_name::<Vmm>(),
        std::any::type_name::<VmmBlock>(),
        std::any::type_name::<StreamCopier>(),
        std::any::type_name::<PitchedAllocation>(),
        std::any::type_name::<ReExportedPitched>(),
        std::any::type_name::<ExternalSemaphore>(),
        std::any::type_name::<ReExportedSemaphore>(),
    ];
    assert!(names.iter().all(|name| !name.is_empty()));
    let _reclaim: fn(&Device) -> bool = Device::reclaim_deferred;
}
