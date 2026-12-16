use std::fmt::Debug;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;

use ash::vk::{self, Handle};
#[cfg(debug_assertions)]
use euhedral_data_structures::sync::HotScope;

use super::*;

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    fn assert_copy_eq<T: Copy + Clone + Debug + PartialEq + Eq>() {}
    assert_send_sync::<BufferTable>();
    assert_copy_eq::<BufferRegion>();
};

fn fake_buf(id: u64) -> vk::Buffer {
    vk::Buffer::from_raw(id)
}

#[test]
fn new_rejects_zero_capacity_and_starts_empty() {
    let err = BufferTable::new(0).unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains('0')));

    let table = BufferTable::new(4).unwrap();
    assert_eq!(table.capacity(), 4);
    assert_eq!(table.len(), 0);
    assert!(table.is_empty());
    assert_eq!(table.lookup(0x1000, 16), None);
    assert!(format!("{table:?}").contains("BufferTable"));
}

#[test]
fn insert_and_lookup_cover_start_middle_end_and_reject_boundary_overflow() {
    let table = BufferTable::new(4).unwrap();
    let buf_a = fake_buf(11);
    let buf_b = fake_buf(22);

    table.insert(0x1000, 256, buf_a).unwrap();
    table.insert(0x1100, 512, buf_b).unwrap();
    assert_eq!(table.len(), 2);
    assert!(!table.is_empty());

    // Exact start, middle, last byte, and zero-byte lookup at start.
    assert_eq!(
        table.lookup(0x1000, 256),
        Some(BufferRegion {
            buffer: buf_a,
            offset: 0,
            remaining: 256,
        })
    );
    assert_eq!(
        table.lookup(0x1000, 0),
        Some(BufferRegion {
            buffer: buf_a,
            offset: 0,
            remaining: 256,
        })
    );
    assert_eq!(
        table.lookup(0x1040, 64),
        Some(BufferRegion {
            buffer: buf_a,
            offset: 64,
            remaining: 192,
        })
    );
    assert_eq!(
        table.lookup(0x10ff, 1),
        Some(BufferRegion {
            buffer: buf_a,
            offset: 255,
            remaining: 1,
        })
    );

    // Boundary overflow past buf_a returns None.
    assert_eq!(table.lookup(0x10ff, 2), None);
    assert_eq!(table.lookup(0x1000, 257), None);
    assert_eq!(table.lookup(0x1000, u64::MAX), None);
    assert_eq!(table.lookup(0x0fff, 1), None);

    // Adjacent region starts at 0x1100; both 0-byte and positive lookups resolve to buf_b.
    assert_eq!(
        table.lookup(0x1100, 0),
        Some(BufferRegion {
            buffer: buf_b,
            offset: 0,
            remaining: 512,
        })
    );
    assert_eq!(
        table.lookup(0x1100, 512),
        Some(BufferRegion {
            buffer: buf_b,
            offset: 0,
            remaining: 512,
        })
    );
    assert_eq!(table.lookup(0x1300, 0), None);
    assert_eq!(table.lookup(0x1300, 1), None);

    // Verify lookup takes zero lifecycle locks inside a HotScope in debug builds.
    #[cfg(debug_assertions)]
    {
        let locks = HotScope::count_lifecycle_locks(|| {
            assert_eq!(
                table.lookup(0x1040, 64),
                Some(BufferRegion {
                    buffer: buf_a,
                    offset: 64,
                    remaining: 192,
                })
            );
            assert_eq!(table.lookup(0x9999, 8), None);
        });
        assert_eq!(locks, 0);
    }
}

#[test]
fn insert_rejects_invalid_size_null_buffer_overflow_overlap_and_full_table() {
    let table = BufferTable::new(2).unwrap();

    // Zero size.
    let err = table.insert(0x1000, 0, fake_buf(1)).unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains('0')));

    // Null buffer.
    let err = table.insert(0x1000, 64, vk::Buffer::null()).unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains("null")));

    // Address overflow.
    let err = table.insert(u64::MAX - 8, 16, fake_buf(1)).unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains("overflow")));

    // Insert [0x2000, 0x2100).
    table.insert(0x2000, 0x100, fake_buf(1)).unwrap();

    // Overlapping cases: identical, head overlap, tail overlap, subset, superset.
    for (base, size) in [
        (0x2000, 0x100),
        (0x1f80, 0x100),
        (0x2080, 0x100),
        (0x2020, 0x40),
        (0x1f00, 0x300),
    ] {
        let err = table.insert(base, size, fake_buf(99)).unwrap_err();
        assert!(
            matches!(err, VulkanError::Invalid(ref m) if m.contains("overlap")),
            "expected overlap error for [{base:#x}, +{size}), got {err:?}"
        );
    }
    assert_eq!(table.len(), 1);

    // Fill second slot, then verify capacity exhaustion refuses the third entry.
    table.insert(0x3000, 0x100, fake_buf(2)).unwrap();
    assert_eq!(table.len(), 2);

    let err = table.insert(0x4000, 0x100, fake_buf(3)).unwrap_err();
    assert!(matches!(err, VulkanError::Invalid(ref m) if m.contains("full") && m.contains('2')));
    assert_eq!(table.len(), 2);
}

#[test]
fn remove_frees_slot_for_reuse_and_clears_lookup() {
    let table = BufferTable::new(2).unwrap();
    let buf_a = fake_buf(10);
    let buf_b = fake_buf(20);
    let buf_c = fake_buf(30);

    table.insert(0x1000, 0x200, buf_a).unwrap();
    table.insert(0x2000, 0x200, buf_b).unwrap();

    // Removing a missing base is a no-op.
    assert!(!table.remove(0x1001));
    assert!(!table.remove(0x9000));
    assert_eq!(table.len(), 2);

    // Remove first region and verify second remove returns false.
    assert!(table.remove(0x1000));
    assert!(!table.remove(0x1000));
    assert_eq!(table.len(), 1);
    assert_eq!(table.lookup(0x1000, 16), None);
    assert_eq!(
        table.lookup(0x2040, 16),
        Some(BufferRegion {
            buffer: buf_b,
            offset: 0x40,
            remaining: 0x1c0,
        })
    );

    // Freed slot is reused cleanly.
    table.insert(0x3000, 0x400, buf_c).unwrap();
    assert_eq!(table.len(), 2);
    assert_eq!(
        table.lookup(0x3100, 0x100),
        Some(BufferRegion {
            buffer: buf_c,
            offset: 0x100,
            remaining: 0x300,
        })
    );
}

#[test]
fn concurrent_readers_and_writer_observe_no_torn_reads() {
    struct DoneGuard<'a>(&'a AtomicBool);
    impl Drop for DoneGuard<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    let table = Arc::new(BufferTable::new(6).unwrap());
    let perm_base = 0x10_0000u64;
    let perm_size = 0x1000u64;
    let perm_buf = fake_buf(0xCAFE_0001);
    table.insert(perm_base, perm_size, perm_buf).unwrap();

    // Rotating entries churn through the remaining 5 slots with distinct (base, size, buffer) tuples.
    let entries: [(u64, u64, vk::Buffer); 8] = [
        (0x20_0000, 0x0400, fake_buf(0xAA01)),
        (0x21_0000, 0x0800, fake_buf(0xAA02)),
        (0x22_0000, 0x0C00, fake_buf(0xAA03)),
        (0x23_0000, 0x1000, fake_buf(0xAA04)),
        (0x24_0000, 0x1400, fake_buf(0xAA05)),
        (0x25_0000, 0x1800, fake_buf(0xAA06)),
        (0x26_0000, 0x1C00, fake_buf(0xAA07)),
        (0x27_0000, 0x2000, fake_buf(0xAA08)),
    ];

    let done = AtomicBool::new(false);
    let observed_hits = AtomicUsize::new(0);

    thread::scope(|s| {
        for reader_id in 0..4usize {
            let table = Arc::clone(&table);
            let done = &done;
            let observed_hits = &observed_hits;
            s.spawn(move || {
                let mut iter = 0usize;
                while !done.load(Ordering::Acquire) || iter < 64 {
                    iter += 1;
                    // Permanent entry must always resolve cleanly without tearing.
                    let perm = table.lookup(perm_base + 0x120, 0x200);
                    assert_eq!(
                        perm,
                        Some(BufferRegion {
                            buffer: perm_buf,
                            offset: 0x120,
                            remaining: perm_size - 0x120,
                        })
                    );

                    // Churning entry must resolve either to None or to its exact consistent triple.
                    let (base, size, expected_buf) = entries[(iter + reader_id) & 7];
                    if let Some(region) = table.lookup(base + 0x80, 0x100) {
                        assert_eq!(region.buffer, expected_buf);
                        assert_eq!(region.offset, 0x80);
                        assert_eq!(region.remaining, size - 0x80);
                        observed_hits.fetch_add(1, Ordering::Relaxed);
                    }
                }
            });
        }

        let _finish = DoneGuard(&done);
        let mut active: [bool; 8] = [false; 8];
        let mut active_count = 0usize;

        for step in 0..1024usize {
            let idx = step & 7;
            let (base, size, buf) = entries[idx];
            if active[idx] {
                assert!(table.remove(base));
                active[idx] = false;
                active_count -= 1;
            } else {
                if active_count == 5 {
                    let victim = (0..8).find(|&i| active[i]).unwrap();
                    assert!(table.remove(entries[victim].0));
                    active[victim] = false;
                    active_count -= 1;
                }
                table.insert(base, size, buf).unwrap();
                active[idx] = true;
                active_count += 1;
            }
        }
    });

    assert!(observed_hits.load(Ordering::Relaxed) > 0);
}
