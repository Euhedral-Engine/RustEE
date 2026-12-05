use super::*;
use crate::planner::{LocationKind, LocationSpec, OwnerSpec, Scope};

const MIB: u64 = 1 << 20;

fn reference_place(
    items: &[PlanItem],
    room: &[(u64, u64)],
) -> Result<(Vec<Placed>, Vec<u64>), Shortfall> {
    let n = room.len();
    let total = |placed: &[Placed]| -> Vec<u128> {
        let mut t = vec![0u128; n];
        for (item, p) in items.iter().zip(placed) {
            let list = match p {
                Placed::Preferred => &item.needs,
                Placed::Spilled => item.spill.as_ref().unwrap_or(&item.needs),
                Placed::Dropped => continue,
            };
            for &(loc, b) in list {
                t[usize::from(loc.0)] += u128::from(b);
            }
        }
        t
    };
    let cap = |(free, reclaim): (u64, u64)| u128::from(free.saturating_add(reclaim));
    let fits = |t: &[u128]| t.iter().zip(room).all(|(&need, &r)| need <= cap(r));
    let mut placed = vec![Placed::Preferred; items.len()];
    let mut order: Vec<usize> = (0..items.len()).collect();
    order.sort_by(|&a, &b| items[a].priority.cmp(&items[b].priority).then(b.cmp(&a)));
    if !fits(&total(&placed)) {
        for &i in &order {
            if items[i].spill.is_some() {
                let mut trial = placed.clone();
                trial[i] = Placed::Spilled;
                let t = total(&trial);
                let worse = t
                    .iter()
                    .zip(room)
                    .zip(total(&placed))
                    .any(|((&need, &r), before)| need > before && need > cap(r));
                if !worse {
                    placed = trial;
                }
                if fits(&total(&placed)) {
                    break;
                }
            }
        }
    }
    if !fits(&total(&placed)) {
        for &i in &order {
            if !items[i].required {
                placed[i] = Placed::Dropped;
                if fits(&total(&placed)) {
                    break;
                }
            }
        }
    }
    let totals = total(&placed);
    if let Some((loc, (&need, &(free, reclaim)))) = totals
        .iter()
        .zip(room)
        .enumerate()
        .find(|&(_, (&need, &r))| need > cap(r))
    {
        return Err(Shortfall {
            location: LocationId(loc as u16),
            asked: u64::try_from(need).unwrap_or(u64::MAX),
            free,
            reclaimable: reclaim,
        });
    }
    Ok((
        placed,
        totals
            .into_iter()
            .map(|v| u64::try_from(v).unwrap_or(u64::MAX))
            .collect(),
    ))
}

#[test]
fn admit_matches_exact_reference_across_spills_rollbacks_and_drops() {
    let planner = Planner::new([
        LocationSpec {
            kind: LocationKind::Device { ordinal: 0 },
            capacity: 10 * MIB,
            reserve: 0,
        },
        LocationSpec {
            kind: LocationKind::HostPinned,
            capacity: 6 * MIB,
            reserve: 0,
        },
    ]);
    let dev = LocationId(0);
    let pin = LocationId(1);
    let owner = planner.open_owner(OwnerSpec::new("plan", Priority(100), Scope::Plan(1)));

    // Exercises: duplicate locations in `needs`/`spill`, a spill rejected because it would
    // overfill `pin`, an optional item that spills first and is then dropped in the drop pass,
    // and equal-priority tie-breaking (later-listed item goes first).
    let items = vec![
        PlanItem {
            consumer: "base".into(),
            priority: Priority(100),
            required: true,
            needs: vec![(dev, 3 * MIB), (dev, 2 * MIB)],
            spill: None,
            tiers: None,
        },
        // Optional, spillable, priority 10 (listed earlier): spills in the spill pass, kept or dropped after index 2.
        PlanItem::optional("opt-spill-a", Priority(10), dev, 4 * MIB)
            .spills_to(vec![(dev, MIB), (pin, 3 * MIB)]),
        // Optional, spillable, same priority 10 (listed later): tried first in both spill and drop passes.
        PlanItem::optional("opt-spill-b", Priority(10), dev, 4 * MIB)
            .spills_to(vec![(dev, MIB), (pin, 3 * MIB)]),
        // Spill would overfill `pin` (7 MiB > 6 MiB) -> rejected and stays preferred.
        PlanItem::required("big-spill", dev, 4 * MIB).spills_to(vec![(pin, 7 * MIB)]),
    ];

    let room = planner.room(Priority(100));
    let (exp_placed, exp_bytes) = reference_place(&items, &room).unwrap();
    let admitted = planner
        .admit(&PlanRequest {
            owner,
            items: items.clone(),
        })
        .unwrap();
    assert_eq!(admitted.placed, exp_placed);
    assert_eq!(admitted.bytes, exp_bytes);
    // Confirm index 2 was dropped even though it had been spilled earlier, and totals stayed exact.
    assert_eq!(admitted.placed[2], Placed::Dropped);
    assert_eq!(admitted.placed[1], Placed::Spilled);
    assert_eq!(admitted.placed[3], Placed::Preferred);
    assert_eq!(admitted.bytes, vec![10 * MIB, 3 * MIB]);
}

#[test]
fn admit_handles_u64_sum_overflow_without_panicking() {
    let planner = Planner::new([LocationSpec {
        kind: LocationKind::Device { ordinal: 0 },
        capacity: 10 * MIB,
        reserve: 0,
    }]);
    let dev = LocationId(0);
    let owner = planner.open_owner(OwnerSpec::new("plan", Priority(100), Scope::Plan(1)));
    let half_plus = (u64::MAX / 2) + 4096;
    let err = planner
        .admit(&PlanRequest {
            owner,
            items: vec![
                PlanItem::required("a", dev, half_plus),
                PlanItem::required("b", dev, half_plus),
            ],
        })
        .unwrap_err();
    assert_eq!(err.location, dev);
    assert_eq!(err.asked, u64::MAX);
    assert_eq!(err.free, 10 * MIB);
}

#[test]
fn admit_scales_linearly_without_quadratic_rescans() {
    const M: usize = 1000;
    // 500 spillable required items (1 MiB dev -> 1 MiB pin) + 500 optional items (1 MiB dev).
    // Device fits 300 MiB; pinned fits 400 MiB -> 400 items spill, 300 optional items drop,
    // leaving 100 unspilled required + 200 kept optional = 300 MiB on dev and 400 MiB on pin.
    let planner = Planner::new([
        LocationSpec {
            kind: LocationKind::Device { ordinal: 0 },
            capacity: 300 * MIB,
            reserve: 0,
        },
        LocationSpec {
            kind: LocationKind::HostPinned,
            capacity: 400 * MIB,
            reserve: 0,
        },
    ]);
    let dev = LocationId(0);
    let pin = LocationId(1);
    let owner = planner.open_owner(OwnerSpec::new("big-plan", Priority(100), Scope::Plan(1)));

    let mut items = Vec::with_capacity(M);
    for i in 0..500 {
        items.push(PlanItem {
            consumer: format!("spill-{i}"),
            priority: Priority((i % 20) as u16 + 1),
            required: true,
            needs: vec![(dev, MIB)],
            spill: Some(vec![(pin, MIB)]),
            tiers: None,
        });
    }
    for i in 0..500 {
        items.push(PlanItem::optional(
            format!("opt-{i}"),
            Priority((i % 20) as u16 + 1),
            dev,
            MIB,
        ));
    }

    let room = planner.room(Priority(100));
    let (exp_placed, exp_bytes) = reference_place(&items, &room).unwrap();

    let _ = planner.take_admit_item_visits();
    let admitted = planner.admit(&PlanRequest { owner, items }).unwrap();
    let visits = planner.take_admit_item_visits();

    assert_eq!(admitted.placed, exp_placed);
    assert_eq!(admitted.bytes, exp_bytes);
    assert_eq!(admitted.bytes, vec![300 * MIB, 400 * MIB]);
    assert!(
        visits <= 4 * M as u64,
        "admit must scale linearly: got {visits} item visits for {M} items"
    );
}

#[test]
fn admit_refuses_transient_u64_overflow_without_saturating_bytes() {
    let planner = Planner::new([LocationSpec {
        kind: LocationKind::Device { ordinal: 0 },
        capacity: u64::MAX,
        reserve: 0,
    }]);
    let dev = LocationId(0);
    let owner = planner.open_owner(OwnerSpec::new("plan", Priority(100), Scope::Plan(1)));
    // Simulate a transient `Planner::room` race where `free + reclaim > u64::MAX`.
    let room = [(u64::MAX, 4096)];
    let request = PlanRequest {
        owner,
        items: vec![
            PlanItem::required("a", dev, u64::MAX),
            PlanItem::required("b", dev, 2048),
        ],
    };
    let err = planner
        .place_items(&request, &room)
        .expect_err("total exceeding u64::MAX must return Shortfall, not saturate bytes");
    assert_eq!(err.location, dev);
    assert_eq!(err.asked, u64::MAX);
    assert_eq!(err.free, u64::MAX);
    assert_eq!(err.reclaimable, 4096);
}
