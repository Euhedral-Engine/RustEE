//! Admission: a plan's whole working set is placed before anything is allocated.
//!
//! A [`PlanRequest`] lists consumers, each with a priority, whether it is required, its bytes at its preferred
//! locations and optionally a spill placement (the same consumer with part of its memory on another location, for
//! example a buffer of slots on pinned host memory instead of the device). [`Planner::admit`] places them:
//!
//! 1. everything at its preferred placement, if it fits in what is free plus what lower-priority elastic owners
//!    could give back;
//! 2. else the spillable consumers move to their spill placement, lowest priority first, until it fits (spill before
//!    cutting a consumer);
//! 3. else optional consumers are dropped, lowest priority first;
//! 4. else the plan is refused, with the shortfall.
//!
//! A **tiered** consumer ([`PlanItem::tiered`]) is a set of equal units (slots of a buffer, pages of a cache) that may
//! live in any of an ordered list of locations, fastest first (a device, then pinned host memory, then a window onto
//! a file): its first `min_first` units are required in the first location and placed as above; once everything fits,
//! its other units go to the first location that has free room for them, then the next, highest priority first. The
//! units that fit nowhere are left out ([`Admission::tiers`] says where each went): the consumer runs with fewer.
//!
//! An admitted plan comes with a [`Reservation`]: firm claims for its whole working set, from which its allocations
//! take their claims ([`Reservation::take`]). When give-back is needed first, the admission carries the orders and no
//! reservation: admit again once they are done (nothing waits).

use std::sync::Arc;

use crate::planner::{
    Claim, ClaimResult, GiveBack, LocationId, MAX_LOCATIONS, OwnerId, Planner, Priority, Shortfall,
};

/// One consumer of a plan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlanItem {
    pub consumer: String,
    pub priority: Priority,
    /// A required item is never dropped (the plan is refused instead).
    pub required: bool,
    /// Bytes per location at the preferred placement.
    pub needs: Vec<(LocationId, u64)>,
    /// Bytes per location if spilled, if the consumer can spill.
    pub spill: Option<Vec<(LocationId, u64)>>,
    /// A tiered consumer's units beyond those in `needs` (see the module docs).
    pub tiers: Option<Tiers>,
}

/// The units of a tiered consumer placed after its first location's required ones.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tiers {
    /// Bytes of one unit.
    pub unit: u64,
    /// Units beyond the required ones.
    pub extra: u32,
    /// Where they may go, fastest first (the first is where the required units are).
    pub order: Vec<LocationId>,
}

impl PlanItem {
    /// Builds a required item (`Priority(u16::MAX)`) needing `bytes` at `location`; if it cannot
    /// fit (even after spilling), [`Planner::admit`] refuses the plan rather than dropping it.
    pub fn required(consumer: impl Into<String>, location: LocationId, bytes: u64) -> Self {
        PlanItem {
            consumer: consumer.into(),
            priority: Priority(u16::MAX),
            required: true,
            needs: vec![(location, bytes)],
            spill: None,
            tiers: None,
        }
    }

    /// Builds an optional item at `priority` needing `bytes` at `location`; dropped lowest-priority
    /// first if the plan still overflows after spilling all eligible items.
    pub fn optional(
        consumer: impl Into<String>,
        priority: Priority,
        location: LocationId,
        bytes: u64,
    ) -> Self {
        PlanItem {
            consumer: consumer.into(),
            priority,
            required: false,
            needs: vec![(location, bytes)],
            spill: None,
            tiers: None,
        }
    }

    /// A tiered consumer: `units` units of `unit` bytes over `order` (fastest first), the first `min_first` of them
    /// required in `order[0]`.
    pub fn tiered(
        consumer: impl Into<String>,
        priority: Priority,
        required: bool,
        unit: u64,
        units: u32,
        min_first: u32,
        order: Vec<LocationId>,
    ) -> Self {
        let first = order.first().copied().unwrap_or(LocationId(0));
        let min_first = min_first.min(units);
        PlanItem {
            consumer: consumer.into(),
            priority,
            required,
            needs: vec![(first, unit * u64::from(min_first))],
            spill: None,
            tiers: Some(Tiers {
                unit,
                extra: units - min_first,
                order,
            }),
        }
    }

    /// Attaches a fallback `spill` placement (`(LocationId, bytes)` pairs) used before any optional
    /// item is dropped when preferred placements exceed capacity.
    pub fn spills_to(mut self, spill: Vec<(LocationId, u64)>) -> Self {
        self.spill = Some(spill);
        self
    }
}

/// A plan to admit, for `owner` (the plan's owner: its reservation is accounted to it).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlanRequest {
    pub owner: OwnerId,
    pub items: Vec<PlanItem>,
}

/// Where an admitted item went.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Placed {
    Preferred,
    Spilled,
    Dropped,
}

/// The planner's answer.
#[derive(Debug)]
pub struct Admission {
    /// Per item of the request, in its order.
    pub placed: Vec<Placed>,
    /// Bytes per location of the admitted placement.
    pub bytes: Vec<u64>,
    /// Per item, a tiered consumer's units per location (its required ones included), in its order; empty for the
    /// others and for a dropped one.
    pub tiers: Vec<Vec<(LocationId, u32)>>,
    /// Give-back orders issued; when not empty there is no reservation yet: admit again once they are done.
    pub orders: Vec<GiveBack>,
    pub reservation: Option<Reservation>,
}

impl Admission {
    /// Yields the indices of request items whose placement is [`Placed::Dropped`].
    pub fn dropped(&self) -> impl Iterator<Item = usize> + '_ {
        self.placed
            .iter()
            .enumerate()
            .filter(|(_, p)| **p == Placed::Dropped)
            .map(|(i, _)| i)
    }
}

/// Firm claims held for an admitted plan, per location. Allocations take their claims from it; what is left is given
/// back when the reservation drops (or [`Reservation::trim`]).
#[derive(Debug)]
pub struct Reservation {
    claims: Vec<Option<Claim>>,
}

impl Reservation {
    /// Takes `bytes` at `location` for `owner` (an allocation of the plan). `None` when the plan did not reserve that
    /// much there: the allocation was not planned, which is a bug to report, not a reason to allocate anyway.
    pub fn take(
        &mut self,
        owner: OwnerId,
        location: LocationId,
        bytes: u64,
        tag: &'static str,
    ) -> Option<Claim> {
        self.claims
            .get_mut(usize::from(location.0))?
            .as_mut()?
            .take(owner, bytes, tag)
    }

    /// Bytes still reserved at `location`.
    pub fn left(&self, location: LocationId) -> u64 {
        self.claims
            .get(usize::from(location.0))
            .and_then(Option::as_ref)
            .map_or(0, Claim::bytes)
    }

    /// Gives every unused byte back now.
    pub fn trim(&mut self) {
        for c in self.claims.iter_mut().flatten() {
            let b = c.bytes();
            c.shrink(b);
        }
    }
}

impl Planner {
    /// Places `request.items` against `room` (`(free, reclaimable)` per location), spilling then
    /// dropping optional items lowest priority first. Returns the per-item placement and the
    /// per-location byte totals, or a [`Shortfall`].
    fn place_items(
        &self,
        request: &PlanRequest,
        room: &[(u64, u64)],
    ) -> Result<(Vec<Placed>, Vec<u64>), Shortfall> {
        let n = room.len();
        let mut placed = vec![Placed::Preferred; request.items.len()];
        // Track per-location running totals in `u128` so multi-item sums and spill trials never
        // overflow `u64` and rollback subtractions remain exact.
        let mut totals = [0u128; MAX_LOCATIONS];
        let add_list = |totals: &mut [u128], list: &[(LocationId, u64)]| {
            self.record_admit_item_visit();
            for &(loc, b) in list {
                totals[usize::from(loc.0)] += u128::from(b);
            }
        };
        let sub_list = |totals: &mut [u128], list: &[(LocationId, u64)]| {
            self.record_admit_item_visit();
            for &(loc, b) in list {
                totals[usize::from(loc.0)] -= u128::from(b);
            }
        };
        let cap = |(free, reclaim): (u64, u64)| u128::from(free.saturating_add(reclaim));
        let fits = |totals: &[u128]| totals.iter().zip(room).all(|(&need, &r)| need <= cap(r));
        for item in &request.items {
            add_list(&mut totals[..n], &item.needs);
        }
        // Lowest priority first; ties: the item listed later goes first.
        let mut order: Vec<usize> = (0..request.items.len()).collect();
        order.sort_by(|&a, &b| {
            request.items[a]
                .priority
                .cmp(&request.items[b].priority)
                .then(b.cmp(&a))
        });
        if !fits(&totals[..n]) {
            for &i in &order {
                let Some(spill) = request.items[i].spill.as_deref() else {
                    continue;
                };
                let mut trial = totals;
                sub_list(&mut trial[..n], &request.items[i].needs);
                add_list(&mut trial[..n], spill);
                // Spill only if it does not overfill the spill location.
                let worse = (0..n).any(|k| trial[k] > totals[k] && trial[k] > cap(room[k]));
                if !worse {
                    placed[i] = Placed::Spilled;
                    totals = trial;
                    if fits(&totals[..n]) {
                        break;
                    }
                }
            }
        }
        if !fits(&totals[..n]) {
            for &i in &order {
                if request.items[i].required {
                    continue;
                }
                let current = match placed[i] {
                    Placed::Preferred => request.items[i].needs.as_slice(),
                    Placed::Spilled => request.items[i]
                        .spill
                        .as_deref()
                        .unwrap_or(&request.items[i].needs),
                    Placed::Dropped => continue,
                };
                sub_list(&mut totals[..n], current);
                placed[i] = Placed::Dropped;
                if fits(&totals[..n]) {
                    break;
                }
            }
        }
        if let Some((loc, (&need, &(free, reclaim)))) = totals[..n]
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
        let bytes: Vec<u64> = totals[..n]
            .iter()
            .map(|&need| u64::try_from(need).expect("admitted total fits in u64"))
            .collect();
        Ok((placed, bytes))
    }

    /// Places a plan (see the module docs).
    pub fn admit(self: &Arc<Self>, request: &PlanRequest) -> Result<Admission, Shortfall> {
        let priority = self.priority_of(request.owner);
        let room = self.room(priority);
        let (placed, mut bytes) = self.place_items(request, &room)?;
        let tiers = self.place_tiers(request, &placed, &room, &mut bytes);
        // Give-back first where the free memory alone does not cover it.
        let mut orders = Vec::new();
        for (loc, (&need, &(free, _))) in bytes.iter().zip(&room).enumerate() {
            if need > free {
                match self.claim_or_reclaim(
                    request.owner,
                    LocationId(loc as u16),
                    need,
                    "admission",
                ) {
                    ClaimResult::Reclaiming(o) => orders.extend(o),
                    ClaimResult::Granted(_) => {}
                    ClaimResult::Refused(s) => return Err(s),
                }
            }
        }
        if !orders.is_empty() {
            return Ok(Admission {
                placed,
                bytes,
                tiers,
                orders,
                reservation: None,
            });
        }
        let claims = self.reserve_many(request.owner, &bytes)?;
        Ok(Admission {
            placed,
            bytes,
            tiers,
            orders,
            reservation: Some(Reservation { claims }),
        })
    }

    /// The tiered consumers' units beyond their required ones, highest priority first, each to the first location of
    /// its order with free room (not reclaimable room: these never order a give-back); added to `bytes`.
    fn place_tiers(
        &self,
        request: &PlanRequest,
        placed: &[Placed],
        room: &[(u64, u64)],
        bytes: &mut [u64],
    ) -> Vec<Vec<(LocationId, u32)>> {
        let mut out = vec![Vec::new(); request.items.len()];
        let mut order: Vec<usize> = (0..request.items.len()).collect();
        // Highest priority first; ties: the item listed first.
        order.sort_by(|&a, &b| {
            request.items[b]
                .priority
                .cmp(&request.items[a].priority)
                .then(a.cmp(&b))
        });
        for i in order {
            let item = &request.items[i];
            let Some(t) = item.tiers.as_ref().filter(|_| placed[i] != Placed::Dropped) else {
                continue;
            };
            let unit = t.unit.max(1);
            let mut units: Vec<(LocationId, u32)> = t.order.iter().map(|&l| (l, 0)).collect();
            if let Some(first) = units.first_mut() {
                first.1 = u32::try_from(
                    item.needs
                        .iter()
                        .filter(|(l, _)| *l == first.0)
                        .map(|(_, b)| b / unit)
                        .sum::<u64>(),
                )
                .unwrap_or(u32::MAX);
            }
            let mut left = t.extra;
            for (loc, n) in &mut units {
                if left == 0 {
                    break;
                }
                let k = usize::from(loc.0);
                let (Some(&(free, _)), Some(used)) = (room.get(k), bytes.get_mut(k)) else {
                    continue;
                };
                let fit = u32::try_from(free.saturating_sub(*used) / unit).unwrap_or(u32::MAX);
                let take = fit.min(left);
                *n += take;
                *used += u64::from(take) * unit;
                left -= take;
            }
            out[i] = units;
        }
        out
    }
}

#[cfg(test)]
mod tests {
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
}
