use super::*;
use crate::flow_control::RoutingPolicy;
use crate::frames::BenchmarkFrame;
use euhedral_hardware_utils::topology::source::{CoreKind, LogicalCpu, TopologyInput, normalize};

/// Eight CPUs, two to a core, one socket.
fn topology() -> Topology {
    let cpus = (0..8)
        .map(|cpu| LogicalCpu {
            id: cpu,
            socket_key: "linux:package:0000000000".to_string(),
            die_key: "linux:die:0000000000".to_string(),
            core_key: format!("linux:core:{:010}", cpu / 2),
            kind: CoreKind::Unknown,
        })
        .collect();
    normalize(TopologyInput {
        provider: "linux".to_string(),
        cpus,
        caches: Vec::new(),
    })
    .unwrap()
}

fn set(cpus: &[usize]) -> CpuSet {
    cpus.iter().copied().collect()
}

fn frame(id: u64, hash: u64) -> FrameBox {
    let mut frame = BenchmarkFrame::new(id, None);
    frame.header_mut().set_routing_hash(hash);
    frame.into_box()
}

#[test]
fn the_hash_picks_the_nth_cpu_of_the_chosen_set_within_the_lattices() {
    let picker = PlacementPicker::new(
        topology(),
        |frame: &FrameBox| frame.header().id_hash() == 1,
        set(&[0, 2, 4, 6]),
        set(&[1, 3, 5, 7]),
    );
    // The lattice routes with 2, 4, 5, 6 only: set A within it is {2, 4, 6}, set B is {5}.
    let lattice = set(&[2, 4, 5, 6]);
    let origin = |id, hash| {
        let mut frame = frame(id, hash);
        assert!(picker.pick(&mut frame, &lattice));
        (
            frame.header().origin().map(|info| info.cpu),
            frame.header().routing_policy(),
        )
    };
    assert_eq!(origin(1, 0), (Some(2), RoutingPolicy::CacheLocal));
    assert_eq!(
        origin(1, u64::MAX / 2),
        (Some(4), RoutingPolicy::CacheLocal)
    );
    assert_eq!(origin(1, u64::MAX), (Some(6), RoutingPolicy::CacheLocal));
    assert_eq!(origin(0, 0), (Some(5), RoutingPolicy::CacheLocal));
    assert_eq!(origin(0, u64::MAX), (Some(5), RoutingPolicy::CacheLocal));
}

/// Predicate "long call" = `CacheLocal`; set A is CPU 1, set B is CPU 0.
fn long_picker() -> PlacementPicker<impl Fn(&FrameBox) -> bool + Send + Sync + 'static> {
    PlacementPicker::new(
        topology(),
        |frame: &FrameBox| frame.header().routing_policy() == RoutingPolicy::CacheLocal,
        set(&[1]),
        set(&[0]),
    )
}

fn cpu_of(frame: &FrameBox) -> usize {
    frame.header().origin().unwrap().cpu
}

#[test]
fn an_untouched_frame_pushed_again_stays_out_of_the_set_for_long_calls() {
    let picker = long_picker();
    let lattice = set(&[0, 1]);
    let mut frame = frame(5, 0);
    for round in 0..3 {
        frame.header_mut().randomize_hash(round);
        assert!(picker.pick(&mut frame, &lattice));
        assert_eq!(cpu_of(&frame), 0, "round {round}: set B");
    }
}

#[test]
fn an_owner_that_marks_a_placed_frame_as_long_sends_it_to_set_a() {
    let picker = long_picker();
    let lattice = set(&[0, 1]);
    let mut frame = frame(5, 0);
    assert!(picker.pick(&mut frame, &lattice));
    assert_eq!(cpu_of(&frame), 0);
    // The same value the picker wrote: the owner's own write still counts.
    frame
        .header_mut()
        .set_routing_policy(RoutingPolicy::CacheLocal);
    assert!(picker.pick(&mut frame, &lattice));
    assert_eq!(cpu_of(&frame), 1, "set A");
    // The owner sets the origin it was given and the policy again.
    let origin = frame.header().origin();
    frame.header_mut().set_origin(origin);
    frame
        .header_mut()
        .set_routing_policy(RoutingPolicy::Anywhere);
    assert!(picker.pick(&mut frame, &lattice));
    assert_eq!(cpu_of(&frame), 0, "set B");
}

#[test]
fn an_owner_policy_survives_a_placement_and_the_origin_comes_back_too() {
    let picker = long_picker();
    let lattice = set(&[0, 1]);
    let mut frame = frame(5, 0);
    frame
        .header_mut()
        .set_routing_policy(RoutingPolicy::CacheLocal);
    let info = *topology().cpu_info(3).unwrap();
    frame.header_mut().set_origin(Some(info));
    assert!(picker.pick(&mut frame, &lattice));
    assert_eq!(cpu_of(&frame), 1);
    // A placement that fails puts the owner's fields back.
    assert!(!picker.pick(&mut frame, &set(&[4])));
    assert_eq!(frame.header().origin(), Some(info));
    assert_eq!(frame.header().routing_policy(), RoutingPolicy::CacheLocal);
}

#[test]
fn a_recycled_frame_is_judged_on_the_policy_its_owner_left() {
    use crate::frames::TypedFrame;
    use crate::impls::FrameFactory;
    let picker = long_picker();
    let lattice = set(&[0, 1]);
    let mut factory = FrameFactory::new(
        |id, ()| BenchmarkFrame::new(id, None),
        |(), _frame: &mut TypedFrame<BenchmarkFrame>| {},
    );
    let mut frame = factory.create(()).into_box();
    assert!(picker.pick(&mut frame, &lattice));
    assert_eq!(cpu_of(&frame), 0);
    let mut typed = frame.downcast::<BenchmarkFrame>().unwrap();
    factory.replace((), &mut typed);
    let mut frame = typed.into_box();
    assert!(picker.pick(&mut frame, &lattice));
    assert_eq!(cpu_of(&frame), 0, "set B again: the policy is the owner's");
}

#[test]
fn the_header_does_not_grow() {
    assert_eq!(std::mem::size_of::<FrameHeader>(), 32);
}

#[test]
fn a_frame_that_cannot_be_placed_keeps_its_origin() {
    let picker = PlacementPicker::new(topology(), |_: &FrameBox| true, set(&[0]), set(&[1]));
    let mut frame = frame(7, 3);
    assert!(!picker.pick(&mut frame, &set(&[4, 5])));
    assert!(frame.header().origin().is_none());
    assert_eq!(frame.header().routing_policy(), RoutingPolicy::Anywhere);
    assert!(!picker.pick(&mut frame, &CpuSet::new()));
    assert!(frame.header().origin().is_none());
}
