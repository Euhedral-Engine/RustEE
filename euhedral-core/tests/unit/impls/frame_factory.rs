use super::*;
use crate::frames::FrameHeader;

struct Payload {
    value: u32,
}

impl Frame for Payload {}

fn payload(id_hash: u64, value: u32, ordered: bool) -> TypedFrame<Payload> {
    let mut header = FrameHeader::new(id_hash);
    if !ordered {
        header.randomize_hash(17);
    }
    TypedFrame::new(header, Payload { value })
}

#[test]
fn create_stamps_the_factory_id_and_origin() {
    let mut factory = FrameFactory::new(
        |id, value| payload(id, value, true),
        |value, frame: &mut TypedFrame<Payload>| frame.value = value,
    );
    let frame = factory.create(5);
    assert_eq!(frame.value, 5);
    assert_eq!(frame.header().id_hash(), factory.id_hash());
    assert!(frame.header().is_ordered());
    assert_eq!(frame.header().origin(), factory.origin());
}

#[test]
fn a_factory_without_origin_keeps_the_origin_the_frame_was_built_with() {
    let built_on = CpuInfo {
        cpu: 3,
        core: 1,
        socket: 0,
    };
    let mut factory = FrameFactory::without_origin(
        move |id, value| {
            let mut frame = payload(id, value, true);
            frame.header_mut().set_origin(Some(built_on));
            frame
        },
        |value, frame: &mut TypedFrame<Payload>| frame.value = value,
    );
    assert_eq!(factory.origin(), None);
    let mut frame = factory.create(1);
    assert_eq!(frame.header().origin(), Some(built_on));
    frame.header_mut().set_origin(None);
    factory.replace(2, &mut frame);
    assert_eq!(frame.header().origin(), None);
}

#[test]
fn unordered_frames_get_a_fresh_seed_on_every_create() {
    let mut factory = FrameFactory::new(
        |id, value| payload(id, value, false),
        |value, frame: &mut TypedFrame<Payload>| frame.value = value,
    );
    let first = factory.create(1);
    let second = factory.create(2);
    assert!(!first.header().is_ordered());
    assert!(!second.header().is_ordered());
    assert_ne!(
        first.header().routing_hash(),
        second.header().routing_hash()
    );
}

#[test]
fn replace_reseeds_a_frame_that_was_unordered() {
    let mut factory = FrameFactory::new(
        |id, value| payload(id, value, false),
        |value, frame: &mut TypedFrame<Payload>| frame.value = value,
    );
    let mut frame = factory.create(1);
    let before = frame.header().routing_hash();
    factory.replace(2, &mut frame);
    assert_eq!(frame.value, 2);
    assert!(!frame.header().is_ordered());
    assert_ne!(frame.header().routing_hash(), before);
}

#[test]
fn replace_keeps_an_ordered_frame_ordered() {
    let mut factory = FrameFactory::new(
        |id, value| payload(id, value, true),
        |value, frame: &mut TypedFrame<Payload>| frame.value = value,
    );
    let mut frame = factory.create(1);
    frame.header_mut().set_origin(None);
    factory.replace(2, &mut frame);
    assert!(frame.header().is_ordered());
    assert_eq!(frame.header().origin(), factory.origin());
}

#[test]
fn replace_reseeds_a_frame_the_callback_unorders() {
    let mut factory = FrameFactory::new(
        |id, value| payload(id, value, true),
        |value, frame: &mut TypedFrame<Payload>| {
            frame.value = value;
            frame.header_mut().randomize_hash(1);
        },
    );
    let mut frame = factory.create(1);
    factory.replace(2, &mut frame);
    assert!(!frame.header().is_ordered());
    assert_ne!(
        frame.header().routing_hash(),
        frame.header().id_hash() ^ hasher_api::mix(1),
        "the factory's seed replaces the callback's"
    );
}

#[test]
fn factories_get_distinct_id_hashes() {
    let create = |id, value| payload(id, value, true);
    let replace = |value, frame: &mut TypedFrame<Payload>| frame.value = value;
    let first = FrameFactory::new(create, replace);
    let second = FrameFactory::new(create, replace);
    assert_ne!(first.id_hash(), second.id_hash());
}
