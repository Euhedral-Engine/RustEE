use super::*;

fn view() -> View {
    View {
        base: 512 * 7,
        format: Format::U16,
        channels: 1,
        width: 100,
        height: 10,
        pitch: 224,
        filter: Filter::Linear,
        address: Address::Clamp,
        normalized: true,
        read_as_integer: false,
    }
}

#[test]
fn alignment_is_checked_before_the_driver_is_asked() {
    let a = (512, 32);
    assert!(check_alignment(&view(), a).is_ok());
    assert!(
        check_alignment(
            &View {
                base: 513,
                ..view()
            },
            a
        )
        .unwrap_err()
        .contains("base")
    );
    assert!(
        check_alignment(
            &View {
                pitch: 210,
                ..view()
            },
            a
        )
        .unwrap_err()
        .contains("pitch")
    );
    assert!(
        check_alignment(
            &View {
                pitch: 160,
                ..view()
            },
            a
        )
        .unwrap_err()
        .contains("less than a row")
    );
}

#[test]
fn the_descriptors_have_cuda_hs_sizes() {
    assert_eq!(std::mem::size_of::<ResourceDesc>(), 144);
    assert_eq!(std::mem::size_of::<TextureDesc>(), 104);
}
