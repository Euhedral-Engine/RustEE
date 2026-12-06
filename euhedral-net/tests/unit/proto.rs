use super::TlsCloseKind;

#[test]
fn tls_close_kind_discriminants_round_trip() {
    for kind in [
        TlsCloseKind::Plain,
        TlsCloseKind::CloseNotify,
        TlsCloseKind::RawEof,
    ] {
        assert_eq!(TlsCloseKind::from_u8(kind as u8), Some(kind));
    }
    assert_eq!(TlsCloseKind::from_u8(3), None);
}
