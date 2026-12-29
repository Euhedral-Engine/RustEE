use super::{KtlsCipherInfo, TlsRecordType, zeroize_bytes};

#[test]
fn ktls_cipher_info_debug_is_redacted_and_never_leaks_secret_bytes() {
    let key16 = [
        0xDE, 0xAD, 0xBE, 0xEF, 0x11, 0x22, 0x33, 0x44, 1, 2, 3, 4, 5, 6, 7, 8,
    ];
    let key32 = [0xCA; 32];
    let salt = [0xFE, 0xED, 0xFA, 0xCE];
    let iv8 = [0x55; 8];
    let iv12 = [0x66; 12];
    let seq = 0x0123_4567_89AB_CDEFu64;

    let cases = [
        KtlsCipherInfo::tls12_aes128_gcm(key16, salt, iv8, seq),
        KtlsCipherInfo::tls12_aes256_gcm(key32, salt, iv8, seq),
        KtlsCipherInfo::tls12_chacha20_poly1305(key32, iv12, seq),
        KtlsCipherInfo::tls13_aes128_gcm(key16, salt, iv8, seq),
        KtlsCipherInfo::tls13_aes256_gcm(key32, salt, iv8, seq),
        KtlsCipherInfo::tls13_chacha20_poly1305(key32, iv12, seq),
    ];
    for info in cases {
        let formatted = format!("{info:?}");
        assert_eq!(formatted, "KtlsCipherInfo([REDACTED])");
        assert!(!formatted.contains("222"));
        assert!(!formatted.contains("202"));
        assert!(!formatted.contains("85"));
        assert!(!formatted.contains("0123"));
    }
}

#[test]
fn zeroize_bytes_scrubs_every_byte_and_drop_zeroizes_cipher_info() {
    let mut secret = [0xA5u8; 32];
    zeroize_bytes(&mut secret);
    assert_eq!(secret, [0u8; 32]);

    let mut cipher = KtlsCipherInfo::tls13_aes256_gcm([0xFF; 32], [0xAA; 4], [0x55; 8], 99);
    cipher.zeroize_in_place();
    match &cipher.inner {
        super::KtlsCipherInner::Tls13Aes256Gcm { key, salt, iv, seq } => {
            assert_eq!(*key, [0u8; 32]);
            assert_eq!(*salt, [0u8; 4]);
            assert_eq!(*iv, [0u8; 8]);
            assert_eq!(*seq, 0);
        }
        _ => unreachable!(),
    }
}

#[test]
fn tls_record_type_constants_match_rfc() {
    assert_eq!(TlsRecordType::CHANGE_CIPHER_SPEC.0, 20);
    assert_eq!(TlsRecordType::ALERT.0, 21);
    assert_eq!(TlsRecordType::HANDSHAKE.0, 22);
    assert_eq!(TlsRecordType::APPLICATION_DATA.0, 23);
}

#[cfg(all(any(target_os = "linux", target_os = "android"), not(miri)))]
#[test]
fn tls_cmsg_encode_and_decode_handle_record_types_eof_ctrunc_and_missing_cmsg() {
    use std::mem::zeroed;

    use super::TLS_CMSG_WORDS;
    use super::unix::{TLS_GET_RECORD_TYPE, decode_tls_recv_msg, encode_tls_set_record_type};

    // Encode TLS_SET_RECORD_TYPE and verify header fields.
    let mut cmsg_buf = [0u64; TLS_CMSG_WORDS];
    // SAFETY: `libc::msghdr` is a C POD struct.
    let mut send_hdr: libc::msghdr = unsafe { zeroed() };
    encode_tls_set_record_type(&mut send_hdr, &mut cmsg_buf, TlsRecordType::ALERT);
    assert!(!send_hdr.msg_control.is_null());
    assert!(send_hdr.msg_controllen > 0);
    // SAFETY: `send_hdr` points to `cmsg_buf`.
    let first = unsafe { libc::CMSG_FIRSTHDR(&send_hdr) };
    assert!(!first.is_null());
    // SAFETY: `first` is valid.
    let chdr = unsafe { *first };
    assert_eq!(chdr.cmsg_level, super::unix::SOL_TLS);
    assert_eq!(chdr.cmsg_type, super::unix::TLS_SET_RECORD_TYPE);
    // SAFETY: `CMSG_DATA` holds 1 byte.
    assert_eq!(unsafe { *libc::CMSG_DATA(first) }, TlsRecordType::ALERT.0);

    // Rewrite type to TLS_GET_RECORD_TYPE and decode each record type.
    for ty in [
        TlsRecordType::APPLICATION_DATA,
        TlsRecordType::HANDSHAKE,
        TlsRecordType::ALERT,
        TlsRecordType::CHANGE_CIPHER_SPEC,
    ] {
        let mut buf = [0u64; TLS_CMSG_WORDS];
        // SAFETY: `libc::msghdr` is a C POD struct.
        let mut recv_hdr: libc::msghdr = unsafe { zeroed() };
        encode_tls_set_record_type(&mut recv_hdr, &mut buf, ty);
        // SAFETY: `first` is within `buf`.
        unsafe {
            let ptr = libc::CMSG_FIRSTHDR(&recv_hdr);
            (*ptr).cmsg_type = TLS_GET_RECORD_TYPE;
        }
        let (n, got) = decode_tls_recv_msg(&recv_hdr, 17).unwrap();
        assert_eq!(n, 17);
        assert_eq!(got, ty);
    }

    // Clean EOF (0 bytes) returns Ok((0, APPLICATION_DATA)) even with empty control buffer.
    // SAFETY: `libc::msghdr` is a C POD struct.
    let eof_hdr: libc::msghdr = unsafe { zeroed() };
    assert_eq!(
        decode_tls_recv_msg(&eof_hdr, 0).unwrap(),
        (0, TlsRecordType::APPLICATION_DATA)
    );

    // Missing cmsg on non-EOF read fails closed.
    let missing = decode_tls_recv_msg(&eof_hdr, 5).unwrap_err();
    assert_eq!(missing.kind(), std::io::ErrorKind::InvalidData);

    // MSG_CTRUNC fails closed even on 0 bytes or when cmsg is present.
    // SAFETY: `libc::msghdr` is a C POD struct.
    let mut trunc_hdr: libc::msghdr = unsafe { zeroed() };
    trunc_hdr.msg_flags = libc::MSG_CTRUNC;
    let trunc_err = decode_tls_recv_msg(&trunc_hdr, 10).unwrap_err();
    assert!(trunc_err.to_string().contains("MSG_CTRUNC"));
}
