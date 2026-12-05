use super::*;

fn bits(ids: &[usize]) -> CpuSet {
    ids.iter().copied().collect()
}

fn parse(text: &str) -> CpuSet {
    parse_hex_mask(text).unwrap_or_else(|e| panic!("{text:?}: {e}"))
}

#[test]
fn preserves_canonical_cpu_mask_text() {
    let cases: [(&[usize], &str); 6] = [
        (&[], "0"),
        (&[0], "1"),
        (&[31, 32], "1,80000000"),
        (&[0, 32, 63], "80000001,00000001"),
        (&[0, 64], "1,00000000,00000001"),
        (&[127], "80000000,00000000,00000000,00000000"),
    ];
    for (ids, text) in cases {
        assert_eq!(to_hex_mask(&bits(ids)), text);
        assert_eq!(parse(text), bits(ids), "{text}");
    }
    assert_eq!(parse("0x1"), bits(&[0]));
    assert!(parse_hex_mask("not-hex").is_err());
    assert!(parse_hex_mask("0x").is_err());
}

#[test]
fn rejects_chunks_wider_than_32_bits_and_embedded_prefixes() {
    assert!(parse_hex_mask("ffffffffff").is_err());
    assert!(parse_hex_mask("ff0x01").is_err());
    assert_eq!(parse("0X3"), bits(&[0, 1]));
    assert_eq!(parse("1,00000000"), bits(&[32]));
}

#[test]
fn round_trips_sparse_high_bits() {
    let set = bits(&[0, 63, 64, 1023, 1024]);
    assert_eq!(parse(&to_hex_mask(&set)), set);
}

#[test]
fn accepts_lenient_inputs() {
    let cases: [(&str, &[usize]); 15] = [
        ("1,", &[0]),
        (",", &[]),
        ("1,,,", &[0]),
        (",,", &[]),
        ("0000000001", &[0]),
        ("0000000000000000000000000001", &[0]),
        ("0000", &[]),
        ("+1", &[0]),
        ("+0x1", &[0]),
        ("0x+1", &[0]),
        ("0x 1", &[0]),
        (" 1 ", &[0]),
        ("\t0x\t3\t", &[0, 1]),
        ("1,00000000", &[32]),
        ("00000000,00000001", &[0]),
    ];
    for (text, ids) in cases {
        assert_eq!(parse(text), bits(ids), "{text:?}");
    }
}

#[test]
fn rejects_misparsed_and_malformed_inputs() {
    for text in [
        "1,,2",
        ",1",
        "00x1",
        "0x0x1",
        "+ 1",
        "1, ",
        "0x",
        "+",
        "100000000",
        "",
        "\u{e9}",
    ] {
        assert!(parse_hex_mask(text).is_err(), "{text:?}");
    }
    let error = parse_hex_mask("1,zz").unwrap_err();
    assert_eq!(
        error,
        MaskError::InvalidChunk {
            index: 1,
            chunk: "zz".to_string()
        }
    );
}
