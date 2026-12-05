//! Deterministic Ed25519 CA and leaf certificate generator shared by the TLS tests.

use aws_lc_rs::signature::{Ed25519KeyPair, KeyPair};
use rustls_pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};

fn der_wrap(tag: u8, content: &[u8]) -> Vec<u8> {
    let mut out = vec![tag];
    let len = content.len();
    if len < 0x80 {
        out.push(len as u8);
    } else if len <= 0xff {
        out.push(0x81);
        out.push(len as u8);
    } else {
        out.push(0x82);
        out.push((len >> 8) as u8);
        out.push((len & 0xff) as u8);
    }
    out.extend_from_slice(content);
    out
}

fn der_seq(parts: &[Vec<u8>]) -> Vec<u8> {
    let mut body = Vec::new();
    for p in parts {
        body.extend_from_slice(p);
    }
    der_wrap(0x30, &body)
}

fn der_bit_string(bytes: &[u8]) -> Vec<u8> {
    let mut body = Vec::with_capacity(bytes.len() + 1);
    body.push(0x00);
    body.extend_from_slice(bytes);
    der_wrap(0x03, &body)
}

pub fn make_test_ca_and_leaf_cert(
    ca_seed: [u8; 32],
    leaf_seed: [u8; 32],
    ca_cn: &[u8],
) -> (
    CertificateDer<'static>,
    CertificateDer<'static>,
    PrivateKeyDer<'static>,
) {
    let ca_kp = Ed25519KeyPair::from_seed_unchecked(&ca_seed).expect("ca seed");
    let leaf_kp = Ed25519KeyPair::from_seed_unchecked(&leaf_seed).expect("leaf seed");
    let leaf_pkcs8 = leaf_kp.to_pkcs8v1().expect("pkcs8 v1");

    let ed25519_alg = der_seq(&[der_wrap(0x06, &[0x2b, 0x65, 0x70])]);
    let version = der_wrap(0xa0, &der_wrap(0x02, &[0x02]));
    let validity = der_seq(&[
        der_wrap(0x17, b"200101000000Z"),
        der_wrap(0x17, b"491231235959Z"),
    ]);

    let make_name = |cn: &[u8]| {
        let attr = der_seq(&[der_wrap(0x06, &[0x55, 0x04, 0x03]), der_wrap(0x0c, cn)]);
        der_seq(&[der_wrap(0x31, &attr)])
    };
    let ca_name = make_name(ca_cn);
    let leaf_name = make_name(b"localhost");

    let ca_spki = der_seq(&[
        ed25519_alg.clone(),
        der_bit_string(ca_kp.public_key().as_ref()),
    ]);
    let bc_ca_val = der_seq(&[der_wrap(0x01, &[0xff])]);
    let bc_ca_ext = der_seq(&[
        der_wrap(0x06, &[0x55, 0x1d, 0x13]),
        der_wrap(0x01, &[0xff]),
        der_wrap(0x04, &bc_ca_val),
    ]);
    let ku_ca_val = der_wrap(0x03, &[0x02, 0x04]);
    let ku_ca_ext = der_seq(&[
        der_wrap(0x06, &[0x55, 0x1d, 0x0f]),
        der_wrap(0x01, &[0xff]),
        der_wrap(0x04, &ku_ca_val),
    ]);
    let ca_exts = der_wrap(0xa3, &der_seq(&[bc_ca_ext, ku_ca_ext]));
    let ca_tbs = der_seq(&[
        version.clone(),
        der_wrap(0x02, &[0x01]),
        ed25519_alg.clone(),
        ca_name.clone(),
        validity.clone(),
        ca_name.clone(),
        ca_spki,
        ca_exts,
    ]);
    let ca_sig = ca_kp.sign(&ca_tbs);
    let ca_der = der_seq(&[ca_tbs, ed25519_alg.clone(), der_bit_string(ca_sig.as_ref())]);

    let leaf_spki = der_seq(&[
        ed25519_alg.clone(),
        der_bit_string(leaf_kp.public_key().as_ref()),
    ]);
    let bc_leaf_val = der_seq(&[]);
    let bc_leaf_ext = der_seq(&[
        der_wrap(0x06, &[0x55, 0x1d, 0x13]),
        der_wrap(0x01, &[0xff]),
        der_wrap(0x04, &bc_leaf_val),
    ]);
    let ku_leaf_val = der_wrap(0x03, &[0x07, 0x80]);
    let ku_leaf_ext = der_seq(&[
        der_wrap(0x06, &[0x55, 0x1d, 0x0f]),
        der_wrap(0x01, &[0xff]),
        der_wrap(0x04, &ku_leaf_val),
    ]);
    let san_val = der_seq(&[der_wrap(0x82, b"localhost")]);
    let san_ext = der_seq(&[
        der_wrap(0x06, &[0x55, 0x1d, 0x11]),
        der_wrap(0x04, &san_val),
    ]);
    let leaf_exts = der_wrap(0xa3, &der_seq(&[bc_leaf_ext, ku_leaf_ext, san_ext]));
    let leaf_tbs = der_seq(&[
        version,
        der_wrap(0x02, &[0x02]),
        ed25519_alg.clone(),
        ca_name,
        validity,
        leaf_name,
        leaf_spki,
        leaf_exts,
    ]);
    let leaf_sig = ca_kp.sign(&leaf_tbs);
    let leaf_der = der_seq(&[leaf_tbs, ed25519_alg, der_bit_string(leaf_sig.as_ref())]);

    (
        CertificateDer::from(ca_der),
        CertificateDer::from(leaf_der),
        PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(leaf_pkcs8.as_ref().to_vec())),
    )
}
