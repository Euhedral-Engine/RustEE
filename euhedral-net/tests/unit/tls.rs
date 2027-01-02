use std::io;
use std::sync::Arc;

use aws_lc_rs::rand::SystemRandom;
use aws_lc_rs::signature::{ECDSA_P256_SHA256_ASN1_SIGNING, EcdsaKeyPair, KeyPair};
use euhedral_io::{KtlsCipherInfo, KtlsProbe, TlsRecordType};
use rustls::{CipherSuite, ProtocolVersion, RootCertStore};
use rustls_pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer, ServerName};

use crate::proto::TlsCloseKind;

use super::{
    AlpnProtocol, CLOSE_NOTIFY_ALERT, ClientTrust, CutoverOutcome, KtlsBackend, KtlsRecordAction,
    MAX_KTLS_TX_REKEY_RETIRE_RECORDS, ServerCertSource, TlsClientConfig, TlsClientOptions,
    TlsConfigError, TlsDriver, TlsError, TlsOffloadMode, TlsPhase, TlsProtocolVersion,
    TlsServerConfig, TlsServerOptions, extracted_secrets_to_ktls, ktls_probe_supports_suite,
    provider, tls12_gcm_tx_explicit_iv,
};

// ---- minimal deterministic DER builder for ephemeral self-signed localhost test certs ----

fn der_tlv(tag: u8, content: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(content.len() + 5);
    out.push(tag);
    let len = content.len();
    if len < 0x80 {
        out.push(len as u8);
    } else if len < 0x100 {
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
    der_tlv(0x30, &body)
}

fn der_bit_string(bytes: &[u8]) -> Vec<u8> {
    let mut body = Vec::with_capacity(bytes.len() + 1);
    body.push(0); // unused bits = 0
    body.extend_from_slice(bytes);
    der_tlv(0x03, &body)
}

fn generate_test_cert() -> (
    CertificateDer<'static>,
    PrivateKeyDer<'static>,
    Arc<RootCertStore>,
) {
    let rng = SystemRandom::new();
    let ca_key =
        EcdsaKeyPair::generate(&ECDSA_P256_SHA256_ASN1_SIGNING).expect("generate CA P-256 key");
    let leaf_key =
        EcdsaKeyPair::generate(&ECDSA_P256_SHA256_ASN1_SIGNING).expect("generate leaf P-256 key");
    let leaf_pkcs8 = leaf_key.to_pkcs8v1().expect("encode leaf pkcs8");

    let oid_ecdsa_sha256 = der_tlv(0x06, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02]);
    let oid_ec_public_key = der_tlv(0x06, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]);
    let oid_prime256v1 = der_tlv(0x06, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]);
    let oid_cn = der_tlv(0x06, &[0x55, 0x04, 0x03]);
    let oid_basic_constraints = der_tlv(0x06, &[0x55, 0x1d, 0x13]);
    let oid_san = der_tlv(0x06, &[0x55, 0x1d, 0x11]);

    let version = der_tlv(0xa0, &der_tlv(0x02, &[0x02])); // v3
    let sig_alg = der_seq(&[oid_ecdsa_sha256]);
    let validity = der_seq(&[
        der_tlv(0x17, b"200101000000Z"),
        der_tlv(0x18, b"20991231235959Z"),
    ]);

    let ca_name = der_seq(&[der_tlv(
        0x31,
        &der_seq(&[oid_cn.clone(), der_tlv(0x13, b"TestCA")]),
    )]);
    let leaf_name = der_seq(&[der_tlv(
        0x31,
        &der_seq(&[oid_cn, der_tlv(0x13, b"localhost")]),
    )]);

    let spki_alg = der_seq(&[oid_ec_public_key, oid_prime256v1]);
    let ca_spki = der_seq(&[
        spki_alg.clone(),
        der_bit_string(ca_key.public_key().as_ref()),
    ]);
    let leaf_spki = der_seq(&[spki_alg, der_bit_string(leaf_key.public_key().as_ref())]);

    // CA cert: BasicConstraints CA:TRUE (critical).
    let ca_bc_val = der_seq(&[der_tlv(0x01, &[0xff])]);
    let ca_bc_ext = der_seq(&[
        oid_basic_constraints.clone(),
        der_tlv(0x01, &[0xff]),
        der_tlv(0x04, &ca_bc_val),
    ]);
    let ca_tbs = der_seq(&[
        version.clone(),
        der_tlv(0x02, &[0x01]),
        sig_alg.clone(),
        ca_name.clone(),
        validity.clone(),
        ca_name.clone(),
        ca_spki,
        der_tlv(0xa3, &der_seq(&[ca_bc_ext])),
    ]);
    let ca_sig = ca_key.sign(&rng, &ca_tbs).expect("sign CA tbs");
    let ca_cert = CertificateDer::from(der_seq(&[
        ca_tbs,
        sig_alg.clone(),
        der_bit_string(ca_sig.as_ref()),
    ]));

    // Leaf cert: BasicConstraints CA:FALSE + SAN DNS:localhost, signed by CA.
    let leaf_bc_val = der_seq(&[]);
    let leaf_bc_ext = der_seq(&[
        oid_basic_constraints,
        der_tlv(0x01, &[0xff]),
        der_tlv(0x04, &leaf_bc_val),
    ]);
    let san_val = der_seq(&[der_tlv(0x82, b"localhost")]);
    let san_ext = der_seq(&[oid_san, der_tlv(0x04, &san_val)]);
    let leaf_tbs = der_seq(&[
        version,
        der_tlv(0x02, &[0x02]),
        sig_alg.clone(),
        ca_name,
        validity,
        leaf_name,
        leaf_spki,
        der_tlv(0xa3, &der_seq(&[leaf_bc_ext, san_ext])),
    ]);
    let leaf_sig = ca_key.sign(&rng, &leaf_tbs).expect("sign leaf tbs");
    let leaf_cert = CertificateDer::from(der_seq(&[
        leaf_tbs,
        sig_alg,
        der_bit_string(leaf_sig.as_ref()),
    ]));

    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(leaf_pkcs8.as_ref().to_vec()));
    let mut roots = RootCertStore::empty();
    roots.add(ca_cert).expect("add CA root cert");
    (leaf_cert, key, Arc::new(roots))
}

#[derive(Debug)]
struct FakeKtlsSock {
    _tx: KtlsCipherInfo,
    _rx: KtlsCipherInfo,
}

struct FakeKtlsBackend {
    probe: KtlsProbe,
    attach_err: Option<io::ErrorKind>,
}

impl KtlsBackend for FakeKtlsBackend {
    type Sock = u32;
    type KtlsSock = FakeKtlsSock;

    fn ktls_probe(&self) -> KtlsProbe {
        self.probe
    }

    fn attach_ktls_ulp(&self, _sock: &Self::Sock) -> io::Result<()> {
        match self.attach_err {
            Some(kind) => Err(io::Error::new(kind, "simulated ULP refusal")),
            None => Ok(()),
        }
    }

    fn configure_ktls(
        &self,
        _sock: Self::Sock,
        tx: KtlsCipherInfo,
        rx: KtlsCipherInfo,
    ) -> Result<Self::KtlsSock, (io::Error, Self::Sock)> {
        Ok(FakeKtlsSock { _tx: tx, _rx: rx })
    }
}

const ALL_KTLS: KtlsProbe = KtlsProbe::Supported {
    tls12_gcm: true,
    tls13_gcm: true,
    chacha20: true,
};

fn drive_handshake_pair<K>(client: &mut TlsDriver<K>, server: &mut TlsDriver<K>, probe: KtlsProbe) {
    let mut c2s = Vec::new();
    let mut s2c = Vec::new();
    for _ in 0..16 {
        c2s.clear();
        let _ = client
            .drain_outbound_ciphertext(&mut c2s)
            .expect("c2s drain");
        if !c2s.is_empty() {
            server.feed_ciphertext(&c2s, probe).expect("server feed");
        }
        s2c.clear();
        let _ = server
            .drain_outbound_ciphertext(&mut s2c)
            .expect("s2c drain");
        if !s2c.is_empty() {
            client.feed_ciphertext(&s2c, probe).expect("client feed");
        }
        if client.phase() != TlsPhase::Handshaking
            && server.phase() != TlsPhase::Handshaking
            && !client.wants_write()
            && !server.wants_write()
        {
            break;
        }
    }
}

#[test]
fn provider_exposes_tls13_and_tls12_suites_and_is_stable() {
    let first = provider();
    let second = provider();
    assert!(
        Arc::ptr_eq(first, second),
        "provider() must return the same Arc instance across repeated calls"
    );

    let suites: Vec<CipherSuite> = first.cipher_suites.iter().map(|s| s.suite()).collect();
    for required in [
        CipherSuite::TLS13_AES_128_GCM_SHA256,
        CipherSuite::TLS13_AES_256_GCM_SHA384,
        CipherSuite::TLS13_CHACHA20_POLY1305_SHA256,
    ] {
        assert!(
            suites.contains(&required),
            "provider() missing required TLS 1.3 cipher suite {required:?}"
        );
    }

    let has_tls12 = first
        .cipher_suites
        .iter()
        .any(|s| s.version().version == ProtocolVersion::TLSv1_2);
    assert!(
        has_tls12,
        "provider() must include at least one TLS 1.2 cipher suite"
    );
}

#[cfg(feature = "http3")]
#[test]
fn quinn_proto_configs_construct_cleanly() {
    use quinn_proto::{EndpointConfig, TransportConfig};

    let endpoint = EndpointConfig::default();
    let transport = TransportConfig::default();
    assert!(endpoint.get_max_udp_payload_size() >= 1200);
    assert!(!format!("{transport:?}").is_empty());

    let (cert, key, roots) = generate_test_cert();
    let mut s_opts = TlsServerOptions::new(ServerCertSource::Single {
        certs: vec![cert],
        key,
    });
    s_opts.alpn_protocols = vec![AlpnProtocol::Http3];
    s_opts.tls_versions = vec![TlsProtocolVersion::Tls13];
    let _ = TlsServerConfig::new_quic(s_opts).expect("valid QUIC server config");

    let mut c_opts = TlsClientOptions::new(ClientTrust::RootStore(roots));
    c_opts.alpn_protocols = vec![AlpnProtocol::Http3];
    c_opts.tls_versions = vec![TlsProtocolVersion::Tls13];
    let _ = TlsClientConfig::new_quic(c_opts).expect("valid QUIC client config");
}

#[test]
fn tls_enums_and_config_validation_enforce_bounds() {
    for raw in 0..=2u8 {
        assert_eq!(TlsOffloadMode::from_u8(raw).map(|v| v as u8), Some(raw));
        assert_eq!(AlpnProtocol::from_u8(raw).map(|v| v as u8), Some(raw));
    }
    assert_eq!(TlsOffloadMode::from_u8(3), None);
    assert_eq!(AlpnProtocol::from_u8(3), None);
    for raw in 0..=4u8 {
        assert_eq!(TlsPhase::from_u8(raw).map(|v| v as u8), Some(raw));
    }
    assert_eq!(TlsPhase::from_u8(5), None);
    for raw in 0..=1u8 {
        assert_eq!(TlsProtocolVersion::from_u8(raw).map(|v| v as u8), Some(raw));
    }
    assert_eq!(TlsProtocolVersion::from_u8(2), None);
    for p in [
        AlpnProtocol::Http3,
        AlpnProtocol::Http2,
        AlpnProtocol::Http11,
    ] {
        assert_eq!(AlpnProtocol::from_wire_bytes(p.as_wire_bytes()), Some(p));
    }

    let (_, _, roots) = generate_test_cert();
    let mut bad_alpn = TlsClientOptions::new(ClientTrust::RootStore(Arc::clone(&roots)));
    bad_alpn.alpn_protocols = vec![AlpnProtocol::Http3];
    assert!(matches!(
        TlsClientConfig::new(bad_alpn),
        Err(TlsConfigError::Http3NotAllowedOnTcp)
    ));

    let mut bad_retire = TlsClientOptions::new(ClientTrust::RootStore(roots));
    bad_retire.ktls_tx_rekey_retire_records = MAX_KTLS_TX_REKEY_RETIRE_RECORDS + 1;
    assert!(matches!(
        TlsClientConfig::new(bad_retire),
        Err(TlsConfigError::InvalidKtlsTxRetireRecords(_))
    ));
}

#[test]
fn userspace_tls13_and_tls12_handshakes_alpn_data_and_close_notify_vs_raw_eof() {
    let (cert, key, roots) = generate_test_cert();
    for version in [TlsProtocolVersion::Tls13, TlsProtocolVersion::Tls12] {
        let mut s_opts = TlsServerOptions::new(ServerCertSource::Single {
            certs: vec![cert.clone()],
            key: key.clone_key(),
        });
        s_opts.tls_versions = vec![version];
        s_opts.alpn_protocols = vec![AlpnProtocol::Http2, AlpnProtocol::Http11];
        s_opts.offload = TlsOffloadMode::UserspaceOnly;
        let s_cfg = TlsServerConfig::new(s_opts).expect("server cfg");

        let mut c_opts = TlsClientOptions::new(ClientTrust::RootStore(Arc::clone(&roots)));
        c_opts.tls_versions = vec![version];
        c_opts.alpn_protocols = vec![AlpnProtocol::Http11];
        c_opts.offload = TlsOffloadMode::UserspaceOnly;
        let c_cfg = TlsClientConfig::new(c_opts).expect("client cfg");

        let mut client = c_cfg
            .new_driver::<FakeKtlsSock>(ServerName::try_from("localhost").unwrap())
            .unwrap();
        let mut server = s_cfg.new_driver::<FakeKtlsSock>().unwrap();
        drive_handshake_pair(&mut client, &mut server, KtlsProbe::Unsupported);

        assert_eq!(client.phase(), TlsPhase::Userspace);
        assert_eq!(server.phase(), TlsPhase::Userspace);
        assert_eq!(client.negotiated_alpn(), Some(AlpnProtocol::Http11));
        assert_eq!(server.negotiated_alpn(), Some(AlpnProtocol::Http11));
        assert_eq!(client.negotiated_alpn_bytes(), Some(b"http/1.1".as_slice()));

        // Exchange plaintext in both directions.
        client.write_plaintext(b"GET / HTTP/1.1\r\n\r\n").unwrap();
        let mut wire = Vec::new();
        client.drain_outbound_ciphertext(&mut wire).unwrap();
        server
            .feed_ciphertext(&wire, KtlsProbe::Unsupported)
            .unwrap();
        assert_eq!(
            server.drain_plaintext().as_slice(),
            b"GET / HTTP/1.1\r\n\r\n"
        );

        // Raw EOF before close_notify reports RawEof.
        assert_eq!(client.on_transport_eof(), TlsCloseKind::RawEof);

        // Server sends close_notify -> client observes CloseNotify.
        server.queue_close_notify();
        wire.clear();
        server.drain_outbound_ciphertext(&mut wire).unwrap();
        let step = client
            .feed_ciphertext(&wire, KtlsProbe::Unsupported)
            .unwrap();
        assert!(step.received_close_notify);
        assert_eq!(client.on_transport_eof(), TlsCloseKind::CloseNotify);
    }
}

#[test]
fn coalesced_finished_plus_appdata_and_straddling_record_cutover_to_ktls() {
    let (cert, key, roots) = generate_test_cert();
    let mut s_opts = TlsServerOptions::new(ServerCertSource::Single {
        certs: vec![cert],
        key,
    });
    s_opts.tls_versions = vec![TlsProtocolVersion::Tls13];
    s_opts.offload = TlsOffloadMode::Auto;
    let s_cfg = TlsServerConfig::new(s_opts).unwrap();

    let mut c_opts = TlsClientOptions::new(ClientTrust::RootStore(roots));
    c_opts.tls_versions = vec![TlsProtocolVersion::Tls13];
    c_opts.offload = TlsOffloadMode::UserspaceOnly;
    let c_cfg = TlsClientConfig::new(c_opts).unwrap();

    let mut client = c_cfg
        .new_driver::<FakeKtlsSock>(ServerName::try_from("localhost").unwrap())
        .unwrap();
    let mut server = s_cfg.new_driver::<FakeKtlsSock>().unwrap();

    // ClientHello -> ServerHello..Finished
    let mut buf = Vec::new();
    client.drain_outbound_ciphertext(&mut buf).unwrap();
    server.feed_ciphertext(&buf, ALL_KTLS).unwrap();
    buf.clear();
    server.drain_outbound_ciphertext(&mut buf).unwrap();
    client
        .feed_ciphertext(&buf, KtlsProbe::Unsupported)
        .unwrap();
    assert_eq!(client.phase(), TlsPhase::Userspace);

    // Coalesce Client Finished + two HTTP application data records into one TCP stream!
    client
        .write_plaintext(b"GET /first HTTP/1.1\r\n\r\n")
        .unwrap();
    let mut coalesced = Vec::new();
    client.drain_outbound_ciphertext(&mut coalesced).unwrap();

    client
        .write_plaintext(b"GET /second HTTP/1.1\r\n\r\n")
        .unwrap();
    let mut second_rec = Vec::new();
    client.drain_outbound_ciphertext(&mut second_rec).unwrap();

    // Append ONLY the first half of `second_rec` so a single straddling partial record sits at
    // the tail of server's `raw_cipher_buf` during `DrainingForKtls`!
    let split_at = 11.min(second_rec.len() - 1);
    coalesced.extend_from_slice(&second_rec[..split_at]);

    let step = server.feed_ciphertext(&coalesced, ALL_KTLS).unwrap();
    assert_eq!(step.phase, TlsPhase::DrainingForKtls);
    assert_eq!(
        step.missing_record_bytes,
        Some(second_rec.len() - split_at),
        "must request exact remaining bytes of straddling record"
    );
    assert_eq!(
        server.drain_plaintext().as_slice(),
        b"GET /first HTTP/1.1\r\n\r\n"
    );

    // Cutover guard MUST refuse while straddling record is incomplete!
    let backend = FakeKtlsBackend {
        probe: ALL_KTLS,
        attach_err: None,
    };
    let sock = match server
        .try_cutover_to_ktls(&backend, 7, false, false)
        .unwrap()
    {
        CutoverOutcome::NotReady(s) => s,
        other => panic!("expected NotReady while straddling record buffered, got {other:?}"),
    };

    // Feed exact missing bytes of the straddling record.
    let step2 = server
        .feed_ciphertext(&second_rec[split_at..], ALL_KTLS)
        .unwrap();
    assert_eq!(step2.phase, TlsPhase::DrainingForKtls);
    assert_eq!(step2.missing_record_bytes, None);
    assert_eq!(
        server.drain_plaintext().as_slice(),
        b"GET /second HTTP/1.1\r\n\r\n"
    );

    // Drain any post-handshake server outbound bytes (e.g., NewSessionTicket).
    buf.clear();
    server.drain_outbound_ciphertext(&mut buf).unwrap();

    // Cutover guard must still refuse if in_flight_tx or in_flight_rx is true!
    let sock = match server
        .try_cutover_to_ktls(&backend, sock, true, false)
        .unwrap()
    {
        CutoverOutcome::NotReady(s) => s,
        other => panic!("expected NotReady with in_flight_tx, got {other:?}"),
    };
    let sock = match server
        .try_cutover_to_ktls(&backend, sock, false, true)
        .unwrap()
    {
        CutoverOutcome::NotReady(s) => s,
        other => panic!("expected NotReady with in_flight_rx, got {other:?}"),
    };

    // All preconditions satisfied -> atomic cutover succeeds!
    let outcome = server
        .try_cutover_to_ktls(&backend, sock, false, false)
        .expect("cutover succeeds");
    assert!(matches!(outcome, CutoverOutcome::KernelOffload));
    assert_eq!(server.phase(), TlsPhase::KernelOffload);
    assert!(server.ktls_sock().is_some());
}

#[test]
fn attach_ktls_ulp_refusal_falls_back_losslessly_in_auto_and_fails_in_require_ktls() {
    let (cert, key, roots) = generate_test_cert();

    for mode in [TlsOffloadMode::Auto, TlsOffloadMode::RequireKtls] {
        let mut s_opts = TlsServerOptions::new(ServerCertSource::Single {
            certs: vec![cert.clone()],
            key: key.clone_key(),
        });
        s_opts.offload = mode;
        let s_cfg = TlsServerConfig::new(s_opts).unwrap();

        let mut c_opts = TlsClientOptions::new(ClientTrust::RootStore(Arc::clone(&roots)));
        c_opts.offload = TlsOffloadMode::UserspaceOnly;
        let c_cfg = TlsClientConfig::new(c_opts).unwrap();

        let mut client = c_cfg
            .new_driver::<FakeKtlsSock>(ServerName::try_from("localhost").unwrap())
            .unwrap();
        let mut server = s_cfg.new_driver::<FakeKtlsSock>().unwrap();
        drive_handshake_pair(&mut client, &mut server, ALL_KTLS);
        assert_eq!(server.phase(), TlsPhase::DrainingForKtls);

        let refusing_backend = FakeKtlsBackend {
            probe: ALL_KTLS,
            attach_err: Some(io::ErrorKind::NotFound), // simulates ENOENT (tls module absent)
        };

        match mode {
            TlsOffloadMode::Auto => {
                let outcome = server
                    .try_cutover_to_ktls(&refusing_backend, 9, false, false)
                    .expect("Auto mode must fall back without error");
                assert!(matches!(outcome, CutoverOutcome::FallbackUserspace(9)));
                assert_eq!(server.phase(), TlsPhase::Userspace);

                // Prove rustls session is completely intact by exchanging HTTP data!
                client.write_plaintext(b"still-alive").unwrap();
                let mut wire = Vec::new();
                client.drain_outbound_ciphertext(&mut wire).unwrap();
                server.feed_ciphertext(&wire, ALL_KTLS).unwrap();
                assert_eq!(server.drain_plaintext().as_slice(), b"still-alive");
            }
            TlsOffloadMode::RequireKtls => {
                let (err, returned_sock) = server
                    .try_cutover_to_ktls(&refusing_backend, 9, false, false)
                    .expect_err("RequireKtls must fail on ULP refusal");
                assert_eq!(returned_sock, 9);
                assert!(matches!(err, TlsError::KtlsUnavailable(_)));
            }
            TlsOffloadMode::UserspaceOnly => unreachable!(),
        }
    }
}

#[test]
fn ktls_control_records_ticket_cap_key_update_and_proactive_tx_retirement() {
    let (_, _, roots) = generate_test_cert();
    let mut opts = TlsClientOptions::new(ClientTrust::RootStore(roots));
    opts.max_post_handshake_tickets = 2;
    opts.ktls_tx_rekey_retire_records = 3;
    let cfg = TlsClientConfig::new(opts).unwrap();
    let mut driver = cfg
        .new_driver::<FakeKtlsSock>(ServerName::try_from("localhost").unwrap())
        .unwrap();

    assert_eq!(
        driver
            .handle_ktls_record(TlsRecordType::APPLICATION_DATA, b"http")
            .unwrap(),
        KtlsRecordAction::ApplicationData
    );

    // Two NewSessionTicket records succeed; 3rd trips max_post_handshake_tickets = 2.
    assert_eq!(
        driver
            .handle_ktls_record(TlsRecordType::HANDSHAKE, &[4, 0, 0, 1, 0xaa])
            .unwrap(),
        KtlsRecordAction::NewSessionTicket
    );
    assert_eq!(
        driver
            .handle_ktls_record(TlsRecordType::HANDSHAKE, &[4, 0, 0, 1, 0xbb])
            .unwrap(),
        KtlsRecordAction::NewSessionTicket
    );
    assert!(matches!(
        driver.handle_ktls_record(TlsRecordType::HANDSHAKE, &[4, 0, 0, 1, 0xcc]),
        Err(TlsError::TooManyTlsTickets { max: 2 })
    ));

    // KeyUpdate latches rx_stopped_on_key_update and requests graceful retirement.
    assert!(!driver.is_rx_stopped_on_key_update());
    assert_eq!(
        driver
            .handle_ktls_record(TlsRecordType::HANDSHAKE, &[24, 0, 0, 1, 0])
            .unwrap(),
        KtlsRecordAction::RetireOnKeyUpdate
    );
    assert!(driver.is_rx_stopped_on_key_update());

    // close_notify alert sets received_close_notify; fatal alert returns Err(Alert).
    assert_eq!(
        driver
            .handle_ktls_record(TlsRecordType::ALERT, &CLOSE_NOTIFY_ALERT)
            .unwrap(),
        KtlsRecordAction::CloseNotify
    );
    assert_eq!(driver.on_transport_eof(), TlsCloseKind::CloseNotify);
    assert!(matches!(
        driver.handle_ktls_record(TlsRecordType::ALERT, &[2, 40]),
        Err(TlsError::Alert(40))
    ));

    // Unexpected record type signals fatal [2, 10] unexpected_message + close.
    assert_eq!(
        driver
            .handle_ktls_record(TlsRecordType::CHANGE_CIPHER_SPEC, &[1])
            .unwrap(),
        KtlsRecordAction::SendUnexpectedMessageAndClose(20)
    );

    // Proactive TX record retirement triggers at configured threshold (3).
    assert!(!driver.record_tx_sent(1));
    assert!(!driver.record_tx_sent(1));
    assert!(driver.record_tx_sent(1));
    assert_eq!(driver.tx_records_sent(), 3);

    // Verify probe support helper across cipher families.
    let gcm13_only = KtlsProbe::Supported {
        tls12_gcm: false,
        tls13_gcm: true,
        chacha20: false,
    };
    for suite in provider().cipher_suites.iter().copied() {
        let expected = matches!(
            suite.suite(),
            CipherSuite::TLS13_AES_128_GCM_SHA256 | CipherSuite::TLS13_AES_256_GCM_SHA384
        );
        assert_eq!(ktls_probe_supports_suite(gcm13_only, suite), expected);
        assert!(!ktls_probe_supports_suite(KtlsProbe::Unsupported, suite));
    }
}

#[test]
fn extracted_secrets_conversion_supports_aes128_aes256_and_chacha20_for_tls12_and_tls13() {
    use rustls::crypto::cipher::{AeadKey, Iv};
    use rustls::{ConnectionTrafficSecrets, ExtractedSecrets};

    // Direct AES-256-GCM and ChaCha20-Poly1305 conversion for both TLS 1.3 and TLS 1.2.
    for version in [ProtocolVersion::TLSv1_3, ProtocolVersion::TLSv1_2] {
        let aes256 = ExtractedSecrets {
            tx: (
                3,
                ConnectionTrafficSecrets::Aes256Gcm {
                    key: AeadKey::from([0x55; 32]),
                    iv: Iv::new([0x66; 12]),
                },
            ),
            rx: (
                4,
                ConnectionTrafficSecrets::Aes256Gcm {
                    key: AeadKey::from([0x77; 32]),
                    iv: Iv::new([0x88; 12]),
                },
            ),
        };
        let (tx, rx) = extracted_secrets_to_ktls(version, aes256).expect("aes256");
        assert_eq!(format!("{tx:?}"), "KtlsCipherInfo([REDACTED])");
        assert_eq!(format!("{rx:?}"), "KtlsCipherInfo([REDACTED])");

        let chacha = ExtractedSecrets {
            tx: (
                5,
                ConnectionTrafficSecrets::Chacha20Poly1305 {
                    key: AeadKey::from([0x99; 32]),
                    iv: Iv::new([0xaa; 12]),
                },
            ),
            rx: (
                6,
                ConnectionTrafficSecrets::Chacha20Poly1305 {
                    key: AeadKey::from([0xbb; 32]),
                    iv: Iv::new([0xcc; 12]),
                },
            ),
        };
        assert!(extracted_secrets_to_ktls(version, chacha).is_ok());
    }

    // Real TLS 1.2 and TLS 1.3 handshakes extracting live secrets (including AES-128-GCM
    // 16-byte AeadKey + 12-byte IV split into 4B salt + 8B iv) through full cutover.
    let (cert, key, roots) = generate_test_cert();
    for version in [TlsProtocolVersion::Tls13, TlsProtocolVersion::Tls12] {
        let mut s_opts = TlsServerOptions::new(ServerCertSource::Single {
            certs: vec![cert.clone()],
            key: key.clone_key(),
        });
        s_opts.tls_versions = vec![version];
        s_opts.offload = TlsOffloadMode::RequireKtls;
        let s_cfg = TlsServerConfig::new(s_opts).unwrap();

        let mut c_opts = TlsClientOptions::new(ClientTrust::RootStore(Arc::clone(&roots)));
        c_opts.tls_versions = vec![version];
        c_opts.offload = TlsOffloadMode::RequireKtls;
        let c_cfg = TlsClientConfig::new(c_opts).unwrap();

        let mut client = c_cfg
            .new_driver::<FakeKtlsSock>(ServerName::try_from("localhost").unwrap())
            .unwrap();
        let mut server = s_cfg.new_driver::<FakeKtlsSock>().unwrap();
        drive_handshake_pair(&mut client, &mut server, ALL_KTLS);

        let backend = FakeKtlsBackend {
            probe: ALL_KTLS,
            attach_err: None,
        };
        assert!(matches!(
            client
                .try_cutover_to_ktls(&backend, 1, false, false)
                .expect("client cutover"),
            CutoverOutcome::KernelOffload
        ));
        assert!(matches!(
            server
                .try_cutover_to_ktls(&backend, 2, false, false)
                .expect("server cutover"),
            CutoverOutcome::KernelOffload
        ));
    }
}

#[test]
fn unconfigured_alpn_token_fails_closed_at_handshake_completion() {
    let (cert, key, roots) = generate_test_cert();
    let mut s_opts = TlsServerOptions::new(ServerCertSource::Single {
        certs: vec![cert],
        key,
    });
    s_opts.alpn_protocols = vec![AlpnProtocol::Http2];
    s_opts.offload = TlsOffloadMode::UserspaceOnly;
    let s_cfg = TlsServerConfig::new(s_opts).unwrap();

    // Build a raw rustls client offering a mismatched/unconfigured ALPN ("h2") while restricting
    // the driver's ALPN policy to Http11 only, verifying fail-closed UnconfiguredAlpn.
    let mut c_opts = TlsClientOptions::new(ClientTrust::RootStore(roots));
    c_opts.alpn_protocols = vec![AlpnProtocol::Http2];
    c_opts.offload = TlsOffloadMode::UserspaceOnly;
    let c_cfg = TlsClientConfig::new(c_opts).unwrap();

    let conn = rustls::ClientConnection::new(
        Arc::clone(c_cfg.rustls_config()),
        ServerName::try_from("localhost").unwrap(),
    )
    .unwrap();
    let mut client = TlsDriver::<FakeKtlsSock>::new(
        rustls::Connection::Client(conn),
        TlsOffloadMode::UserspaceOnly,
        super::AlpnPolicy::http(&[AlpnProtocol::Http11], false).unwrap(),
        8,
        1 << 23,
    );
    let mut server = s_cfg.new_driver::<FakeKtlsSock>().unwrap();

    let mut c2s = Vec::new();
    let mut s2c = Vec::new();
    let mut saw_alpn_err = false;
    for _ in 0..8 {
        c2s.clear();
        let _ = client.drain_outbound_ciphertext(&mut c2s).unwrap();
        if !c2s.is_empty() {
            server
                .feed_ciphertext(&c2s, KtlsProbe::Unsupported)
                .unwrap();
        }
        s2c.clear();
        let _ = server.drain_outbound_ciphertext(&mut s2c).unwrap();
        if !s2c.is_empty()
            && let Err(TlsError::UnconfiguredAlpn(raw)) =
                client.feed_ciphertext(&s2c, KtlsProbe::Unsupported)
        {
            assert_eq!(raw, b"h2");
            saw_alpn_err = true;
            break;
        }
    }
    assert!(saw_alpn_err, "unconfigured ALPN must fail closed");
    assert!(matches!(
        client.write_plaintext(b"payload"),
        Err(TlsError::InvalidState(_))
    ));
}

#[test]
fn large_over_4096b_tls_record_and_trailing_record_after_close_notify_do_not_corrupt_or_loop() {
    let (cert, key, roots) = generate_test_cert();
    let mut s_opts = TlsServerOptions::new(ServerCertSource::Single {
        certs: vec![cert],
        key,
    });
    s_opts.tls_versions = vec![TlsProtocolVersion::Tls13];
    s_opts.offload = TlsOffloadMode::Auto;
    let s_cfg = TlsServerConfig::new(s_opts).unwrap();

    let mut c_opts = TlsClientOptions::new(ClientTrust::RootStore(roots));
    c_opts.tls_versions = vec![TlsProtocolVersion::Tls13];
    c_opts.offload = TlsOffloadMode::UserspaceOnly;
    let c_cfg = TlsClientConfig::new(c_opts).unwrap();

    let mut client = c_cfg
        .new_driver::<FakeKtlsSock>(ServerName::try_from("localhost").unwrap())
        .unwrap();
    let mut server = s_cfg.new_driver::<FakeKtlsSock>().unwrap();

    // Handshake up to server Waiting for Client Finished.
    let mut buf = Vec::new();
    client.drain_outbound_ciphertext(&mut buf).unwrap();
    server.feed_ciphertext(&buf, ALL_KTLS).unwrap();
    buf.clear();
    server.drain_outbound_ciphertext(&mut buf).unwrap();
    client
        .feed_ciphertext(&buf, KtlsProbe::Unsupported)
        .unwrap();
    assert_eq!(client.phase(), TlsPhase::Userspace);

    // Coalesce Client Finished + a 10 KiB plaintext message (>4096B single TLS record!).
    let big_payload = vec![b'Z'; 10 * 1024];
    client.write_plaintext(&big_payload).unwrap();
    let mut coalesced = Vec::new();
    client.drain_outbound_ciphertext(&mut coalesced).unwrap();
    assert!(coalesced.len() > 10 * 1024);

    let step = server.feed_ciphertext(&coalesced, ALL_KTLS).unwrap();
    assert_eq!(step.phase, TlsPhase::DrainingForKtls);
    assert_eq!(step.missing_record_bytes, None);
    assert_eq!(server.drain_plaintext().as_slice(), big_payload.as_slice());

    // Now send close_notify followed immediately by a trailing fake TLS record in the same
    // buffer during DrainingForKtls: must fail cleanly without spinning forever.
    client.queue_close_notify();
    let mut trailing = Vec::new();
    client.drain_outbound_ciphertext(&mut trailing).unwrap();
    // Append a valid-header trailing TLS application-data record after close_notify.
    trailing.extend_from_slice(&[23, 0x03, 0x03, 0x00, 0x04, 1, 2, 3, 4]);
    let err = server
        .feed_ciphertext(&trailing, ALL_KTLS)
        .expect_err("trailing record after close_notify must fail cleanly");
    assert!(matches!(err, TlsError::UnexpectedTlsRecord(23)));
    assert!(server.received_close_notify());
}

#[test]
fn tls12_gcm_tx_explicit_iv_flips_msb_to_prevent_finished_nonce_reuse() {
    // MSB = 0 -> flipped to 0x8000_0000_0000_0000 (bit 63 = 1, lower 63 bits = 0).
    let msb0 = [0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0];
    let flipped0 = tls12_gcm_tx_explicit_iv(msb0);
    assert_eq!(flipped0, [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]);
    let orig0 = u64::from_be_bytes(msb0);
    let start0 = u64::from_be_bytes(flipped0);
    for seq in 0..16u64 {
        assert_ne!(orig0 ^ seq, start0.wrapping_add(seq));
    }

    // MSB = 1 -> flipped to 0x0000_0000_0000_0000 (bit 63 = 0, lower 63 bits = 0).
    let msb1 = [0x92, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0];
    let flipped1 = tls12_gcm_tx_explicit_iv(msb1);
    assert_eq!(flipped1, [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]);
    let orig1 = u64::from_be_bytes(msb1);
    let start1 = u64::from_be_bytes(flipped1);
    for seq in 0..16u64 {
        assert_ne!(orig1 ^ seq, start1.wrapping_add(seq));
    }
}

#[test]
fn ktls_coalesced_handshake_records_enforce_key_update_and_ticket_cap() {
    let (_, _, roots) = generate_test_cert();
    let mut opts = TlsClientOptions::new(ClientTrust::RootStore(Arc::clone(&roots)));
    opts.max_post_handshake_tickets = 2;
    let cfg = TlsClientConfig::new(opts).unwrap();
    let mut driver = cfg
        .new_driver::<FakeKtlsSock>(ServerName::try_from("localhost").unwrap())
        .unwrap();

    // Coalesced [NewSessionTicket(len=2), KeyUpdate(len=1)] in a single HANDSHAKE record!
    let coalesced_ku = [
        4, 0, 0, 2, 0xaa, 0xbb, // NewSessionTicket
        24, 0, 0, 1, 0x00, // KeyUpdate
    ];
    assert_eq!(
        driver
            .handle_ktls_record(TlsRecordType::HANDSHAKE, &coalesced_ku)
            .unwrap(),
        KtlsRecordAction::RetireOnKeyUpdate
    );
    assert!(driver.is_rx_stopped_on_key_update());

    // Coalesced [NST, NST] pushes total tickets to 3 > max 2 -> TooManyTlsTickets!
    let two_more_tickets = [
        4, 0, 0, 1, 0x01, // ticket 2 (ok)
        4, 0, 0, 1, 0x02, // ticket 3 (exceeds cap 2)
    ];
    assert!(matches!(
        driver.handle_ktls_record(TlsRecordType::HANDSHAKE, &two_more_tickets),
        Err(TlsError::TooManyTlsTickets { max: 2 })
    ));

    // Truncated handshake header or truncated body returns Alert(50) (decode_error).
    assert!(matches!(
        driver.handle_ktls_record(TlsRecordType::HANDSHAKE, &[4, 0]),
        Err(TlsError::Alert(50))
    ));
    assert!(matches!(
        driver.handle_ktls_record(TlsRecordType::HANDSHAKE, &[4, 0, 0, 5, 0x01]),
        Err(TlsError::Alert(50))
    ));
}

fn tcp_pair(
    client_protocols: Vec<bytes::Bytes>,
    server_protocols: Vec<bytes::Bytes>,
    version: TlsProtocolVersion,
) -> (TlsDriver<FakeKtlsSock>, TlsDriver<FakeKtlsSock>) {
    let (cert, key, roots) = generate_test_cert();
    let mut client = TlsClientOptions::new_tcp(ClientTrust::RootStore(roots), client_protocols);
    let mut server = TlsServerOptions::new_tcp(
        ServerCertSource::Single {
            certs: vec![cert],
            key,
        },
        server_protocols,
    );
    client.tls_versions = vec![version];
    server.tls_versions = vec![version];
    let client = TlsClientConfig::new_tcp(client).unwrap();
    let server = TlsServerConfig::new_tcp(server).unwrap();
    assert_eq!(
        client.rustls_config().alpn_protocols,
        client.alpn_protocols()
    );
    assert_eq!(
        server.rustls_config().alpn_protocols,
        server.alpn_protocols()
    );
    (
        client
            .new_driver(ServerName::try_from("localhost").unwrap())
            .unwrap(),
        server.new_driver().unwrap(),
    )
}

#[test]
fn standalone_tcp_negotiates_exact_wire_identifiers_or_omits_alpn() {
    use bytes::Bytes;

    for version in [TlsProtocolVersion::Tls12, TlsProtocolVersion::Tls13] {
        let postgres = Bytes::from_static(b"postgresql");
        let binary = Bytes::from_static(b"\xff\0a");
        for (client_offer, server_offer, expected) in [
            (vec![], vec![], None),
            (
                vec![postgres.clone()],
                vec![postgres.clone()],
                Some(postgres.clone()),
            ),
            (
                vec![postgres.clone(), binary.clone()],
                vec![binary.clone(), postgres],
                Some(binary),
            ),
        ] {
            let (mut client, mut server) = tcp_pair(client_offer, server_offer, version);
            drive_handshake_pair(&mut client, &mut server, KtlsProbe::Unsupported);
            for driver in [&mut client, &mut server] {
                assert_eq!(driver.phase(), TlsPhase::Userspace);
                assert_eq!(driver.negotiated_alpn(), None);
                assert_eq!(driver.negotiated_alpn_bytes(), expected.as_deref());
            }
            let mut wire = Vec::new();
            client.write_plaintext(b"payload").unwrap();
            client.drain_outbound_ciphertext(&mut wire).unwrap();
            let step = server
                .feed_ciphertext(&wire, KtlsProbe::Unsupported)
                .unwrap();
            assert_eq!(step.negotiated_alpn_bytes, expected);
            assert_eq!(step.negotiated_alpn, None);
            assert_eq!(server.drain_plaintext().as_slice(), b"payload");
        }
    }
}

#[test]
fn negotiated_wire_protocol_survives_ktls_cutover() {
    let token = bytes::Bytes::from_static(b"postgresql");
    let (mut client, mut server) = tcp_pair(
        vec![token.clone()],
        vec![token.clone()],
        TlsProtocolVersion::Tls13,
    );
    drive_handshake_pair(&mut client, &mut server, ALL_KTLS);
    let backend = FakeKtlsBackend {
        probe: ALL_KTLS,
        attach_err: None,
    };
    for driver in [&mut client, &mut server] {
        assert!(matches!(
            driver
                .try_cutover_to_ktls(&backend, 1, false, false)
                .unwrap(),
            CutoverOutcome::KernelOffload
        ));
        assert_eq!(driver.negotiated_alpn_bytes(), Some(token.as_ref()));
    }
}

#[test]
fn required_tcp_protocol_rejects_a_peer_without_alpn() {
    let token = bytes::Bytes::from_static(b"postgresql");
    let (mut client, mut server) = tcp_pair(vec![token], vec![], TlsProtocolVersion::Tls13);
    let mut wire = Vec::new();
    client.drain_outbound_ciphertext(&mut wire).unwrap();
    server
        .feed_ciphertext(&wire, KtlsProbe::Unsupported)
        .unwrap();
    wire.clear();
    server.drain_outbound_ciphertext(&mut wire).unwrap();
    assert!(matches!(
        client.feed_ciphertext(&wire, KtlsProbe::Unsupported),
        Err(TlsError::MissingAlpn)
    ));
    assert!(matches!(
        client.write_plaintext(b"payload"),
        Err(TlsError::InvalidState(_))
    ));
}

#[test]
fn tcp_wire_names_obey_tls_length_uniqueness_and_transport_constraints() {
    use bytes::Bytes;

    let (_, _, roots) = generate_test_cert();
    let config = |protocols| {
        TlsClientConfig::new_tcp(TlsClientOptions::new_tcp(
            ClientTrust::RootStore(Arc::clone(&roots)),
            protocols,
        ))
    };
    for length in [0, 256] {
        assert!(
            matches!(config(vec![Bytes::from(vec![0; length])]), Err(TlsConfigError::InvalidAlpnLength(n)) if n == length)
        );
    }
    let max = Bytes::from(vec![0; 255]);
    assert!(config(vec![max.clone()]).is_ok());
    assert!(matches!(
        config(vec![max.clone(), max]),
        Err(TlsConfigError::DuplicateWireAlpn(_))
    ));
    assert!(matches!(
        config(vec![Bytes::from_static(b"h3")]),
        Err(TlsConfigError::Http3NotAllowedOnTcp)
    ));
    let too_long = (0..=255).map(|i| Bytes::from(vec![i; 255])).collect();
    assert!(matches!(
        config(too_long),
        Err(TlsConfigError::AlpnListTooLong(_))
    ));
}

#[test]
fn http_and_quic_constructors_still_require_http_protocols() {
    let (cert, key, roots) = generate_test_cert();
    let client = || {
        let mut opts = TlsClientOptions::new(ClientTrust::RootStore(Arc::clone(&roots)));
        opts.alpn_protocols.clear();
        opts
    };
    let server = || {
        let mut opts = TlsServerOptions::new(ServerCertSource::Single {
            certs: vec![cert.clone()],
            key: key.clone_key(),
        });
        opts.alpn_protocols.clear();
        opts
    };
    assert!(matches!(
        TlsClientConfig::new(client()),
        Err(TlsConfigError::EmptyAlpnProtocols)
    ));
    assert!(matches!(
        TlsServerConfig::new(server()),
        Err(TlsConfigError::EmptyAlpnProtocols)
    ));
    #[cfg(feature = "http3")]
    {
        assert!(matches!(
            TlsClientConfig::new_quic(client()),
            Err(TlsConfigError::EmptyAlpnProtocols)
        ));
        assert!(matches!(
            TlsServerConfig::new_for_quic(server()),
            Err(TlsConfigError::EmptyAlpnProtocols)
        ));
    }
}
