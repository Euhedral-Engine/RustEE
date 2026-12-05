use super::{EcnCodepoint, UdpGsoRejected, UdpSocketOptions};

#[test]
fn ecn_codepoint_discriminants_and_tos_bits_round_trip() {
    for (bits, expected) in [
        (0b10u8, EcnCodepoint::Ect0),
        (0b01u8, EcnCodepoint::Ect1),
        (0b11u8, EcnCodepoint::Ce),
    ] {
        assert_eq!(expected.as_u8(), bits);
        assert_eq!(expected.to_tos_bits(), bits);
        assert_eq!(EcnCodepoint::from_u8(bits), Some(expected));
        // DSCP upper bits are masked out by `from_tos_bits`.
        assert_eq!(
            EcnCodepoint::from_tos_bits(0b1011_0000 | bits),
            Some(expected)
        );
    }
    assert_eq!(EcnCodepoint::from_u8(0b00), None);
    assert_eq!(EcnCodepoint::from_u8(0b100), None);
    assert_eq!(EcnCodepoint::from_tos_bits(0b1111_1100), None);
}

#[test]
fn udp_gso_rejected_payload_and_default_options() {
    let err = UdpGsoRejected::error();
    assert!(UdpGsoRejected::is(&err));
    assert!(!UdpGsoRejected::is(&std::io::Error::other("unrelated")));
    assert!(!err.to_string().is_empty());

    let opts = UdpSocketOptions::default();
    assert!(!opts.dual_stack);
    assert!(opts.dont_fragment);
    assert!(opts.enable_pktinfo);
    assert!(opts.enable_ecn);
    assert!(opts.enable_gro);
    assert_eq!(opts.recv_buf_bytes, None);
    assert_eq!(opts.send_buf_bytes, None);
}

#[cfg(all(any(target_os = "linux", target_os = "android"), not(miri)))]
#[test]
fn ipv4_mapped_ipv6_udp_encodes_ip_pktinfo_and_ip_tos_not_ipv6_cmsgs() {
    use std::mem::zeroed;
    use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};

    use super::{UDP_CMSG_WORDS, UdpSendMeta, unix::encode_send_cmsgs};

    let collect_cmsgs = |meta: &UdpSendMeta| -> Vec<(libc::c_int, libc::c_int)> {
        let mut cmsg_buf = [0u64; UDP_CMSG_WORDS];
        // SAFETY: `libc::msghdr` is a C POD struct.
        let mut hdr: libc::msghdr = unsafe { zeroed() };
        encode_send_cmsgs(&mut hdr, &mut cmsg_buf, meta);
        let mut found = Vec::new();
        // SAFETY: `hdr` points into live `cmsg_buf`.
        let mut ptr = unsafe { libc::CMSG_FIRSTHDR(&hdr) };
        while !ptr.is_null() {
            // SAFETY: `ptr` is valid within `cmsg_buf`.
            let chdr = unsafe { *ptr };
            found.push((chdr.cmsg_level, chdr.cmsg_type));
            if chdr.cmsg_level == libc::IPPROTO_IP && chdr.cmsg_type == libc::IP_PKTINFO {
                // SAFETY: `libc::in_pktinfo` is a C POD struct.
                let mut pkt: libc::in_pktinfo = unsafe { zeroed() };
                // SAFETY: `IP_PKTINFO` carries `libc::in_pktinfo`.
                unsafe {
                    std::ptr::copy_nonoverlapping(
                        libc::CMSG_DATA(ptr),
                        std::ptr::from_mut(&mut pkt).cast::<u8>(),
                        size_of::<libc::in_pktinfo>(),
                    );
                }
                assert_eq!(
                    pkt.ipi_spec_dst.s_addr.to_ne_bytes(),
                    Ipv4Addr::LOCALHOST.octets()
                );
            }
            // SAFETY: advancing to next cmsg in `hdr`.
            ptr = unsafe { libc::CMSG_NXTHDR(&hdr, ptr) };
        }
        found
    };

    let mapped_ip = IpAddr::V6(Ipv4Addr::LOCALHOST.to_ipv6_mapped());
    let mapped_peer = SocketAddr::new(mapped_ip, 5555);

    // IPv4-mapped IPv6 peer + mapped local_ip -> IP_PKTINFO + IP_TOS (never IPV6_*).
    let mapped_both = collect_cmsgs(&UdpSendMeta {
        peer: mapped_peer,
        local_ip: Some(mapped_ip),
        ecn: Some(EcnCodepoint::Ect0),
        gso_stride: None,
    });
    assert_eq!(
        mapped_both,
        vec![
            (libc::IPPROTO_IP, libc::IP_PKTINFO),
            (libc::IPPROTO_IP, libc::IP_TOS),
        ]
    );

    // IPv4-mapped IPv6 peer with local_ip = None -> IP_TOS (never IPV6_TCLASS).
    let mapped_peer_only = collect_cmsgs(&UdpSendMeta {
        peer: mapped_peer,
        local_ip: None,
        ecn: Some(EcnCodepoint::Ce),
        gso_stride: None,
    });
    assert_eq!(mapped_peer_only, vec![(libc::IPPROTO_IP, libc::IP_TOS)]);

    // Native IPv6 peer + local_ip -> IPV6_PKTINFO + IPV6_TCLASS.
    let v6_peer = SocketAddr::new(IpAddr::V6(Ipv6Addr::LOCALHOST), 5555);
    let native_v6 = collect_cmsgs(&UdpSendMeta {
        peer: v6_peer,
        local_ip: Some(IpAddr::V6(Ipv6Addr::LOCALHOST)),
        ecn: Some(EcnCodepoint::Ect1),
        gso_stride: None,
    });
    assert_eq!(
        native_v6,
        vec![
            (libc::IPPROTO_IPV6, libc::IPV6_PKTINFO),
            (libc::IPPROTO_IPV6, libc::IPV6_TCLASS),
        ]
    );
}
