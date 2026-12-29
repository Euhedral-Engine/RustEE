use std::time::{Duration, Instant};

use crate::message::{Authority, Scheme};

use super::{
    AlpnPreference, ConnectPermit, ConnectionPool, DirtyH1Reason, H1AcquireOutcome,
    MuxAcquireOutcome, MuxProtocol, PoolConfig, PoolConfigError, PoolKey, TlsProfileId,
    WaiterRefused,
};

fn key(scheme: Scheme, host: &str, port: Option<u16>, tls: u64, alpn: AlpnPreference) -> PoolKey {
    PoolKey::new(scheme, host, port, TlsProfileId::new(tls), alpn).expect("valid key")
}

#[test]
fn a_refused_transport_preparation_leaves_the_idle_connection_available() {
    let config = PoolConfig {
        max_total_connections: 1,
        max_connections_per_origin: 1,
        max_idle_per_origin: 1,
        max_total_idle: 1,
        ..PoolConfig::default()
    };
    let origin = key(
        Scheme::Http,
        "idle.test",
        None,
        0,
        AlpnPreference::Http1Only,
    );
    let other = key(Scheme::Http, "new.test", None, 0, AlpnPreference::Http2Only);
    let mut pool = ConnectionPool::<u32>::new(config).unwrap();
    let now = Instant::now();
    let H1AcquireOutcome::ConnectNew(permit) = pool.acquire_h1(&origin, now, |_| false, |_| {})
    else {
        panic!("expected one connect permit");
    };
    let idle = pool.activate_h1(permit, 7, now).unwrap();
    let idle = idle.into_clean_idle(true, true, true, true).unwrap();
    assert!(pool.release_h1(idle, now).unwrap().is_none());

    let mut preparations = 0;
    assert!(matches!(
        pool.acquire_h1_prepared(
            &other,
            now,
            |_| false,
            |_| panic!("unexpected eviction"),
            |will_evict| {
                assert!(will_evict);
                preparations += 1;
                false
            }
        ),
        H1AcquireOutcome::AtCapacity
    ));
    assert!(matches!(
        pool.acquire_mux_stream_prepared(
            &other,
            now,
            |_| panic!("unexpected eviction"),
            |will_evict| {
                assert!(will_evict);
                preparations += 1;
                false
            }
        ),
        MuxAcquireOutcome::AtCapacity
    ));
    assert_eq!(preparations, 2);
    assert_eq!(pool.origin_connections(&other), 0);
    assert_eq!(pool.total_connections(), 1);
    let H1AcquireOutcome::Reused(reused) = pool.acquire_h1(&origin, now, |_| false, |_| {}) else {
        panic!("the original idle connection must be reusable");
    };
    assert_eq!(reused.conn(), &7);
}

#[test]
fn bounded_origin_admission_refuses_a_new_origin_and_reuses_vacant_storage() {
    let config = PoolConfig {
        max_origins: Some(1),
        ..PoolConfig::default()
    };
    let mut pool = ConnectionPool::<u32, u32>::new(config).unwrap();
    let left = key(
        Scheme::Http,
        "left.test",
        None,
        0,
        AlpnPreference::Http2Only,
    );
    let right = key(
        Scheme::Http,
        "right.test",
        None,
        0,
        AlpnPreference::Http2Only,
    );
    let now = Instant::now();
    let MuxAcquireOutcome::ConnectNew(permit) = pool.acquire_mux_stream(&left, now, |_| {}) else {
        panic!("first origin must be admitted");
    };
    let first = pool
        .activate_mux(permit, MuxProtocol::Http2, 7, 1, now)
        .unwrap();
    let storage = std::ptr::from_ref(pool.get_mux_entry(first).unwrap());
    assert_eq!(
        pool.enqueue_waiter(&right, 19).unwrap_err().into_waiter(),
        19
    );
    assert!(matches!(
        pool.acquire_mux_stream(&right, now, |_| panic!("refusal cannot evict")),
        MuxAcquireOutcome::AtCapacity
    ));
    assert_eq!(pool.mux_conn(first), Some(&7));
    assert_eq!(pool.retire_mux(first), Some(7));
    assert_eq!(pool.spare_origins.len(), 1);

    let MuxAcquireOutcome::ConnectNew(permit) = pool.acquire_mux_stream(&right, now, |_| {}) else {
        panic!("the returned origin slot must be available");
    };
    let second = pool
        .activate_mux(permit, MuxProtocol::Http2, 19, 1, now)
        .unwrap();
    assert_eq!(
        std::ptr::from_ref(pool.get_mux_entry(second).unwrap()),
        storage
    );
    assert_eq!(pool.mux_conn(second), Some(&19));
    let impossible = PoolConfig {
        max_origins: Some(usize::MAX),
        ..config
    };
    assert!(matches!(
        ConnectionPool::<u32>::new(impossible),
        Err(PoolConfigError::StorageCapacity(usize::MAX))
    ));
}

#[test]
fn a_foreign_mux_lease_can_still_release_at_its_owning_pool() {
    let mut owner = ConnectionPool::<u32>::new(PoolConfig::default()).unwrap();
    let mut other = ConnectionPool::<u32>::new(PoolConfig::default()).unwrap();
    let origin = key(
        Scheme::Http,
        "origin.test",
        None,
        0,
        AlpnPreference::Http2Only,
    );
    let now = Instant::now();
    let connect = |pool: &mut ConnectionPool<u32>, transport| {
        let MuxAcquireOutcome::ConnectNew(permit) = pool.acquire_mux_stream(&origin, now, |_| {})
        else {
            panic!("pool must grant its first permit");
        };
        let id = pool
            .activate_mux(permit, MuxProtocol::Http2, transport, 1, now)
            .unwrap();
        let MuxAcquireOutcome::Stream(lease) = pool.acquire_mux_stream(&origin, now, |_| {}) else {
            panic!("pool must grant the only stream");
        };
        (id, lease)
    };
    let (owner_id, lease) = connect(&mut owner, 41);
    let (other_id, other_lease) = connect(&mut other, 42);
    let stale_id = super::MuxConnId {
        conn_gen: owner_id.conn_gen.wrapping_add(1),
        ..owner_id
    };
    let stale = super::MuxStreamLease { conn_id: stale_id };
    assert_eq!(
        owner.release_mux_stream(stale, now).unwrap_err().conn_id(),
        stale_id
    );
    let lease = other.release_mux_stream(lease, now).unwrap_err();
    assert_eq!(lease.conn_id(), owner_id);
    assert_eq!(other.mux_active_streams(other_id), Some(1));
    assert_eq!(owner.mux_active_streams(owner_id), Some(1));
    assert_eq!(other.total_connections(), 1);
    assert_eq!(owner.total_connections(), 1);

    assert_eq!(owner.retire_mux(owner_id), None);
    assert_eq!(owner.release_mux_stream(lease, now).unwrap(), Some(41));
    assert_eq!(other.release_mux_stream(other_lease, now).unwrap(), None);
    assert_eq!(other.mux_active_streams(other_id), Some(0));
}

#[test]
fn a_foreign_connect_permit_can_still_activate_at_its_owning_pool() {
    let mut owner = ConnectionPool::<Box<u32>>::new(PoolConfig::default()).unwrap();
    let mut foreign = ConnectionPool::<Box<u32>>::new(PoolConfig::default()).unwrap();
    let origin = key(
        Scheme::Http,
        "origin.test",
        None,
        0,
        AlpnPreference::Http1Only,
    );
    let now = Instant::now();
    let H1AcquireOutcome::ConnectNew(permit) = owner.acquire_h1(&origin, now, |_| false, |_| {})
    else {
        panic!("owner must grant a connection");
    };
    let H1AcquireOutcome::ConnectNew(foreign_permit) =
        foreign.acquire_h1(&origin, now, |_| false, |_| {})
    else {
        panic!("other pool must grant its own connection");
    };

    let transport = Box::new(42);
    let ptr = std::ptr::from_ref(transport.as_ref());
    let permit = foreign.abort_connect(permit).unwrap_err();
    let (permit, transport) = foreign.activate_h1(permit, transport, now).unwrap_err();
    let (permit, transport) = foreign
        .activate_mux(permit, MuxProtocol::Http2, transport, 1, now)
        .unwrap_err();
    assert_eq!(std::ptr::from_ref(transport.as_ref()), ptr);
    assert_eq!(foreign.total_connections(), 1);

    let live = owner
        .activate_mux(permit, MuxProtocol::Http2, transport, 1, now)
        .unwrap();
    let conn = owner.retire_mux(live).unwrap();
    assert_eq!(std::ptr::from_ref(conn.as_ref()), ptr);
    foreign.abort_connect(foreign_permit).unwrap();
    assert_eq!(foreign.total_connections(), 0);
}

#[test]
fn an_old_origin_permit_cannot_modify_a_vacant_or_reused_slot() {
    let mut pool = ConnectionPool::<u32>::new(PoolConfig::default()).unwrap();
    let origin = key(
        Scheme::Http,
        "origin.test",
        None,
        0,
        AlpnPreference::Http1Only,
    );
    let now = Instant::now();
    let H1AcquireOutcome::ConnectNew(permit) = pool.acquire_h1(&origin, now, |_| false, |_| {})
    else {
        panic!("pool must grant a connection");
    };
    let stale = ConnectPermit {
        pool_id: permit.pool_id,
        origin_id: permit.origin_id,
        origin_gen: permit.origin_gen,
    };
    pool.abort_connect(permit).unwrap();
    let (stale, conn) = pool.activate_h1(stale, 8, now).unwrap_err();
    assert_eq!(pool.total_connections(), 0);

    let H1AcquireOutcome::ConnectNew(live) = pool.acquire_h1(&origin, now, |_| false, |_| {})
    else {
        panic!("pool must grant another connection");
    };
    assert_eq!(live.origin_id, stale.origin_id);
    assert_ne!(live.origin_gen, stale.origin_gen);
    let (stale, conn) = pool
        .activate_mux(stale, MuxProtocol::Http2, conn, 1, now)
        .unwrap_err();
    assert_eq!(conn, 8);
    assert_eq!(
        pool.abort_connect(stale).unwrap_err().origin_id,
        live.origin_id
    );
    assert_eq!(pool.total_connections(), 1);
    pool.abort_connect(live).unwrap();
    assert_eq!(pool.total_connections(), 0);
}

#[test]
fn foreign_h1_handles_can_still_release_and_close_at_their_owning_pool() {
    let mut owner = ConnectionPool::<Box<u32>>::new(PoolConfig::default()).unwrap();
    let mut foreign = ConnectionPool::<Box<u32>>::new(PoolConfig::default()).unwrap();
    let origin = key(
        Scheme::Http,
        "origin.test",
        None,
        0,
        AlpnPreference::Http1Only,
    );
    let now = Instant::now();
    let H1AcquireOutcome::ConnectNew(permit) = owner.acquire_h1(&origin, now, |_| false, |_| {})
    else {
        panic!("owner must grant a connection");
    };
    let H1AcquireOutcome::ConnectNew(foreign_permit) =
        foreign.acquire_h1(&origin, now, |_| false, |_| {})
    else {
        panic!("other pool must grant its own connection");
    };
    let transport = Box::new(42);
    let ptr = std::ptr::from_ref(transport.as_ref());
    let active = owner.activate_h1(permit, transport, now).unwrap();
    let foreign_active = foreign
        .activate_h1(foreign_permit, Box::new(7), now)
        .unwrap();
    let clean = active.into_clean_idle(true, true, true, true).unwrap();
    let clean = foreign.release_h1(clean, now).unwrap_err();
    assert_eq!(std::ptr::from_ref(clean.conn().as_ref()), ptr);
    assert_eq!(foreign.total_idle_h1(), 0);
    assert!(owner.release_h1(clean, now).unwrap().is_none());

    let H1AcquireOutcome::Reused(active) = owner.acquire_h1(&origin, now, |_| false, |_| {}) else {
        panic!("owner must reuse its idle connection");
    };
    let dirty = active.into_dirty_close(DirtyH1Reason::Canceled);
    let dirty = foreign.close_dirty_h1(dirty).unwrap_err();
    assert_eq!(dirty.reason(), DirtyH1Reason::Canceled);
    assert_eq!(foreign.total_connections(), 1);
    let closed = owner.close_dirty_h1(dirty).unwrap();
    assert_eq!(std::ptr::from_ref(closed.as_ref()), ptr);
    assert_eq!(owner.total_connections(), 0);

    let dirty = foreign_active.into_dirty_close(DirtyH1Reason::Canceled);
    assert_eq!(*foreign.close_dirty_h1(dirty).unwrap(), 7);
}

#[test]
fn enum_discriminants_round_trip() {
    for raw in 0..AlpnPreference::COUNT as u8 {
        let v = AlpnPreference::from_u8(raw).expect("valid AlpnPreference");
        assert_eq!(v as u8, raw);
    }
    assert_eq!(AlpnPreference::from_u8(AlpnPreference::COUNT as u8), None);

    for raw in 0..MuxProtocol::COUNT as u8 {
        let v = MuxProtocol::from_u8(raw).expect("valid MuxProtocol");
        assert_eq!(v as u8, raw);
    }
    assert_eq!(MuxProtocol::from_u8(MuxProtocol::COUNT as u8), None);

    for raw in 0..DirtyH1Reason::COUNT as u8 {
        let v = DirtyH1Reason::from_u8(raw).expect("valid DirtyH1Reason");
        assert_eq!(v as u8, raw);
    }
    assert_eq!(DirtyH1Reason::from_u8(DirtyH1Reason::COUNT as u8), None);
}

#[test]
fn pool_config_validation_rejects_invalid_and_allows_zero_disables() {
    assert!(PoolConfig::default().validate().is_ok());

    // Zero caps cleanly disable idle pooling or refuse connections without panicking.
    for cfg in [
        PoolConfig {
            max_idle_per_origin: 0,
            ..PoolConfig::default()
        },
        PoolConfig {
            max_total_idle: 0,
            ..PoolConfig::default()
        },
        PoolConfig {
            max_connections_per_origin: 0,
            ..PoolConfig::default()
        },
        PoolConfig {
            max_total_connections: 0,
            ..PoolConfig::default()
        },
        PoolConfig {
            max_pending_acquires_per_origin: 0,
            ..PoolConfig::default()
        },
    ] {
        assert!(
            cfg.validate().is_ok(),
            "zero disable must be valid: {cfg:?}"
        );
    }

    assert_eq!(
        PoolConfig {
            max_h2_streams_per_conn: 0,
            ..PoolConfig::default()
        }
        .validate(),
        Err(PoolConfigError::ZeroMaxH2Streams)
    );
    assert_eq!(
        PoolConfig {
            max_h3_streams_per_conn: 0,
            ..PoolConfig::default()
        }
        .validate(),
        Err(PoolConfigError::ZeroMaxH3Streams)
    );
    assert_eq!(
        PoolConfig {
            idle_timeout: Some(Duration::ZERO),
            ..PoolConfig::default()
        }
        .validate(),
        Err(PoolConfigError::ZeroIdleTimeout)
    );
    assert_eq!(
        PoolConfig {
            max_connection_age: Some(Duration::ZERO),
            ..PoolConfig::default()
        }
        .validate(),
        Err(PoolConfigError::ZeroMaxConnectionAge)
    );
    assert_eq!(
        PoolConfig {
            max_connections_per_origin: 10,
            max_total_connections: 4,
            max_idle_per_origin: 2,
            max_total_idle: 4,
            ..PoolConfig::default()
        }
        .validate(),
        Err(PoolConfigError::PerOriginExceedsTotalConnections {
            per_origin: 10,
            total: 4,
        })
    );
    assert_eq!(
        PoolConfig {
            max_idle_per_origin: 8,
            max_total_idle: 4,
            ..PoolConfig::default()
        }
        .validate(),
        Err(PoolConfigError::PerOriginExceedsTotalIdle {
            per_origin: 8,
            total: 4,
        })
    );
    assert_eq!(
        PoolConfig {
            max_idle_per_origin: 8,
            max_connections_per_origin: 4,
            ..PoolConfig::default()
        }
        .validate(),
        Err(PoolConfigError::IdleExceedsPerOriginConnections {
            max_idle: 8,
            max_connections: 4,
        })
    );
    assert_eq!(
        PoolConfig {
            max_total_idle: 20,
            max_total_connections: 10,
            max_connections_per_origin: 10,
            max_idle_per_origin: 8,
            ..PoolConfig::default()
        }
        .validate(),
        Err(PoolConfigError::TotalIdleExceedsTotalConnections {
            max_total_idle: 20,
            max_total_connections: 10,
        })
    );
}

#[test]
fn pool_key_enforces_strict_origin_isolation() {
    let a = key(
        Scheme::Https,
        "Example.COM",
        None,
        1,
        AlpnPreference::Http2OrHttp1,
    );
    let a_explicit = key(
        Scheme::Https,
        "example.com",
        Some(443),
        1,
        AlpnPreference::Http2OrHttp1,
    );
    assert_eq!(a, a_explicit);
    assert_eq!(a.host(), "example.com");
    assert_eq!(a.port(), 443);

    // Distinct scheme, host, port, TLS profile, and ALPN preference never coalesce.
    let diff_scheme = key(
        Scheme::Http,
        "example.com",
        Some(443),
        1,
        AlpnPreference::Http2OrHttp1,
    );
    let diff_host = key(
        Scheme::Https,
        "api.example.com",
        None,
        1,
        AlpnPreference::Http2OrHttp1,
    );
    let diff_port = key(
        Scheme::Https,
        "example.com",
        Some(8443),
        1,
        AlpnPreference::Http2OrHttp1,
    );
    let diff_tls = key(
        Scheme::Https,
        "example.com",
        None,
        2,
        AlpnPreference::Http2OrHttp1,
    );
    let diff_alpn = key(
        Scheme::Https,
        "example.com",
        None,
        1,
        AlpnPreference::Http1Only,
    );

    for other in [diff_scheme, diff_host, diff_port, diff_tls, diff_alpn] {
        assert_ne!(a, other);
    }

    let auth = Authority::parse_static("[::1]:8443").expect("valid ipv6");
    let ipv6_key = PoolKey::from_authority(
        Scheme::Https,
        &auth,
        TlsProfileId::new(7),
        AlpnPreference::Http3Only,
    );
    assert_eq!(ipv6_key.host(), "[::1]");
    assert_eq!(ipv6_key.port(), 8443);

    // Host with embedded port is rejected by PoolKey::new.
    assert!(
        PoolKey::new(
            Scheme::Http,
            "example.com:8080",
            None,
            TlsProfileId::new(0),
            AlpnPreference::Http1Only,
        )
        .is_err()
    );
}

#[test]
fn h1_lifo_reuse_per_origin_cap_and_global_lru_eviction() {
    let cfg = PoolConfig {
        max_idle_per_origin: 2,
        max_total_idle: 3,
        max_connections_per_origin: 3,
        max_total_connections: 6,
        idle_timeout: None,
        max_connection_age: None,
        ..PoolConfig::default()
    };
    let mut pool: ConnectionPool<u32> = ConnectionPool::new(cfg).expect("valid config");
    let k1 = key(
        Scheme::Http,
        "a.example",
        None,
        0,
        AlpnPreference::Http1Only,
    );
    let k2 = key(
        Scheme::Http,
        "b.example",
        None,
        0,
        AlpnPreference::Http1Only,
    );
    let t0 = Instant::now();

    // Open 3 connections on k1.
    let mut conns = Vec::new();
    for id in [10u32, 20, 30] {
        let p = match pool.acquire_h1(&k1, t0, |_| false, |_| {}) {
            H1AcquireOutcome::ConnectNew(p) => p,
            other => panic!("expected ConnectNew, got {other:?}"),
        };
        conns.push(pool.activate_h1(p, id, t0).unwrap());
    }
    // 4th on k1 hits max_connections_per_origin == 3.
    assert!(matches!(
        pool.acquire_h1(&k1, t0, |_| false, |_| {}),
        H1AcquireOutcome::AtCapacity
    ));

    // Release 10, then 20 (both fit in max_idle_per_origin == 2).
    let c30 = conns.pop().unwrap();
    let c20 = conns.pop().unwrap();
    let c10 = conns.pop().unwrap();
    assert_eq!(
        pool.release_h1(c10.into_clean_idle(true, true, true, true).unwrap(), t0)
            .unwrap(),
        None
    );
    assert_eq!(
        pool.release_h1(c20.into_clean_idle(true, true, true, true).unwrap(), t0)
            .unwrap(),
        None
    );
    // Releasing 30 evicts 10 (oldest on k1) while retaining [30, 20] (LIFO top = 30).
    assert_eq!(
        pool.release_h1(c30.into_clean_idle(true, true, true, true).unwrap(), t0)
            .unwrap(),
        Some(10)
    );
    assert_eq!(pool.origin_idle_h1(&k1), 2);
    assert_eq!(pool.total_idle_h1(), 2);

    // Acquire on k1 pops LIFO (30 first, then 20).
    let reused = match pool.acquire_h1(&k1, t0, |_| false, |_| {}) {
        H1AcquireOutcome::Reused(c) => c,
        other => panic!("expected Reused, got {other:?}"),
    };
    assert_eq!(*reused.conn(), 30);
    assert_eq!(
        pool.release_h1(reused.into_clean_idle(true, true, true, true).unwrap(), t0)
            .unwrap(),
        None
    );
    // Global LRU order is now: 20 (oldest), 30 (newest).

    // Open 2 connections on k2 and release them; max_total_idle == 3 evicts global LRU (20).
    let p_b1 = match pool.acquire_h1(&k2, t0, |_| false, |_| {}) {
        H1AcquireOutcome::ConnectNew(p) => p,
        other => panic!("expected ConnectNew, got {other:?}"),
    };
    let b1 = pool.activate_h1(p_b1, 100, t0).unwrap();
    let p_b2 = match pool.acquire_h1(&k2, t0, |_| false, |_| {}) {
        H1AcquireOutcome::ConnectNew(p) => p,
        other => panic!("expected ConnectNew, got {other:?}"),
    };
    let b2 = pool.activate_h1(p_b2, 200, t0).unwrap();

    assert_eq!(
        pool.release_h1(b1.into_clean_idle(true, true, true, true).unwrap(), t0)
            .unwrap(),
        None
    );
    assert_eq!(pool.total_idle_h1(), 3);
    assert_eq!(
        pool.release_h1(b2.into_clean_idle(true, true, true, true).unwrap(), t0)
            .unwrap(),
        Some(20)
    );
    assert_eq!(pool.total_idle_h1(), 3);
    assert_eq!(pool.origin_idle_h1(&k1), 1);
    assert_eq!(pool.origin_idle_h1(&k2), 2);
}

#[test]
fn h1_into_clean_idle_rejects_every_dirty_condition() {
    let mut pool: ConnectionPool<u32> =
        ConnectionPool::new(PoolConfig::default()).expect("valid config");
    let k = key(
        Scheme::Http,
        "dirty.example",
        None,
        0,
        AlpnPreference::Http1Only,
    );
    let t0 = Instant::now();

    let cases = [
        (
            false,
            true,
            true,
            true,
            DirtyH1Reason::IncompleteRequestBody,
        ),
        (true, false, true, true, DirtyH1Reason::IncompleteResponse),
        (true, true, false, true, DirtyH1Reason::NotKeepAlive),
        (true, true, true, false, DirtyH1Reason::UnreadTrailingBytes),
    ];

    for (idx, (req_done, resp_done, keep_alive, buf_empty, expected_reason)) in
        cases.into_iter().enumerate()
    {
        let permit = match pool.acquire_h1(&k, t0, |_| false, |_| {}) {
            H1AcquireOutcome::ConnectNew(p) => p,
            other => panic!("expected ConnectNew, got {other:?}"),
        };
        let active = pool.activate_h1(permit, idx as u32, t0).unwrap();
        let dirty = active
            .into_clean_idle(req_done, resp_done, keep_alive, buf_empty)
            .expect_err("dirty state must never construct CleanH1Conn");
        assert_eq!(dirty.reason(), expected_reason);
        let closed = pool.close_dirty_h1(dirty).unwrap();
        assert_eq!(closed, idx as u32);
        assert_eq!(pool.total_connections(), 0);
        assert_eq!(pool.total_idle_h1(), 0);
    }
}

#[test]
fn zero_caps_disable_idle_pooling_and_refuse_connections_cleanly() {
    let t0 = Instant::now();
    let k = key(
        Scheme::Http,
        "zero.example",
        None,
        0,
        AlpnPreference::Http1Only,
    );

    // Zero max_connections_per_origin / max_total_connections refuses without panic.
    for cfg in [
        PoolConfig {
            max_connections_per_origin: 0,
            ..PoolConfig::default()
        },
        PoolConfig {
            max_total_connections: 0,
            ..PoolConfig::default()
        },
    ] {
        let mut pool: ConnectionPool<u32> = ConnectionPool::new(cfg).expect("valid config");
        assert!(matches!(
            pool.acquire_h1(&k, t0, |_| false, |_| {}),
            H1AcquireOutcome::Refused
        ));
        assert!(matches!(
            pool.acquire_mux_stream(&k, t0, |_| {}),
            MuxAcquireOutcome::Refused
        ));
    }

    // Zero max_idle_per_origin disables idle retention and returns released sockets to close.
    let mut pool: ConnectionPool<u32> = ConnectionPool::new(PoolConfig {
        max_idle_per_origin: 0,
        ..PoolConfig::default()
    })
    .expect("valid config");
    let p = match pool.acquire_h1(&k, t0, |_| false, |_| {}) {
        H1AcquireOutcome::ConnectNew(p) => p,
        other => panic!("expected ConnectNew, got {other:?}"),
    };
    let active = pool.activate_h1(p, 42, t0).unwrap();
    let clean = active.into_clean_idle(true, true, true, true).unwrap();
    assert_eq!(pool.release_h1(clean, t0).unwrap(), Some(42));
    assert_eq!(pool.total_connections(), 0);
    assert_eq!(pool.total_idle_h1(), 0);
}

#[test]
fn stale_idle_h1_is_evicted_before_reuse_and_global_cap_evicts_other_origin_idle() {
    let cfg = PoolConfig {
        max_idle_per_origin: 2,
        max_total_idle: 2,
        max_connections_per_origin: 2,
        max_total_connections: 2,
        idle_timeout: None,
        max_connection_age: None,
        ..PoolConfig::default()
    };
    let mut pool: ConnectionPool<(u32, bool)> = ConnectionPool::new(cfg).expect("valid");
    let k1 = key(
        Scheme::Http,
        "one.example",
        None,
        0,
        AlpnPreference::Http1Only,
    );
    let k2 = key(
        Scheme::Http,
        "two.example",
        None,
        0,
        AlpnPreference::Http1Only,
    );
    let t0 = Instant::now();

    // Populate k1 with one healthy (id=1) and one stale (id=2, pushed last -> top of LIFO).
    let p1 = match pool.acquire_h1(&k1, t0, |_| false, |_| {}) {
        H1AcquireOutcome::ConnectNew(p) => p,
        _ => panic!("expected permit"),
    };
    let c1 = pool.activate_h1(p1, (1, false), t0).unwrap();
    let p2 = match pool.acquire_h1(&k1, t0, |_| false, |_| {}) {
        H1AcquireOutcome::ConnectNew(p) => p,
        _ => panic!("expected permit"),
    };
    let c2 = pool.activate_h1(p2, (2, true), t0).unwrap();

    assert_eq!(
        pool.release_h1(c1.into_clean_idle(true, true, true, true).unwrap(), t0)
            .unwrap(),
        None
    );
    assert_eq!(
        pool.release_h1(c2.into_clean_idle(true, true, true, true).unwrap(), t0)
            .unwrap(),
        None
    );

    // acquire_h1 skips and evicts stale socket 2 and returns healthy socket 1 directly.
    let mut evicted = Vec::new();
    let reused = match pool.acquire_h1(&k1, t0, |(_, stale)| *stale, |c| evicted.push(c.0)) {
        H1AcquireOutcome::Reused(c) => c,
        other => panic!("expected Reused, got {other:?}"),
    };
    assert_eq!(evicted, vec![2]);
    assert_eq!(reused.conn().0, 1);
    assert_eq!(
        pool.release_h1(reused.into_clean_idle(true, true, true, true).unwrap(), t0)
            .unwrap(),
        None
    );

    // Global cap is 2, k1 has 1 idle; open 2 on k2 -> 2nd evicts k1's idle socket!
    let p_b1 = match pool.acquire_h1(&k2, t0, |_| false, |_| {}) {
        H1AcquireOutcome::ConnectNew(p) => p,
        _ => panic!("expected permit"),
    };
    let _b1 = pool.activate_h1(p_b1, (10, false), t0).unwrap();

    let mut global_evicted = Vec::new();
    let p_b2 = match pool.acquire_h1(&k2, t0, |_| false, |c| global_evicted.push(c.0)) {
        H1AcquireOutcome::ConnectNew(p) => p,
        other => panic!("expected ConnectNew after LRU evict, got {other:?}"),
    };
    assert_eq!(global_evicted, vec![1]);
    pool.abort_connect(p_b2).unwrap();
    assert_eq!(pool.total_connections(), 1);
}

#[test]
fn mux_indexed_heap_picks_least_loaded_and_handles_goaway_retirement() {
    let cfg = PoolConfig {
        max_idle_per_origin: 4,
        max_total_idle: 4,
        max_connections_per_origin: 4,
        max_total_connections: 4,
        max_h2_streams_per_conn: 3,
        max_h3_streams_per_conn: 2,
        idle_timeout: None,
        max_connection_age: None,
        ..PoolConfig::default()
    };
    let mut pool: ConnectionPool<u32> = ConnectionPool::new(cfg).expect("valid");
    let k = key(
        Scheme::Https,
        "mux.example",
        None,
        1,
        AlpnPreference::Http2Only,
    );
    let t0 = Instant::now();

    // Activate two H2 connections: conn A (peer cap 2 -> effective 2) and conn B (peer cap 10 -> effective 3).
    let p1 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
        MuxAcquireOutcome::ConnectNew(p) => p,
        other => panic!("expected ConnectNew, got {other:?}"),
    };
    let id_a = pool
        .activate_mux(p1, MuxProtocol::Http2, 100, 2, t0)
        .unwrap();

    // Saturate conn A (2 streams) so a second connection permit is granted.
    let s1 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
        MuxAcquireOutcome::Stream(s) => s,
        other => panic!("expected Stream, got {other:?}"),
    };
    assert_eq!(s1.conn_id(), id_a);
    let s2 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
        MuxAcquireOutcome::Stream(s) => s,
        other => panic!("expected Stream, got {other:?}"),
    };
    assert_eq!(s2.conn_id(), id_a);
    assert_eq!(pool.mux_active_streams(id_a), Some(2));

    // Next acquire opens conn B because conn A hit its peer cap of 2.
    let p2 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
        MuxAcquireOutcome::ConnectNew(p) => p,
        other => panic!("expected ConnectNew, got {other:?}"),
    };
    let id_b = pool
        .activate_mux(p2, MuxProtocol::Http2, 200, 10, t0)
        .unwrap();

    // Release one stream on conn A -> load is A=1, B=0. Next acquire MUST pick B (least loaded).
    assert_eq!(pool.release_mux_stream(s1, t0).unwrap(), None);
    assert_eq!(pool.mux_active_streams(id_a), Some(1));
    assert_eq!(pool.mux_active_streams(id_b), Some(0));

    let s3 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
        MuxAcquireOutcome::Stream(s) => s,
        other => panic!("expected Stream, got {other:?}"),
    };
    assert_eq!(s3.conn_id(), id_b);

    // Send GOAWAY to conn B while s3 is still in flight -> retiring, stays alive until s3 finishes.
    assert_eq!(pool.retire_mux(id_b), None);
    assert_eq!(pool.mux_is_retiring(id_b), Some(true));

    // New streams must pick conn A, never retiring conn B.
    let s4 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
        MuxAcquireOutcome::Stream(s) => s,
        other => panic!("expected Stream, got {other:?}"),
    };
    assert_eq!(s4.conn_id(), id_a);

    // Finishing s3 closes retiring conn B immediately.
    assert_eq!(pool.release_mux_stream(s3, t0).unwrap(), Some(200));
    assert_eq!(pool.mux_conn(id_b), None);
    assert_eq!(pool.origin_mux_connections(&k), 1);

    // Raising conn A's peer cap lets a 3rd stream (matching config cap 3) acquire on A.
    assert!(pool.update_mux_peer_max_streams(id_a, 5));
    let s5 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
        MuxAcquireOutcome::Stream(s) => s,
        other => panic!("expected Stream on A, got {other:?}"),
    };
    assert_eq!(s5.conn_id(), id_a);
    assert_eq!(pool.mux_active_streams(id_a), Some(3));

    // Clean up remaining streams and retire A.
    assert_eq!(pool.release_mux_stream(s2, t0).unwrap(), None);
    assert_eq!(pool.release_mux_stream(s4, t0).unwrap(), None);
    assert_eq!(pool.release_mux_stream(s5, t0).unwrap(), None);
    assert_eq!(pool.retire_mux(id_a), Some(100));
    assert_eq!(pool.total_connections(), 0);
}

#[test]
fn idle_timeout_and_max_connection_age_evict_via_virtual_clock() {
    let cfg = PoolConfig {
        idle_timeout: Some(Duration::from_secs(30)),
        max_connection_age: Some(Duration::from_secs(120)),
        ..PoolConfig::default()
    };
    let mut pool: ConnectionPool<u32> = ConnectionPool::new(cfg).expect("valid");
    let k_h1 = key(
        Scheme::Http,
        "age-h1.example",
        None,
        0,
        AlpnPreference::Http1Only,
    );
    let k_h3 = key(
        Scheme::Https,
        "age-h3.example",
        None,
        1,
        AlpnPreference::Http3Only,
    );
    let t0 = Instant::now();

    // H1 socket created at t0, released at t0 -> expires at t0 + 30s (idle_timeout).
    let p = match pool.acquire_h1(&k_h1, t0, |_| false, |_| {}) {
        H1AcquireOutcome::ConnectNew(p) => p,
        _ => panic!("expected permit"),
    };
    let c = pool.activate_h1(p, 1, t0).unwrap();
    assert_eq!(
        pool.release_h1(c.into_clean_idle(true, true, true, true).unwrap(), t0)
            .unwrap(),
        None
    );

    // At t0 + 29s: still alive.
    let mut evicted = Vec::new();
    assert_eq!(
        pool.evict_expired(t0 + Duration::from_secs(29), |x| evicted.push(x)),
        0
    );
    assert!(evicted.is_empty());

    // At t0 + 30s: idle_timeout evicts H1 socket 1.
    assert_eq!(
        pool.evict_expired(t0 + Duration::from_secs(30), |x| evicted.push(x)),
        1
    );
    assert_eq!(evicted, vec![1]);
    assert_eq!(pool.total_connections(), 0);

    // H3 mux connection created at t0 with an active stream -> stays alive past idle_timeout,
    // retires at max_connection_age (t0 + 120s), and closes when stream finishes.
    let pm = match pool.acquire_mux_stream(&k_h3, t0, |_| {}) {
        MuxAcquireOutcome::ConnectNew(p) => p,
        _ => panic!("expected permit"),
    };
    let h3_id = pool
        .activate_mux(pm, MuxProtocol::Http3, 77, 10, t0)
        .unwrap();
    let lease = match pool.acquire_mux_stream(&k_h3, t0, |_| {}) {
        MuxAcquireOutcome::Stream(s) => s,
        _ => panic!("expected stream"),
    };

    // At t0 + 60s (past idle_timeout, under max_connection_age): active stream keeps it alive.
    evicted.clear();
    assert_eq!(
        pool.evict_expired(t0 + Duration::from_secs(60), |x| evicted.push(x)),
        0
    );
    assert_eq!(pool.mux_is_retiring(h3_id), Some(false));

    // At t0 + 120s (max_connection_age reached): marked retiring, not closed while stream runs.
    assert_eq!(
        pool.evict_expired(t0 + Duration::from_secs(120), |x| evicted.push(x)),
        0
    );
    assert_eq!(pool.mux_is_retiring(h3_id), Some(true));

    // Releasing the last stream closes the aged-out H3 connection.
    assert_eq!(
        pool.release_mux_stream(lease, t0 + Duration::from_secs(121))
            .unwrap(),
        Some(77)
    );
    assert_eq!(pool.total_connections(), 0);
}

#[test]
fn pending_waiter_queue_enforces_bound_fifo_and_cancel() {
    let cfg = PoolConfig {
        max_pending_acquires_per_origin: 2,
        ..PoolConfig::default()
    };
    let mut pool: ConnectionPool<u32, u32> = ConnectionPool::new(cfg).expect("valid");
    let k = key(
        Scheme::Http,
        "wait.example",
        None,
        0,
        AlpnPreference::Http1Only,
    );

    let w1 = pool.enqueue_waiter(&k, 101).expect("slot 1");
    let w2 = pool.enqueue_waiter(&k, 102).expect("slot 2");
    assert_eq!(pool.pending_waiters(&k), 2);

    // 3rd waiter is refused and returned untouched.
    assert_eq!(
        pool.enqueue_waiter(&k, 103),
        Err(WaiterRefused { waiter: 103 })
    );
    assert_eq!(pool.pending_waiters(&k), 2);

    // Cancel w1, leaving w2; enqueue 104, then verify FIFO pop order [102, 104].
    assert_eq!(pool.cancel_waiter(w1), Some(101));
    assert_eq!(pool.cancel_waiter(w1), None);
    let _w4 = pool.enqueue_waiter(&k, 104).expect("slot freed");
    assert_eq!(pool.pop_next_waiter(&k), Some(102));
    assert_eq!(pool.cancel_waiter(w2), None);
    assert_eq!(pool.pop_next_waiter(&k), Some(104));
    assert_eq!(pool.pop_next_waiter(&k), None);
    assert_eq!(pool.pending_waiters(&k), 0);

    // Zero max_pending_acquires_per_origin refuses immediately.
    let mut zero_pool: ConnectionPool<u32, u32> = ConnectionPool::new(PoolConfig {
        max_pending_acquires_per_origin: 0,
        ..PoolConfig::default()
    })
    .expect("valid");
    assert_eq!(
        zero_pool.enqueue_waiter(&k, 55),
        Err(WaiterRefused { waiter: 55 })
    );
}

#[test]
fn explicit_evict_stale_h1_and_release_max_age_and_h3_stream_cap() {
    let cfg = PoolConfig {
        max_idle_per_origin: 4,
        max_total_idle: 4,
        max_connections_per_origin: 4,
        max_total_connections: 4,
        max_h3_streams_per_conn: 2,
        idle_timeout: None,
        max_connection_age: Some(Duration::from_secs(60)),
        ..PoolConfig::default()
    };
    let mut pool: ConnectionPool<(u32, bool)> = ConnectionPool::new(cfg).expect("valid");
    let k_h1 = key(
        Scheme::Http,
        "stale-scan.example",
        None,
        0,
        AlpnPreference::Http1Only,
    );
    let k_h3 = key(
        Scheme::Https,
        "h3-cap.example",
        None,
        1,
        AlpnPreference::Http3Only,
    );
    let t0 = Instant::now();

    // Open 3 H1 sockets concurrently, then release all 3: 1 (stale), 2 (healthy), 3 (stale).
    let mut active = Vec::new();
    for (id, stale) in [(1, true), (2, false), (3, true)] {
        let p = match pool.acquire_h1(&k_h1, t0, |_| false, |_| {}) {
            H1AcquireOutcome::ConnectNew(p) => p,
            other => panic!("expected ConnectNew, got {other:?}"),
        };
        active.push(pool.activate_h1(p, (id, stale), t0).unwrap());
    }
    for c in active {
        assert_eq!(
            pool.release_h1(c.into_clean_idle(true, true, true, true).unwrap(), t0)
                .unwrap(),
            None
        );
    }

    let mut evicted = Vec::new();
    let count = pool.evict_stale_h1(&k_h1, |(_, stale)| *stale, |c| evicted.push(c.0));
    assert_eq!(count, 2);
    assert_eq!(evicted, vec![3, 1]);
    assert_eq!(pool.origin_idle_h1(&k_h1), 1);

    // Reuse healthy socket 2, hold it past max_connection_age, and verify release_h1 closes it.
    let reused = match pool.acquire_h1(&k_h1, t0, |_| false, |_| {}) {
        H1AcquireOutcome::Reused(c) => c,
        _ => panic!("expected Reused"),
    };
    assert_eq!(reused.conn().0, 2);
    assert_eq!(
        pool.release_h1(
            reused.into_clean_idle(true, true, true, true).unwrap(),
            t0 + Duration::from_secs(60),
        )
        .unwrap(),
        Some((2, false))
    );
    assert_eq!(pool.total_connections(), 0);

    // H3 connection clamps concurrent streams to max_h3_streams_per_conn (2) even if peer allows 100.
    let p = match pool.acquire_mux_stream(&k_h3, t0, |_| {}) {
        MuxAcquireOutcome::ConnectNew(p) => p,
        _ => panic!("expected permit"),
    };
    let id = pool
        .activate_mux(p, MuxProtocol::Http3, (99, false), 100, t0)
        .unwrap();
    let s1 = match pool.acquire_mux_stream(&k_h3, t0, |_| {}) {
        MuxAcquireOutcome::Stream(s) => s,
        _ => panic!("expected stream 1"),
    };
    let s2 = match pool.acquire_mux_stream(&k_h3, t0, |_| {}) {
        MuxAcquireOutcome::Stream(s) => s,
        _ => panic!("expected stream 2"),
    };
    assert_eq!(pool.mux_active_streams(id), Some(2));
    // 3rd acquire must open a new connection rather than exceeding max_h3_streams_per_conn.
    let p2 = match pool.acquire_mux_stream(&k_h3, t0, |_| {}) {
        MuxAcquireOutcome::ConnectNew(p) => p,
        other => panic!("expected ConnectNew at H3 cap, got {other:?}"),
    };
    pool.abort_connect(p2).unwrap();
    assert_eq!(pool.release_mux_stream(s1, t0).unwrap(), None);
    assert_eq!(pool.release_mux_stream(s2, t0).unwrap(), None);
    assert_eq!(pool.retire_mux(id), Some((99, false)));
}

#[test]
fn per_origin_cap_evicts_oldest_idle_mux_when_no_idle_h1_exists() {
    let cfg = PoolConfig {
        max_idle_per_origin: 2,
        max_total_idle: 4,
        max_connections_per_origin: 2,
        max_total_connections: 4,
        idle_timeout: None,
        max_connection_age: None,
        ..PoolConfig::default()
    };
    let mut pool: ConnectionPool<u32> = ConnectionPool::new(cfg).expect("valid");
    let k = key(
        Scheme::Https,
        "per-origin-mux.example",
        None,
        1,
        AlpnPreference::Http2OrHttp1,
    );
    let t0 = Instant::now();
    let t1 = t0 + Duration::from_secs(5);

    // Open 2 H2 connections on the same origin, filling max_connections_per_origin == 2.
    // conn 10 has older last_activity_at (t0) and peer_max_streams = 0 (unusable for new mux);
    // conn 20 has newer last_activity_at (t1) and peer_max_streams = 0.
    let p1 = match pool.acquire_mux_stream(&k, t0, |_| {}) {
        MuxAcquireOutcome::ConnectNew(p) => p,
        other => panic!("expected ConnectNew 1, got {other:?}"),
    };
    let id1 = pool
        .activate_mux(p1, MuxProtocol::Http2, 10, 0, t0)
        .unwrap();

    let p2 = match pool.acquire_mux_stream(&k, t1, |_| {}) {
        MuxAcquireOutcome::ConnectNew(p) => p,
        other => panic!("expected ConnectNew 2, got {other:?}"),
    };
    let id2 = pool
        .activate_mux(p2, MuxProtocol::Http2, 20, 0, t1)
        .unwrap();
    assert_eq!(pool.origin_connections(&k), 2);
    assert_eq!(pool.origin_idle_h1(&k), 0);

    // Acquiring a fresh connection at the per-origin cap evicts oldest idle mux conn (10).
    let mut evicted = Vec::new();
    let p3 = match pool.acquire_mux_stream(&k, t1, |c| evicted.push(c)) {
        MuxAcquireOutcome::ConnectNew(p) => p,
        other => panic!("expected ConnectNew after per-origin idle mux evict, got {other:?}"),
    };
    assert_eq!(evicted, vec![10]);
    assert_eq!(pool.mux_conn(id1), None);
    assert_eq!(pool.mux_conn(id2), Some(&20));

    // Activate conn 30 with an active stream, and acquire H1 on the same origin -> evicts
    // remaining idle mux conn 20 while preserving active conn 30.
    let id3 = pool
        .activate_mux(p3, MuxProtocol::Http2, 30, 1, t1)
        .unwrap();
    let s3 = match pool.acquire_mux_stream(&k, t1, |_| {}) {
        MuxAcquireOutcome::Stream(s) => s,
        other => panic!("expected Stream on 30, got {other:?}"),
    };
    assert_eq!(s3.conn_id(), id3);

    evicted.clear();
    let p_h1 = match pool.acquire_h1(&k, t1, |_| false, |c| evicted.push(c)) {
        H1AcquireOutcome::ConnectNew(p) => p,
        other => panic!("expected ConnectNew H1 after idle mux evict, got {other:?}"),
    };
    assert_eq!(evicted, vec![20]);
    assert_eq!(pool.mux_conn(id2), None);
    assert_eq!(pool.mux_active_streams(id3), Some(1));

    // Now both slots on the origin are busy (active mux 30 + connecting H1), so a 3rd acquire
    // returns AtCapacity without disturbing active conn 30.
    assert!(matches!(
        pool.acquire_mux_stream(&k, t1, |_| {}),
        MuxAcquireOutcome::AtCapacity
    ));

    pool.abort_connect(p_h1).unwrap();
    assert_eq!(pool.release_mux_stream(s3, t1).unwrap(), None);
    assert_eq!(pool.retire_mux(id3), Some(30));
    assert_eq!(pool.total_connections(), 0);
}

#[test]
fn pool_wake_chooses_the_oldest_eligible_origin_and_skips_canceled_waiters() {
    let config = PoolConfig {
        max_total_connections: 2,
        max_connections_per_origin: 1,
        max_total_idle: 2,
        max_idle_per_origin: 1,
        ..PoolConfig::default()
    };
    let origin = |host| key(Scheme::Http, host, None, 0, AlpnPreference::Http1Only);
    let blocked = origin("blocked.test");
    let victim = origin("idle.test");
    let old = origin("old.test");
    let young = origin("young.test");
    let now = Instant::now();
    let mut pool = ConnectionPool::<u32, u32>::new(config).unwrap();
    let H1AcquireOutcome::ConnectNew(blocking) = pool.acquire_h1(&blocked, now, |_| false, |_| {})
    else {
        panic!("expected the blocking connection permit");
    };
    let H1AcquireOutcome::ConnectNew(idle) = pool.acquire_h1(&victim, now, |_| false, |_| {})
    else {
        panic!("expected the idle connection permit");
    };
    let active = pool.activate_h1(idle, 7, now).unwrap();
    pool.release_h1(active.into_clean_idle(true, true, true, true).unwrap(), now)
        .unwrap();
    pool.enqueue_waiter(&blocked, 1).unwrap();
    let canceled = pool.enqueue_waiter(&young, 2).unwrap();
    pool.enqueue_waiter(&old, 3).unwrap();
    pool.enqueue_waiter(&young, 4).unwrap();
    assert_eq!(pool.cancel_waiter(canceled), Some(2));
    assert_eq!(
        pool.pop_oldest_eligible_waiter(&victim, pool.waiter_wake_boundary()),
        Some(3)
    );
    assert_eq!(
        pool.pop_oldest_eligible_waiter(&victim, pool.waiter_wake_boundary()),
        Some(4)
    );
    assert_eq!(
        pool.pop_oldest_eligible_waiter(&victim, pool.waiter_wake_boundary()),
        None
    );
    pool.abort_connect(blocking).unwrap();
    assert_eq!(
        pool.pop_oldest_eligible_waiter(&victim, pool.waiter_wake_boundary()),
        Some(1)
    );
    assert_eq!(
        pool.pop_oldest_eligible_waiter(&victim, pool.waiter_wake_boundary()),
        None
    );
}

#[test]
fn bounded_origin_index_reuses_its_capacity_during_key_churn() {
    const LIMIT: usize = 64;
    let mut pool = ConnectionPool::<(), usize>::new(PoolConfig {
        max_origins: Some(LIMIT),
        ..PoolConfig::default()
    })
    .unwrap();
    let capacity = pool.origin_index.capacity();
    let origin = |i| {
        key(
            Scheme::Http,
            &format!("origin-{i}.test"),
            None,
            0,
            AlpnPreference::Http1Only,
        )
    };
    for i in 0..LIMIT {
        pool.enqueue_waiter(&origin(i), i).unwrap();
    }
    for i in LIMIT..2048 {
        assert_eq!(pool.pop_next_waiter(&origin(i - LIMIT)), Some(i - LIMIT));
        pool.enqueue_waiter(&origin(i), i).unwrap();
        assert_eq!(pool.origin_index.len(), LIMIT);
        assert!(pool.origin_index.capacity() <= capacity);
    }
    assert_eq!(pool.pop_next_waiter(&origin(2047)), Some(2047));
}

#[test]
fn a_pool_wake_pass_does_not_consider_a_waiter_requeued_during_that_pass() {
    let origin = key(
        Scheme::Http,
        "wait.test",
        None,
        0,
        AlpnPreference::Http1Only,
    );
    let mut pool = ConnectionPool::<(), u64>::new(PoolConfig::default()).unwrap();
    pool.enqueue_waiter(&origin, 1).unwrap();
    let boundary = pool.waiter_wake_boundary();
    assert_eq!(pool.pop_oldest_eligible_waiter(&origin, boundary), Some(1));
    pool.enqueue_waiter(&origin, 1).unwrap();
    assert_eq!(pool.pop_oldest_eligible_waiter(&origin, boundary), None);
    assert_eq!(
        pool.pop_oldest_eligible_waiter(&origin, pool.waiter_wake_boundary()),
        Some(1)
    );
}

#[test]
fn a_foreign_waiter_id_leaves_both_pools_unchanged() {
    let origin = key(
        Scheme::Http,
        "wait.example",
        None,
        0,
        AlpnPreference::Http1Only,
    );
    let mut first = ConnectionPool::<u32, u32>::new(PoolConfig::default()).unwrap();
    let mut second = ConnectionPool::<u32, u32>::new(PoolConfig::default()).unwrap();
    let first_id = first.enqueue_waiter(&origin, 101).unwrap();
    let second_id = second.enqueue_waiter(&origin, 202).unwrap();

    assert_eq!(first.cancel_waiter(second_id), None);
    assert_eq!(second.cancel_waiter(first_id), None);
    assert_eq!(first.pending_waiters(&origin), 1);
    assert_eq!(second.pending_waiters(&origin), 1);
    assert_eq!(first.cancel_waiter(first_id), Some(101));
    assert_eq!(second.cancel_waiter(second_id), Some(202));
}

#[test]
fn the_pool_issuer_counter_never_reuses_an_id_after_exhaustion() {
    use super::next_pool_id;
    use std::sync::atomic::AtomicU64;

    let counter = AtomicU64::new(u64::MAX - 1);
    assert_eq!(next_pool_id(&counter), u64::MAX - 1);
    assert_eq!(next_pool_id(&counter), u64::MAX);

    for _ in 0..2 {
        assert!(std::panic::catch_unwind(|| next_pool_id(&counter)).is_err());
    }
}
