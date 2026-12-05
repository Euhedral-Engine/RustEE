use std::time::Duration;

use super::{ClientConfig, ClientConfigError, NoRetryPolicy};

#[test]
fn client_config_validates_zero_caps_and_zero_timeouts() {
    assert!(ClientConfig::default().validate().is_ok());

    let c = ClientConfig {
        read_chunk: 0,
        ..ClientConfig::default()
    };
    assert_eq!(c.validate(), Err(ClientConfigError::ZeroReadChunk));

    let c = ClientConfig {
        outbound_drain_batch: 0,
        ..ClientConfig::default()
    };
    assert_eq!(c.validate(), Err(ClientConfigError::ZeroOutboundDrainBatch));

    let c = ClientConfig {
        max_outbound_cmds: 0,
        ..ClientConfig::default()
    };
    assert_eq!(c.validate(), Err(ClientConfigError::ZeroMaxOutboundCmds));

    let c = ClientConfig {
        max_pending_send_bytes: 0,
        ..ClientConfig::default()
    };
    assert_eq!(
        c.validate(),
        Err(ClientConfigError::ZeroMaxPendingSendBytes)
    );

    let c = ClientConfig {
        source_queue_capacity: 0,
        ..ClientConfig::default()
    };
    assert_eq!(
        c.validate(),
        Err(ClientConfigError::ZeroSourceQueueCapacity)
    );

    for field in [
        "connect_timeout",
        "tls_handshake_timeout",
        "read_timeout",
        "write_timeout",
    ] {
        let mut c = ClientConfig::with_retry_policy(NoRetryPolicy);
        match field {
            "connect_timeout" => c.connect_timeout = Some(Duration::ZERO),
            "tls_handshake_timeout" => c.tls_handshake_timeout = Some(Duration::ZERO),
            "read_timeout" => c.read_timeout = Some(Duration::ZERO),
            "write_timeout" => c.write_timeout = Some(Duration::ZERO),
            _ => unreachable!(),
        }
        assert_eq!(c.validate(), Err(ClientConfigError::ZeroTimeout(field)));
    }
}
