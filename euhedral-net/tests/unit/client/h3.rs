use super::*;
use crate::proto::h3::tests::{SERVER_ADDR, make_quic_pair, pump_udp};

pub(crate) fn finish_h3_handshake<P: RetryPolicy>(
    source: &Arc<ClientQuicSource<P>>,
    call: CallState,
) -> ConnectionHandle {
    let mut state = source.state.enter();
    let (mut client, mut server, client_config) =
        make_quic_pair(state.config.h3.clone(), Default::default());
    let mut now = source.station.now();
    let mut client_events = Vec::new();
    let mut client_transmits = Vec::new();
    let handle = client
        .connect(
            now,
            client_config,
            SERVER_ADDR,
            "localhost",
            &mut client_events,
            &mut client_transmits,
        )
        .unwrap();
    let call_id = call.call_id;
    state.handle_to_id.insert(handle.0, 1);
    state.id_to_handle.insert(1, handle);
    state.next_quic_conn_id = 2;
    state.pending_connects.insert(handle.0, call_id);
    state.calls.insert(
        call_id,
        ActiveQuicCall {
            call,
            phase: QuicCallPhase::Connecting { handle },
        },
    );
    pump_udp(
        &mut client,
        &mut server,
        &mut now,
        &mut client_transmits,
        &mut Vec::new(),
        &mut client_events,
        &mut Vec::new(),
        None,
        false,
    );
    assert!(client_events.iter().any(|event| matches!(
        event,
        H3EndpointEvent::Connected { handle: connected } if *connected == handle
    )));
    state.core = client;
    state.io = Weak::new();
    source.process_h3_events(&mut state, &mut client_events);
    handle
}

pub(crate) fn closed<P: RetryPolicy>(
    source: &ClientQuicSource<P>,
    handle: ConnectionHandle,
) -> bool {
    let mut state = source.state.enter();
    !state.live_handles.contains(&handle.0)
        && state
            .core
            .quic_conn_mut(handle)
            .is_none_or(|conn| conn.is_closed())
}

pub(crate) fn fail_io<P: RetryPolicy>(source: &ClientQuicSource<P>) {
    let mut state = source.state.enter();
    source.abort_endpoint(
        &mut state,
        NetError::Io {
            stage: CallStage::Connect,
            error: io::Error::other("test socket failure"),
        },
    );
    source.maybe_finish(&mut state);
}
