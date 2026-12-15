//! TCP and TLS/kTLS `IoFrame` adapters, transport state, and socket I/O submission helpers for
//! [`TcpConnSource`](super::conn::TcpConnSource).

use std::io;
#[cfg(unix)]
use std::os::fd::AsRawFd;
#[cfg(windows)]
use std::os::windows::io::AsRawSocket;
use std::sync::Arc;
use std::sync::atomic::Ordering;

use euhedral_core::frames::{Frame, FrameError, FrameHeader, TypedFrame};
use euhedral_io::{
    AsyncIo, IoBuf, IoDone, IoDoneVectored, IoFrame, OpOptions, OwnedSock, RawSock, VectoredBuf,
};
#[cfg(feature = "tls")]
use euhedral_io::{Cancelled, KtlsSock, LimitPassed, TlsRecordType, TlsRecvDone};

use crate::conn_info::ConnInfoCell;
#[cfg(feature = "tls")]
use crate::error::StreamAbortReason;
use crate::frame::HttpService;
#[cfg(feature = "tls")]
use crate::piece::{Piece, PieceChain};
#[cfg(feature = "tls")]
use crate::proto::h1::H1ServerConn;
#[cfg(all(feature = "tls", feature = "http2"))]
use crate::proto::h2::{H2Conn, H2Role};
#[cfg(feature = "tls")]
use crate::tls::{
    AlpnProtocol, CLOSE_NOTIFY_ALERT, CutoverOutcome, KtlsRecordAction, TlsDriver, TlsPhase,
    UNEXPECTED_MESSAGE_ALERT,
};

#[cfg(feature = "tls")]
use super::HttpServerConfig;
#[cfg(feature = "tls")]
use super::conn::ConnProto;
use super::conn::{ConnControl, TcpConn, TcpConnSource, TcpConnState};

#[cfg(unix)]
#[inline]
pub(crate) fn raw_sock(sock: &OwnedSock) -> RawSock {
    sock.as_raw_fd()
}

#[cfg(windows)]
#[inline]
pub(crate) fn raw_sock(sock: &OwnedSock) -> RawSock {
    sock.as_raw_socket()
}

// ============================================================================
// Zero-closure TCP/TLS IoFrame adapters
// ============================================================================

pub(crate) struct ConnRecvIoFrame<H: HttpService> {
    owner: Arc<TcpConnSource<H>>,
    outcome: Option<IoDone>,
    delivered: bool,
}

impl<H: HttpService> ConnRecvIoFrame<H> {
    pub(crate) fn new(owner: &Arc<TcpConnSource<H>>) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x4854_5450_5245_4356);
        let seed = owner.next_frame_seed();
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                outcome: None,
                delivered: false,
            },
        )
    }

    pub(crate) fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| IoDone {
            buf: IoBuf::default(),
            result: Err(io::Error::new(io::ErrorKind::BrokenPipe, "recv abandoned")),
        });
        self.owner.post_control(ConnControl::RecvDone(done));
    }
}

impl<H: HttpService> IoFrame<IoDone> for ConnRecvIoFrame<H> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: IoDone) {
        self.outcome = Some(outcome);
    }
}

impl<H: HttpService> Frame for ConnRecvIoFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<H: HttpService> Drop for ConnRecvIoFrame<H> {
    fn drop(&mut self) {
        self.deliver();
    }
}

pub(crate) struct ConnSendVecIoFrame<H: HttpService> {
    owner: Arc<TcpConnSource<H>>,
    outcome: Option<IoDoneVectored>,
    delivered: bool,
}

impl<H: HttpService> ConnSendVecIoFrame<H> {
    pub(crate) fn new(owner: &Arc<TcpConnSource<H>>) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x4854_5450_5345_4E44);
        let seed = owner.next_frame_seed();
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                outcome: None,
                delivered: false,
            },
        )
    }

    pub(crate) fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| IoDoneVectored {
            buf: VectoredBuf::new(),
            result: Err(io::Error::new(io::ErrorKind::BrokenPipe, "send abandoned")),
        });
        self.owner
            .post_control(ConnControl::SendDone(Box::new(done)));
    }
}

impl<H: HttpService> IoFrame<IoDoneVectored> for ConnSendVecIoFrame<H> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: IoDoneVectored) {
        self.outcome = Some(outcome);
    }
}

impl<H: HttpService> Frame for ConnSendVecIoFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<H: HttpService> Drop for ConnSendVecIoFrame<H> {
    fn drop(&mut self) {
        self.deliver();
    }
}

#[cfg(feature = "tls")]
pub(crate) struct ConnRecvTlsIoFrame<H: HttpService> {
    owner: Arc<TcpConnSource<H>>,
    outcome: Option<TlsRecvDone>,
    delivered: bool,
}

#[cfg(feature = "tls")]
impl<H: HttpService> ConnRecvTlsIoFrame<H> {
    pub(crate) fn new(owner: &Arc<TcpConnSource<H>>) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x4854_5450_4B52_5801);
        let seed = owner.next_frame_seed();
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                outcome: None,
                delivered: false,
            },
        )
    }

    pub(crate) fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| TlsRecvDone {
            buf: IoBuf::default(),
            result: Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "kTLS recv abandoned",
            )),
        });
        self.owner.post_control(ConnControl::RecvTlsDone(done));
    }
}

#[cfg(feature = "tls")]
impl<H: HttpService> IoFrame<TlsRecvDone> for ConnRecvTlsIoFrame<H> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: TlsRecvDone) {
        self.outcome = Some(outcome);
    }
}

#[cfg(feature = "tls")]
impl<H: HttpService> Frame for ConnRecvTlsIoFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

#[cfg(feature = "tls")]
impl<H: HttpService> Drop for ConnRecvTlsIoFrame<H> {
    fn drop(&mut self) {
        self.deliver();
    }
}

#[cfg(feature = "tls")]
pub(crate) struct ConnSendControlIoFrame<H: HttpService> {
    owner: Arc<TcpConnSource<H>>,
    outcome: Option<IoDone>,
    delivered: bool,
}

#[cfg(feature = "tls")]
impl<H: HttpService> ConnSendControlIoFrame<H> {
    pub(crate) fn new(owner: &Arc<TcpConnSource<H>>) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x4854_5450_4B54_5802);
        let seed = owner.next_frame_seed();
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                outcome: None,
                delivered: false,
            },
        )
    }

    pub(crate) fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| IoDone {
            buf: IoBuf::default(),
            result: Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "kTLS control send abandoned",
            )),
        });
        self.owner.post_control(ConnControl::SendControlDone(done));
    }
}

#[cfg(feature = "tls")]
impl<H: HttpService> IoFrame<IoDone> for ConnSendControlIoFrame<H> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: IoDone) {
        self.outcome = Some(outcome);
    }
}

#[cfg(feature = "tls")]
impl<H: HttpService> Frame for ConnSendControlIoFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

#[cfg(feature = "tls")]
impl<H: HttpService> Drop for ConnSendControlIoFrame<H> {
    fn drop(&mut self) {
        self.deliver();
    }
}

// ============================================================================
// Transport state and TLS/kTLS helpers
// ============================================================================

pub(crate) enum TcpTransport {
    Plain(Option<OwnedSock>),
    #[cfg(feature = "tls")]
    Tls {
        sock: Option<OwnedSock>,
        driver: TlsDriver<KtlsSock>,
        pending_control_alert: Option<[u8; 2]>,
        close_notify_sent: bool,
    },
}

impl TcpTransport {
    /// Takes the connection's info sample if one was asked for, on the plain socket or, after a
    /// kernel-TLS cutover, on the driver's kernel socket.
    pub(crate) fn sample_conn_info(&self, cell: &ConnInfoCell, io: &AsyncIo) {
        if !cell.is_requested() {
            return;
        }
        match self {
            Self::Plain(sock) => {
                if let Some(sock) = sock {
                    cell.sample_if_requested(io, raw_sock(sock));
                }
            }
            #[cfg(feature = "tls")]
            Self::Tls { sock, driver, .. } => {
                if let Some(sock) = sock {
                    cell.sample_if_requested(io, raw_sock(sock));
                } else if let Some(ktls) = driver.ktls_sock() {
                    cell.sample_if_requested(io, ktls);
                }
            }
        }
    }

    pub(crate) fn writes_plain_directly(&self) -> bool {
        match self {
            Self::Plain(_) => true,
            #[cfg(feature = "tls")]
            Self::Tls { driver, .. } => driver.phase() == TlsPhase::KernelOffload,
        }
    }

    pub(crate) fn close_socket(&mut self, io: Option<&AsyncIo>) {
        match self {
            Self::Plain(sock) => {
                if let Some(s) = sock.take() {
                    if let Some(io) = io {
                        io.forget_socket(raw_sock(&s));
                    }
                    drop(s);
                }
            }
            #[cfg(feature = "tls")]
            Self::Tls { sock, .. } => {
                if let Some(s) = sock.take() {
                    if let Some(io) = io {
                        io.forget_socket(raw_sock(&s));
                    }
                    drop(s);
                }
            }
        }
    }

    pub(crate) fn needs_close_flush(&self) -> bool {
        #[cfg(feature = "tls")]
        {
            match self {
                Self::Plain(_) => false,
                Self::Tls {
                    driver,
                    pending_control_alert,
                    close_notify_sent,
                    ..
                } => match driver.phase() {
                    TlsPhase::KernelOffload => {
                        pending_control_alert.is_some() || !*close_notify_sent
                    }
                    TlsPhase::Userspace | TlsPhase::DrainingForKtls | TlsPhase::Handshaking => {
                        driver.wants_write()
                    }
                    TlsPhase::CuttingOver => false,
                },
            }
        }
        #[cfg(not(feature = "tls"))]
        {
            let _ = self;
            false
        }
    }
}

#[cfg(feature = "tls")]
fn select_alpn_proto(
    config: &HttpServerConfig,
    alpn: Option<AlpnProtocol>,
) -> Result<ConnProto, ()> {
    match alpn {
        #[cfg(feature = "http2")]
        Some(AlpnProtocol::Http2) => Ok(ConnProto::Http2(Box::new(
            H2Conn::new(H2Role::Server, config.h2).expect("H2Config validated at startup"),
        ))),
        Some(AlpnProtocol::Http11) | None => Ok(ConnProto::Http1(Box::new(
            H1ServerConn::new(config.h1).expect("H1Limits validated at startup"),
        ))),
        _ => Err(()),
    }
}

#[cfg(feature = "tls")]
fn drain_tls_outbound(driver: &mut TlsDriver<KtlsSock>, tx_wire: &mut PieceChain) {
    if !driver.wants_write() {
        return;
    }
    let mut out = Vec::new();
    if driver.drain_outbound_ciphertext(&mut out).is_ok() && !out.is_empty() {
        tx_wire.push(Piece::from(out));
    }
}

#[cfg(feature = "tls")]
fn encrypt_plain_to_wire(
    driver: &mut TlsDriver<KtlsSock>,
    tx_plain: &mut PieceChain,
    tx_wire: &mut PieceChain,
) -> usize {
    let mut total_consumed = 0usize;
    while !tx_plain.is_empty() {
        let mut consumed = 0usize;
        for seg in tx_plain.iter() {
            match driver.write_plaintext(seg.as_slice()) {
                Ok(n) if n > 0 => {
                    consumed += n;
                    if n < seg.len() {
                        break;
                    }
                }
                _ => break,
            }
        }
        if consumed == 0 {
            break;
        }
        tx_plain.advance(consumed);
        total_consumed = total_consumed.saturating_add(consumed);
        drain_tls_outbound(driver, tx_wire);
    }
    drain_tls_outbound(driver, tx_wire);
    total_consumed
}

pub(crate) fn cancel_rx_op(conn: &mut TcpConn, io: Option<&AsyncIo>) {
    if let (Some(op_id), Some(io)) = (conn.in_flight_rx, io)
        && !conn.in_flight_rx_canceling
    {
        io.cancel(op_id);
        conn.in_flight_rx_canceling = true;
    }
}

pub(crate) fn cancel_all_ops(conn: &mut TcpConn, io: Option<&AsyncIo>) {
    if let Some(io) = io {
        if let Some(op_id) = conn.in_flight_rx
            && !conn.in_flight_rx_canceling
        {
            io.cancel(op_id);
            conn.in_flight_rx_canceling = true;
        }
        if let Some(op_id) = conn.in_flight_tx {
            io.cancel(op_id);
        }
    }
}

// ============================================================================
// TcpConnSource TLS / socket I/O methods
// ============================================================================

impl<H: HttpService> TcpConnSource<H> {
    #[inline]
    pub(crate) fn next_frame_seed(&self) -> u64 {
        self.frame_seed.fetch_add(1, Ordering::Relaxed)
    }

    #[cfg(feature = "tls")]
    pub(crate) fn on_tls_ciphertext(&self, state: &mut TcpConnState<H>, bytes: &[u8]) {
        if state
            .conn
            .as_ref()
            .is_none_or(|c| c.abort_now || c.closing_after_tx)
        {
            return;
        }
        let Some(io) = state.io.upgrade() else {
            return;
        };
        let probe = io.ktls_probe();

        let step_res = {
            let Some(conn) = state.conn.as_mut() else {
                return;
            };
            let TcpTransport::Tls { driver, .. } = &mut conn.transport else {
                return;
            };
            driver.feed_ciphertext(bytes, probe)
        };

        let step = match step_res {
            Ok(step) => step,
            Err(_) => {
                state.counters.inc_tls_errors();
                self.abort_conn(state, StreamAbortReason::PeerClosed);
                return;
            }
        };

        if step.phase != TlsPhase::Handshaking {
            let need_init = state
                .conn
                .as_ref()
                .is_some_and(|c| matches!(c.proto, ConnProto::AwaitingAlpn));
            if need_init {
                match select_alpn_proto(&state.config, step.negotiated_alpn) {
                    Ok(proto) => {
                        if let Some(conn) = state.conn.as_mut() {
                            conn.proto = proto;
                        }
                    }
                    Err(_) => {
                        state.counters.inc_tls_errors();
                        self.abort_conn(state, StreamAbortReason::PeerClosed);
                        return;
                    }
                }
            }
        }

        let plain = {
            let Some(conn) = state.conn.as_mut() else {
                return;
            };
            let TcpTransport::Tls { driver, .. } = &mut conn.transport else {
                return;
            };
            if driver.plaintext_available() > 0 {
                Some(driver.drain_plaintext())
            } else {
                None
            }
        };
        if let Some(piece) = plain
            && !piece.is_empty()
        {
            self.feed_plaintext(state, piece);
        }

        if step.received_close_notify {
            if let Some(conn) = state.conn.as_mut() {
                conn.peer_eof = true;
            }
            self.handle_peer_eof(state);
        }
    }

    #[cfg(feature = "tls")]
    pub(crate) fn on_recv_tls_done(&self, state: &mut TcpConnState<H>, done: TlsRecvDone) {
        let Some(conn) = state.conn.as_mut() else {
            return;
        };
        let was_canceling = conn.in_flight_rx_canceling;
        conn.clear_in_flight_rx();

        let (n, record_type) = match done.result {
            Ok((0, _)) => {
                conn.peer_eof = true;
                self.handle_peer_eof(state);
                return;
            }
            Ok((n, rt)) => (n.min(done.buf.bytes.len()), rt),
            Err(err) if Cancelled::is(&err) || (was_canceling && LimitPassed::is(&err)) => return,
            Err(err) if LimitPassed::is(&err) => {
                self.handle_read_timeout(state);
                return;
            }
            Err(_) => {
                self.abort_conn(state, StreamAbortReason::PeerClosed);
                return;
            }
        };

        let action = {
            let TcpTransport::Tls { driver, .. } = &mut conn.transport else {
                return;
            };
            driver.handle_ktls_record(record_type, &done.buf.bytes[..n])
        };

        match action {
            Ok(KtlsRecordAction::ApplicationData) => {
                let piece = Piece::from(done.buf.bytes[..n].to_vec());
                self.feed_plaintext(state, piece);
            }
            Ok(KtlsRecordAction::CloseNotify) => {
                if let Some(conn) = state.conn.as_mut() {
                    conn.peer_eof = true;
                }
                self.handle_peer_eof(state);
            }
            Ok(KtlsRecordAction::NewSessionTicket) => {}
            Ok(KtlsRecordAction::RetireOnKeyUpdate) => {
                if let Some(conn) = state.conn.as_mut() {
                    conn.h1_pipeline_stopped = true;
                    conn.h1_deferred_barrier = None;
                    match &mut conn.proto {
                        ConnProto::Http1(h1) => {
                            h1.mark_closing();
                            if conn.is_h1_idle() {
                                conn.closing_after_tx = true;
                            }
                        }
                        #[cfg(feature = "http2")]
                        ConnProto::Http2(h2) => {
                            h2.start_graceful_shutdown();
                            h2.finalize_graceful_shutdown();
                            if state.stop_policy.is_some() {
                                state.goaway_grace = None;
                                self.notify_intake_done();
                            }
                        }
                        _ => {
                            conn.closing_after_tx = true;
                        }
                    }
                }
            }
            Ok(KtlsRecordAction::SendUnexpectedMessageAndClose(_)) => {
                state.counters.inc_tls_errors();
                if let Some(conn) = state.conn.as_mut() {
                    if let TcpTransport::Tls {
                        pending_control_alert,
                        ..
                    } = &mut conn.transport
                    {
                        *pending_control_alert = Some(UNEXPECTED_MESSAGE_ALERT);
                    }
                    conn.closing_after_tx = true;
                }
            }
            Err(_) => {
                state.counters.inc_tls_errors();
                self.abort_conn(state, StreamAbortReason::PeerClosed);
            }
        }
    }

    #[cfg(feature = "tls")]
    pub(crate) fn on_send_control_done(&self, state: &mut TcpConnState<H>, _done: IoDone) {
        let Some(conn) = state.conn.as_mut() else {
            return;
        };
        conn.in_flight_tx = None;
        if let TcpTransport::Tls {
            close_notify_sent,
            pending_control_alert,
            ..
        } = &mut conn.transport
            && pending_control_alert.is_none()
        {
            *close_notify_sent = true;
        }
    }

    #[cfg(feature = "tls")]
    pub(crate) fn drive_tls_stage(&self, state: &mut TcpConnState<H>, io: &AsyncIo) {
        let Some(conn) = state.conn.as_mut() else {
            return;
        };
        let mut consumed_plain = 0usize;
        {
            let TcpTransport::Tls {
                sock,
                driver,
                pending_control_alert,
                close_notify_sent,
            } = &mut conn.transport
            else {
                return;
            };

            match driver.phase() {
                TlsPhase::Handshaking => {
                    drain_tls_outbound(driver, &mut conn.tx_wire);
                }
                TlsPhase::DrainingForKtls => {
                    drain_tls_outbound(driver, &mut conn.tx_wire);
                    let tx_busy = conn.in_flight_tx.is_some() || !conn.tx_wire.is_empty();
                    let rx_busy = conn.in_flight_rx.is_some();
                    if driver.can_cutover_to_ktls(tx_busy, rx_busy)
                        && let Some(owned_sock) = sock.take()
                    {
                        match driver.try_cutover_to_ktls(io, owned_sock, false, false) {
                            Ok(CutoverOutcome::KernelOffload) => {
                                state.counters.inc_ktls_active();
                            }
                            Ok(CutoverOutcome::FallbackUserspace(returned_sock)) => {
                                *sock = Some(returned_sock);
                                state.counters.inc_ktls_fallbacks();
                                consumed_plain = encrypt_plain_to_wire(
                                    driver,
                                    &mut conn.tx_plain,
                                    &mut conn.tx_wire,
                                );
                            }
                            Ok(CutoverOutcome::NotReady(returned_sock)) => {
                                *sock = Some(returned_sock);
                            }
                            Err((_, returned_sock)) => {
                                *sock = Some(returned_sock);
                                state.counters.inc_tls_errors();
                                conn.abort_now = true;
                                conn.closing_after_tx = true;
                            }
                        }
                    }
                }
                TlsPhase::Userspace => {
                    consumed_plain =
                        encrypt_plain_to_wire(driver, &mut conn.tx_plain, &mut conn.tx_wire);
                    if conn.closing_after_tx && conn.tx_plain.is_empty() && !*close_notify_sent {
                        *close_notify_sent = true;
                        driver.queue_close_notify();
                        drain_tls_outbound(driver, &mut conn.tx_wire);
                    }
                }
                TlsPhase::KernelOffload => {
                    if conn.closing_after_tx
                        && conn.tx_plain.is_empty()
                        && conn.tx_wire.is_empty()
                        && conn.in_flight_tx.is_none()
                        && !*close_notify_sent
                        && pending_control_alert.is_none()
                    {
                        *pending_control_alert = Some(CLOSE_NOTIFY_ALERT);
                    }
                }
                TlsPhase::CuttingOver => {}
            }
        }
        if consumed_plain > 0 {
            conn.tx_plain_consumed = conn.tx_plain_consumed.saturating_add(consumed_plain as u64);
            conn.promote_plain_credits_to_wire();
        }
    }

    pub(crate) fn try_submit_tx(self: &Arc<Self>, state: &mut TcpConnState<H>, io: &AsyncIo) {
        let write_limit = state.config.write_limit;
        let Some(conn) = state.conn.as_mut() else {
            return;
        };
        if conn.in_flight_tx.is_some() || conn.abort_now {
            return;
        }

        // Priority 1: Vectored data write (`tx_wire`).
        if !conn.tx_wire.is_empty() {
            let mut vbuf = VectoredBuf::new();
            let drained = conn.tx_wire.drain_into_vectored(&mut vbuf, usize::MAX);
            if drained == 0 {
                return;
            }
            let frame = ConnSendVecIoFrame::new(self);
            let res = match &conn.transport {
                TcpTransport::Plain(Some(sock)) => io.send_vectored_frame_with(
                    raw_sock(sock),
                    vbuf,
                    OpOptions { limit: write_limit },
                    frame,
                ),
                #[cfg(feature = "tls")]
                TcpTransport::Tls {
                    sock: Some(sock), ..
                } => io.send_vectored_frame_with(
                    raw_sock(sock),
                    vbuf,
                    OpOptions { limit: write_limit },
                    frame,
                ),
                #[cfg(feature = "tls")]
                TcpTransport::Tls { driver, .. } if driver.ktls_sock().is_some() => io
                    .send_vectored_frame_with(
                        driver.ktls_sock().expect("checked"),
                        vbuf,
                        OpOptions { limit: write_limit },
                        frame,
                    ),
                _ => {
                    let mut frame = frame;
                    frame.disarm();
                    conn.abort_now = true;
                    return;
                }
            };
            match res {
                Ok(op_id) => {
                    conn.tx_wire_submitted = conn.tx_wire_submitted.saturating_add(drained as u64);
                    conn.in_flight_tx = Some(op_id);
                    state.in_flight_ops += 1;
                }
                Err(mut refused) => {
                    refused.then.disarm();
                    conn.abort_now = true;
                }
            }
        } else {
            // Priority 2: kTLS outbound control alert (`close_notify` or `unexpected_message`).
            #[cfg(feature = "tls")]
            if let TcpTransport::Tls {
                driver,
                pending_control_alert,
                close_notify_sent,
                ..
            } = &mut conn.transport
                && let Some(alert) = pending_control_alert.take()
                && let Some(ktls) = driver.ktls_sock()
            {
                let frame = ConnSendControlIoFrame::new(self);
                let buf = IoBuf {
                    bytes: alert.to_vec(),
                    filled: alert.len(),
                };
                match io.send_tls_control_frame_with(
                    ktls,
                    TlsRecordType::ALERT,
                    buf,
                    OpOptions { limit: write_limit },
                    frame,
                ) {
                    Ok(op_id) => {
                        if alert == CLOSE_NOTIFY_ALERT {
                            *close_notify_sent = true;
                        }
                        conn.in_flight_tx = Some(op_id);
                        state.in_flight_ops += 1;
                    }
                    Err(mut refused) => {
                        refused.then.disarm();
                        conn.abort_now = true;
                    }
                }
            }
        }
    }

    pub(crate) fn try_submit_rx(self: &Arc<Self>, state: &mut TcpConnState<H>, io: &AsyncIo) {
        let read_chunk = state.config.read_chunk;
        let idle_limit = state.config.idle_limit;
        let header_limit = state.config.header_read_limit;
        let body_limit = state.config.body_read_limit;
        #[cfg(feature = "tls")]
        let tls_handshake_limit = state.current_tls.as_ref().and_then(|t| t.handshake_limit());

        let Some(conn) = state.conn.as_mut() else {
            return;
        };
        if conn.abort_now || conn.peer_eof || conn.closing_after_tx {
            return;
        }
        let limit = conn.rx_read_limit(
            idle_limit,
            header_limit,
            body_limit,
            #[cfg(feature = "tls")]
            tls_handshake_limit,
        );
        if let Some(op_id) = conn.in_flight_rx {
            if limit != conn.in_flight_rx_limit && !conn.in_flight_rx_canceling {
                io.cancel(op_id);
                conn.in_flight_rx_canceling = true;
            }
            return;
        }

        match &conn.transport {
            TcpTransport::Plain(Some(sock)) => {
                let raw = raw_sock(sock);
                let buf = IoBuf {
                    bytes: vec![0u8; read_chunk],
                    filled: 0,
                };
                let frame = ConnRecvIoFrame::new(self);
                match io.recv_frame_with(raw, buf, OpOptions { limit }, frame) {
                    Ok(op_id) => {
                        conn.in_flight_rx = Some(op_id);
                        conn.in_flight_rx_limit = limit;
                        conn.in_flight_rx_canceling = false;
                        state.in_flight_ops += 1;
                    }
                    Err(mut refused) => {
                        refused.then.disarm();
                        conn.abort_now = true;
                    }
                }
            }
            #[cfg(feature = "tls")]
            TcpTransport::Tls { sock, driver, .. } => match driver.phase() {
                TlsPhase::Handshaking | TlsPhase::Userspace => {
                    let Some(sock) = sock.as_ref() else {
                        return;
                    };
                    let buf = IoBuf {
                        bytes: vec![0u8; read_chunk],
                        filled: 0,
                    };
                    let frame = ConnRecvIoFrame::new(self);
                    match io.recv_frame_with(raw_sock(sock), buf, OpOptions { limit }, frame) {
                        Ok(op_id) => {
                            conn.in_flight_rx = Some(op_id);
                            conn.in_flight_rx_limit = limit;
                            conn.in_flight_rx_canceling = false;
                            state.in_flight_ops += 1;
                        }
                        Err(mut refused) => {
                            refused.then.disarm();
                            conn.abort_now = true;
                        }
                    }
                }
                TlsPhase::DrainingForKtls => {
                    let missing = match driver.missing_record_bytes() {
                        Ok(Some(n)) => n,
                        Ok(None) => return,
                        Err(_) => {
                            state.counters.inc_tls_errors();
                            conn.abort_now = true;
                            return;
                        }
                    };
                    let Some(sock) = sock.as_ref() else {
                        return;
                    };
                    let buf = IoBuf {
                        bytes: vec![0u8; missing],
                        filled: 0,
                    };
                    let frame = ConnRecvIoFrame::new(self);
                    match io.recv_frame_with(raw_sock(sock), buf, OpOptions { limit }, frame) {
                        Ok(op_id) => {
                            conn.in_flight_rx = Some(op_id);
                            conn.in_flight_rx_limit = limit;
                            conn.in_flight_rx_canceling = false;
                            state.in_flight_ops += 1;
                        }
                        Err(mut refused) => {
                            refused.then.disarm();
                            conn.abort_now = true;
                        }
                    }
                }
                TlsPhase::KernelOffload => {
                    if driver.is_rx_stopped_on_key_update() {
                        return;
                    }
                    let Some(ktls) = driver.ktls_sock() else {
                        return;
                    };
                    let buf = IoBuf {
                        bytes: vec![0u8; read_chunk],
                        filled: 0,
                    };
                    let frame = ConnRecvTlsIoFrame::new(self);
                    match io.recv_tls_frame_with(ktls, buf, OpOptions { limit }, frame) {
                        Ok(op_id) => {
                            conn.in_flight_rx = Some(op_id);
                            conn.in_flight_rx_limit = limit;
                            conn.in_flight_rx_canceling = false;
                            state.in_flight_ops += 1;
                        }
                        Err(mut refused) => {
                            refused.then.disarm();
                            conn.abort_now = true;
                        }
                    }
                }
                TlsPhase::CuttingOver => {}
            },
            _ => {}
        }
    }
}
