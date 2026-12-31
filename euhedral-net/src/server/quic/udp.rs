//! Submits datagrams and applies receive and send completions.

use super::udp_frames::{QuicUdpRecvFrame, QuicUdpSendFrame};
use super::{PendingUdpSend, QuicEndpointSource, QuicState, UDP_RECV_BUF_BYTES};
use crate::frame::HttpService;
use crate::proto::h3::H3Transmit;
use bytes::BytesMut;
use euhedral_io::{
    Cancelled, EcnCodepoint as IoEcn, IoBuf, OpOptions, OwnedSock, RawSock, UdpGsoRejected,
    UdpRecvDone, UdpSendDone, UdpSendMeta,
};
use quinn_proto::EcnCodepoint as QuicEcn;
use std::mem::take;
use std::num::NonZeroU16;
#[cfg(unix)]
use std::os::fd::AsRawFd;
#[cfg(windows)]
use std::os::windows::io::AsRawSocket;
use std::sync::Arc;

#[cfg(unix)]
#[inline]
pub(super) fn raw_sock(sock: &OwnedSock) -> RawSock {
    sock.as_raw_fd()
}

#[cfg(windows)]
#[inline]
pub(super) fn raw_sock(sock: &OwnedSock) -> RawSock {
    sock.as_raw_socket()
}

#[inline]
fn io_to_quic_ecn(ecn: IoEcn) -> QuicEcn {
    match ecn {
        IoEcn::Ect0 => QuicEcn::Ect0,
        IoEcn::Ect1 => QuicEcn::Ect1,
        IoEcn::Ce => QuicEcn::Ce,
    }
}

#[inline]
fn quic_to_io_ecn(ecn: QuicEcn) -> IoEcn {
    match ecn {
        QuicEcn::Ect0 => IoEcn::Ect0,
        QuicEcn::Ect1 => IoEcn::Ect1,
        QuicEcn::Ce => IoEcn::Ce,
    }
}

impl<H: HttpService> QuicEndpointSource<H> {
    pub(super) fn arm_udp_recv(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        reuse_buf: Option<Vec<u8>>,
    ) {
        if state.closing_udp || state.recv_op.is_some() {
            return;
        }
        let Some(sock) = state.udp_sock.as_ref() else {
            return;
        };
        let Some(io) = state.io.upgrade() else {
            state.closing_udp = true;
            return;
        };
        let mut bytes = reuse_buf.unwrap_or_else(|| vec![0u8; UDP_RECV_BUF_BYTES]);
        if bytes.len() < UDP_RECV_BUF_BYTES {
            bytes.resize(UDP_RECV_BUF_BYTES, 0);
        }
        let frame = QuicUdpRecvFrame::new(self);
        match io.recv_udp_frame_with(
            raw_sock(sock),
            IoBuf { bytes, filled: 0 },
            OpOptions { limit: None },
            frame,
        ) {
            Ok(op_id) => {
                state.recv_op = Some(op_id);
            }
            Err(mut refused) => {
                refused.then.disarm();
                state.closing_udp = true;
            }
        }
    }

    pub(super) fn on_udp_recv_done(self: &Arc<Self>, state: &mut QuicState<H>, done: UdpRecvDone) {
        if state.closing_udp || state.escalated {
            return;
        }
        match done.result {
            Ok(meta) => {
                let total = meta.bytes_received.min(done.buf.bytes.len());
                let stride = usize::from(meta.gro_stride).max(1);
                let now = state.now();
                let mut events = take(&mut state.events_scratch);
                let mut transmits = take(&mut state.transmits_scratch);
                events.clear();
                transmits.clear();

                let mut offset = 0usize;
                while offset < total {
                    let end = (offset + stride).min(total);
                    let seg = BytesMut::from(&done.buf.bytes[offset..end]);
                    state.core.handle_datagram(
                        now,
                        meta.peer,
                        meta.local_ip,
                        meta.ecn.map(io_to_quic_ecn),
                        seg,
                        &mut events,
                        &mut transmits,
                    );
                    offset = end;
                }

                self.flush_transmits(state, &mut transmits);
                self.process_endpoint_events(state, &mut events);
                state.events_scratch = events;
                state.transmits_scratch = transmits;

                if !state.closing_udp {
                    self.arm_udp_recv(state, Some(done.buf.bytes));
                }
            }
            Err(err) if Cancelled::is(&err) => {}
            Err(_) => {
                if !state.closing_udp {
                    self.arm_udp_recv(state, Some(done.buf.bytes));
                }
            }
        }
    }

    pub(super) fn on_udp_send_done(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        send_id: u64,
        done: UdpSendDone,
    ) {
        let Some(pending) = state.pending_sends.remove(&send_id) else {
            return;
        };
        if let Err(err) = done.result
            && UdpGsoRejected::is(&err)
        {
            // Latch GSO off permanently on this socket and retransmit as single datagrams.
            state.gso_disabled = true;
            let stride = pending
                .transmit
                .segment_size
                .unwrap_or(pending.transmit.payload.len())
                .max(1);
            let mut offset = 0usize;
            let payload = &pending.transmit.payload;
            while offset < payload.len() {
                let end = (offset + stride).min(payload.len());
                let single = H3Transmit {
                    destination: pending.transmit.destination,
                    ecn: pending.transmit.ecn,
                    src_ip: pending.transmit.src_ip,
                    segment_size: None,
                    payload: payload.slice(offset..end),
                };
                self.submit_single_transmit(state, single);
                offset = end;
            }
        }
    }

    pub(super) fn flush_transmits(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        transmits: &mut Vec<H3Transmit>,
    ) {
        for tx in transmits.drain(..) {
            if tx.payload.is_empty() {
                continue;
            }
            if state.gso_disabled
                && let Some(seg) = tx.segment_size
                && seg > 0
                && tx.payload.len() > seg
            {
                let mut offset = 0usize;
                while offset < tx.payload.len() {
                    let end = (offset + seg).min(tx.payload.len());
                    let single = H3Transmit {
                        destination: tx.destination,
                        ecn: tx.ecn,
                        src_ip: tx.src_ip,
                        segment_size: None,
                        payload: tx.payload.slice(offset..end),
                    };
                    self.submit_single_transmit(state, single);
                    offset = end;
                }
            } else {
                self.submit_single_transmit(state, tx);
            }
        }
    }

    fn submit_single_transmit(self: &Arc<Self>, state: &mut QuicState<H>, tx: H3Transmit) {
        let Some(sock) = state.udp_sock.as_ref() else {
            return;
        };
        let Some(io) = state.io.upgrade() else {
            return;
        };
        let gso_stride = if !state.gso_disabled && state.udp_caps.max_gso_segments > 1 {
            tx.segment_size
                .filter(|&s| s > 0 && tx.payload.len() > s)
                .and_then(|s| u16::try_from(s).ok())
                .and_then(NonZeroU16::new)
        } else {
            None
        };
        let send_id = state.next_send_id;
        state.next_send_id = state.next_send_id.wrapping_add(1);
        let bytes = tx.payload.to_vec();
        let filled = bytes.len();
        let meta = UdpSendMeta {
            peer: tx.destination,
            local_ip: tx.src_ip,
            ecn: tx.ecn.map(quic_to_io_ecn),
            gso_stride,
        };
        let frame = QuicUdpSendFrame::new(self, send_id);
        match io.send_udp_frame_with(
            raw_sock(sock),
            IoBuf { bytes, filled },
            meta,
            OpOptions { limit: None },
            frame,
        ) {
            Ok(op_id) => {
                state.pending_sends.insert(
                    send_id,
                    PendingUdpSend {
                        op_id,
                        transmit: tx,
                    },
                );
            }
            Err(mut refused) => {
                refused.then.disarm();
            }
        }
    }
}
