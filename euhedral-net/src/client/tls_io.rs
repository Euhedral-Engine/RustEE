//! TCP/TLS transport state and zero-closure `IoFrame` adapters for [`ClientConnSource`].

use std::io;
#[cfg(feature = "tls")]
use std::mem::take;
use std::sync::Arc;

use euhedral_core::frames::{Frame, FrameError, FrameHeader, TypedFrame};
use euhedral_io::{AsyncIo, IoBuf, IoDone, IoDoneVectored, IoFrame, OwnedSock, VectoredBuf};
#[cfg(feature = "tls")]
use euhedral_io::{KtlsSock, TlsRecvDone};

#[cfg(feature = "tls")]
use crate::conn_info::ConnInfoCell;
use crate::piece::{Piece, PieceChain};
use crate::proto::TlsCloseKind;
#[cfg(feature = "tls")]
use crate::tls::TlsDriver;

use super::conn::{ClientConnSource, ConnEvent};
use super::delivery::raw_sock;
use super::retry::RetryPolicy;

// ============================================================================
// Transport State & TLS Helpers
// ============================================================================

pub(crate) enum TcpTransport {
    Plain(Option<OwnedSock>),
    #[cfg(feature = "tls")]
    Tls {
        sock: Option<OwnedSock>,
        driver: TlsDriver<KtlsSock>,
        pending_control_alert: Option<[u8; 2]>,
        close_notify_sent: bool,
        peer_close_notify: bool,
        rx_stopped_on_key_update: bool,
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

    #[inline]
    pub(crate) fn close_kind(&self) -> TlsCloseKind {
        match self {
            Self::Plain(_) => TlsCloseKind::Plain,
            #[cfg(feature = "tls")]
            Self::Tls {
                peer_close_notify, ..
            } => {
                if *peer_close_notify {
                    TlsCloseKind::CloseNotify
                } else {
                    TlsCloseKind::RawEof
                }
            }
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
}

#[cfg(feature = "tls")]
pub(crate) fn drain_tls_outbound(driver: &mut TlsDriver<KtlsSock>, tx_wire: &mut PieceChain) {
    let mut out = Vec::new();
    if let Ok(n) = driver.drain_outbound_ciphertext(&mut out)
        && n > 0
    {
        tx_wire.push(Piece::from(out));
    }
}

#[cfg(feature = "tls")]
pub(crate) fn encrypt_plain_to_wire(
    driver: &mut TlsDriver<KtlsSock>,
    tx_plain: &mut PieceChain,
    tx_wire: &mut PieceChain,
) {
    if tx_plain.is_empty() {
        return;
    }
    let plain = take(tx_plain);
    for piece in plain.iter() {
        let mut rest = piece.as_slice();
        while !rest.is_empty() {
            match driver.write_plaintext(rest) {
                Ok(0) | Err(_) => break,
                Ok(n) => rest = &rest[n..],
            }
        }
    }
    drain_tls_outbound(driver, tx_wire);
}

// ============================================================================
// Zero-Closure TCP/TLS IoFrames
// ============================================================================

pub(crate) struct ConnConnectIoFrame<P: RetryPolicy> {
    owner: Arc<ClientConnSource<P>>,
    outcome: Option<io::Result<()>>,
    delivered: bool,
}

impl<P: RetryPolicy> ConnConnectIoFrame<P> {
    pub(crate) fn new(owner: &Arc<ClientConnSource<P>>) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x434C_4943_4F4E_4E01);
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
        let result = self.outcome.take().unwrap_or_else(|| {
            Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "connect abandoned",
            ))
        });
        self.owner.post(ConnEvent::TcpConnected(result));
    }
}

impl<P: RetryPolicy> IoFrame<io::Result<()>> for ConnConnectIoFrame<P> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: io::Result<()>) {
        self.outcome = Some(outcome);
    }
}

impl<P: RetryPolicy> Frame for ConnConnectIoFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<P: RetryPolicy> Drop for ConnConnectIoFrame<P> {
    fn drop(&mut self) {
        self.deliver();
    }
}

pub(crate) struct ConnRecvIoFrame<P: RetryPolicy> {
    owner: Arc<ClientConnSource<P>>,
    outcome: Option<IoDone>,
    delivered: bool,
}

impl<P: RetryPolicy> ConnRecvIoFrame<P> {
    pub(crate) fn new(owner: &Arc<ClientConnSource<P>>) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x434C_4952_4543_5602);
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
        self.owner.post(ConnEvent::TcpRecvDone(done));
    }
}

impl<P: RetryPolicy> IoFrame<IoDone> for ConnRecvIoFrame<P> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: IoDone) {
        if matches!(&outcome.result, Ok(0) | Err(_)) {
            self.owner.mark_socket_eof();
        }
        self.outcome = Some(outcome);
    }
}

impl<P: RetryPolicy> Frame for ConnRecvIoFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<P: RetryPolicy> Drop for ConnRecvIoFrame<P> {
    fn drop(&mut self) {
        self.deliver();
    }
}

pub(crate) struct ConnSendVecIoFrame<P: RetryPolicy> {
    owner: Arc<ClientConnSource<P>>,
    outcome: Option<IoDoneVectored>,
    delivered: bool,
}

impl<P: RetryPolicy> ConnSendVecIoFrame<P> {
    pub(crate) fn new(owner: &Arc<ClientConnSource<P>>) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x434C_4953_454E_4403);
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
        self.owner.post(ConnEvent::TcpSendDone(Box::new(done)));
    }
}

impl<P: RetryPolicy> IoFrame<IoDoneVectored> for ConnSendVecIoFrame<P> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: IoDoneVectored) {
        self.outcome = Some(outcome);
    }
}

impl<P: RetryPolicy> Frame for ConnSendVecIoFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<P: RetryPolicy> Drop for ConnSendVecIoFrame<P> {
    fn drop(&mut self) {
        self.deliver();
    }
}

#[cfg(feature = "tls")]
pub(crate) struct ConnRecvTlsIoFrame<P: RetryPolicy> {
    owner: Arc<ClientConnSource<P>>,
    outcome: Option<TlsRecvDone>,
    delivered: bool,
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> ConnRecvTlsIoFrame<P> {
    pub(crate) fn new(owner: &Arc<ClientConnSource<P>>) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x434C_494B_5258_0404);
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
        self.owner.post(ConnEvent::TcpRecvTlsDone(done));
    }
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> IoFrame<TlsRecvDone> for ConnRecvTlsIoFrame<P> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: TlsRecvDone) {
        if matches!(&outcome.result, Ok((0, _)) | Err(_)) {
            self.owner.mark_socket_eof();
        }
        self.outcome = Some(outcome);
    }
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> Frame for ConnRecvTlsIoFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> Drop for ConnRecvTlsIoFrame<P> {
    fn drop(&mut self) {
        self.deliver();
    }
}

#[cfg(feature = "tls")]
pub(crate) struct ConnSendControlIoFrame<P: RetryPolicy> {
    owner: Arc<ClientConnSource<P>>,
    outcome: Option<IoDone>,
    delivered: bool,
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> ConnSendControlIoFrame<P> {
    pub(crate) fn new(owner: &Arc<ClientConnSource<P>>) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x434C_494B_5458_0505);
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
        self.owner.post(ConnEvent::TcpSendControlDone(done));
    }
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> IoFrame<IoDone> for ConnSendControlIoFrame<P> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: IoDone) {
        self.outcome = Some(outcome);
    }
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> Frame for ConnSendControlIoFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> Drop for ConnSendControlIoFrame<P> {
    fn drop(&mut self) {
        self.deliver();
    }
}
