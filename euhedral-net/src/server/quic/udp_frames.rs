//! Moves UDP I/O outcomes into the endpoint control inbox.

use super::{QuicControl, QuicEndpointSource};
use crate::frame::HttpService;
use euhedral_core::frames::{Frame, FrameError, FrameHeader, TypedFrame};
use euhedral_io::{IoBuf, IoFrame, UdpRecvDone, UdpSendDone};
use std::io;
use std::sync::Arc;
use std::sync::atomic::Ordering;

pub(super) struct QuicUdpRecvFrame<H: HttpService> {
    owner: Arc<QuicEndpointSource<H>>,
    outcome: Option<UdpRecvDone>,
    delivered: bool,
}

impl<H: HttpService> QuicUdpRecvFrame<H> {
    pub(super) fn new(owner: &Arc<QuicEndpointSource<H>>) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x4833_5544_5052_5801);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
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

    pub(super) fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| UdpRecvDone {
            buf: IoBuf::default(),
            result: Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "UDP recv abandoned",
            )),
        });
        self.owner.post_control(QuicControl::UdpRecvDone(done));
    }
}

impl<H: HttpService> IoFrame<UdpRecvDone> for QuicUdpRecvFrame<H> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: UdpRecvDone) {
        self.outcome = Some(outcome);
    }
}

impl<H: HttpService> Frame for QuicUdpRecvFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<H: HttpService> Drop for QuicUdpRecvFrame<H> {
    fn drop(&mut self) {
        self.deliver();
    }
}

pub(super) struct QuicUdpSendFrame<H: HttpService> {
    owner: Arc<QuicEndpointSource<H>>,
    send_id: u64,
    outcome: Option<UdpSendDone>,
    delivered: bool,
}

impl<H: HttpService> QuicUdpSendFrame<H> {
    pub(super) fn new(owner: &Arc<QuicEndpointSource<H>>, send_id: u64) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x4833_5544_5054_5802);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                send_id,
                outcome: None,
                delivered: false,
            },
        )
    }

    pub(super) fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| UdpSendDone {
            buf: IoBuf::default(),
            result: Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "UDP send abandoned",
            )),
        });
        self.owner.post_control(QuicControl::UdpSendDone {
            send_id: self.send_id,
            done,
        });
    }
}

impl<H: HttpService> IoFrame<UdpSendDone> for QuicUdpSendFrame<H> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: UdpSendDone) {
        self.outcome = Some(outcome);
    }
}

impl<H: HttpService> Frame for QuicUdpSendFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<H: HttpService> Drop for QuicUdpSendFrame<H> {
    fn drop(&mut self) {
        self.deliver();
    }
}
