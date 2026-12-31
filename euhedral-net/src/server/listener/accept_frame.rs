//! Returns each accepted socket or submission failure to its listener.

use super::{ListenerEvent, TcpListenerSource};
use crate::frame::HttpService;
use euhedral_core::frames::{Frame, FrameError, FrameHeader, TypedFrame};
use euhedral_io::{IoFrame, OwnedSock};
use std::{
    io,
    sync::{Arc, atomic::Ordering},
};

pub(super) struct AcceptIoFrame<H: HttpService> {
    owner: Arc<TcpListenerSource<H>>,
    outcome: Option<io::Result<OwnedSock>>,
    delivered: bool,
}

impl<H: HttpService> AcceptIoFrame<H> {
    pub(super) fn new(owner: &Arc<TcpListenerSource<H>>) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x4854_5450_4143_4350);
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
        let result = self.outcome.take().unwrap_or_else(|| {
            Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "accept abandoned",
            ))
        });
        self.owner.station.post(ListenerEvent::Accepted(result));
    }
}

impl<H: HttpService> IoFrame<io::Result<OwnedSock>> for AcceptIoFrame<H> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: io::Result<OwnedSock>) {
        self.outcome = Some(outcome);
    }
}

impl<H: HttpService> Frame for AcceptIoFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<H: HttpService> Drop for AcceptIoFrame<H> {
    fn drop(&mut self) {
        self.deliver();
    }
}
