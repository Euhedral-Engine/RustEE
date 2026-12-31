use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, OnceLock};

use euhedral_core::frames::{FrameError, FrameHeader};
use euhedral_data_structures::queues::{Multi, Producer};

use crate::error::{ErrorReply, ErrorReplyContext, ErrorReplyFormatter, ServerErrorOrigin};
use crate::frame::{
    CommunicationMethod, ControlEvent, HttpService, RouteDecision, ServerInbound, ServerResponder,
    StreamToken,
};
use crate::message::RequestHead;

#[derive(Clone)]
pub(super) struct NoService;

impl HttpService for NoService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::SingleResponse,
            ordered: true,
            max_body_bytes: None,
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        _inbound: &mut ServerInbound,
        _responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        Ok(())
    }
}

/// An error formatter that offers a failure for the next stream every time it runs, as a stream of failing
/// handlers would.
pub(crate) struct FailReposter {
    pub(crate) frame_control: OnceLock<Producer<ControlEvent, Multi>>,
    pub(crate) tokens: OnceLock<Vec<StreamToken>>,
    pub(crate) formatted: AtomicU32,
}

impl FailReposter {
    pub(crate) fn new() -> Arc<Self> {
        Arc::new(Self {
            frame_control: OnceLock::new(),
            tokens: OnceLock::new(),
            formatted: AtomicU32::new(0),
        })
    }
}

impl ErrorReplyFormatter for Arc<FailReposter> {
    fn format_error(&self, _ctx: &ErrorReplyContext<'_>) -> ErrorReply {
        let seen = self.formatted.fetch_add(1, Ordering::Relaxed) as usize;
        let tokens = self.tokens.get().expect("tokens");
        if let Some(&token) = tokens.get(seen + 1) {
            let _ = self.frame_control.get().expect("frame control").offer(
                ControlEvent::FailFromFrame {
                    token,
                    origin: ServerErrorOrigin::HandlerFailed,
                },
            );
        }
        ErrorReply::status_only(500)
    }
}
