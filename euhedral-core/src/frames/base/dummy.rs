use super::{Frame, FrameBox, FrameHeader, TypedFrame};

/// A frame that does nothing, for priming sequences such as filling queues.
#[derive(Debug, Default)]
pub struct DummyFrame;

impl DummyFrame {
    /// Allocates a dummy frame with an ordered zero-id header.
    pub fn new() -> TypedFrame<Self> {
        TypedFrame::new(FrameHeader::new(0), Self)
    }

    /// Allocates a type-erased dummy frame with an ordered zero-id header.
    pub fn boxed() -> FrameBox {
        FrameBox::new(FrameHeader::new(0), Self)
    }
}

impl Frame for DummyFrame {}
