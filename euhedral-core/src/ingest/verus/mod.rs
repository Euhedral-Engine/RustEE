// verus: trusted
//! Types owned outside ingest. The frame is opaque and passed by value.

use crate::frames::FrameBox;
use crate::generics::DownstreamSlot;
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExFrameBox(FrameBox);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDownstreamSlot(DownstreamSlot);

}
