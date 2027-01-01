use super::Claim;

impl Claim {
    pub(crate) fn new(owner: u64) -> Self {
        Self { owner }
    }
}
