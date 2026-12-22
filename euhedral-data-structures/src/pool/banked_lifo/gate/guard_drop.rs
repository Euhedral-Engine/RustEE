// verus: trusted
//! Releases a bank reader during native Rust drop.

use super::BankReader;

impl Drop for BankReader<'_> {
    fn drop(&mut self) {
        self.leave_now();
    }
}
