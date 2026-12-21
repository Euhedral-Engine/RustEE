//! Raw record count acquisition before head revalidation.

use core::sync::atomic::Ordering::Relaxed;

use super::BankedLifo;

impl BankedLifo {
    #[inline]
    pub(super) fn try_pin_record(&self, id: usize) -> bool {
        let refs = self.records[id].count();
        let mut count = refs.load(Relaxed);
        loop {
            // A read-only zero can be stale. Confirm zero in modification order.
            if count == 0 {
                count = refs.sample();
                if count == 0 {
                    return false;
                }
            }
            match refs.try_pin(count) {
                Ok(_) => return true,
                Err(actual) => count = actual,
            }
        }
    }
}
