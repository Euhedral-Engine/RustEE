use super::{Core, Multi, Producer, SlotStorage};

impl<T, S: SlotStorage<T>> Producer<T, Multi, S> {
    pub(in crate::queues) fn reservation_core(&self) -> &Core<T, S> {
        &self.core
    }
}
