use super::*;

impl<T> UpstreamHandoff<T> {
    pub(in crate::flow_control) fn from_handles(
        consumer: Consumer<QueueEntry<T>, Single>,
        producer: Producer<QueueEntry<T>, Multi>,
    ) -> Self {
        Self { consumer, producer }
    }
}
