use super::{ListHead, ListIdentity, ListLink};
use std::fmt;

impl fmt::Debug for ListIdentity {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_tuple("ListIdentity").field(&()).finish()
    }
}

impl fmt::Debug for ListLink {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("ListLink")
            .field("prev", &self.prev)
            .field("next", &self.next)
            .field("owner", &self.owner)
            .finish()
    }
}

impl fmt::Debug for ListHead {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("ListHead")
            .field("head", &self.head)
            .field("tail", &self.tail)
            .field("len", &self.len)
            .field("id", &self.id)
            .finish()
    }
}
