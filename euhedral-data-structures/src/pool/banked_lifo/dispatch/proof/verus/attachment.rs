// verus: proven
//! Opaque per-slot attachment token carried alongside a link owner while inside a stack.

use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

euhedral_weak_memory::objective_tokens!(slot_attachment {
    Instance,
    attached,
    tickets
});

tokenized_state_machine! {
    slot_attachment {
        fields {
            #[sharding(variable)]
            pub attached: Map<nat, (nat, nat, ThreadView)>,
            #[sharding(map)]
            pub tickets: Map<nat, (nat, nat, ThreadView)>,
        }

        #[invariant]
        pub fn matches(&self) -> bool {
            self.tickets == self.attached
        }

        init! {
            initialize() {
                init attached = Map::empty();
                init tickets = Map::empty();
            }
        }

        transition! {
            attach(slot: nat, stamp: nat, ordinal: nat, view: ThreadView) {
                require(!pre.attached.dom().contains(slot));
                update attached = pre.attached.insert(slot, (stamp, ordinal, view));
                add tickets += [slot => (stamp, ordinal, view)];
            }
        }

        transition! {
            detach(slot: nat, stamp: nat, ordinal: nat, view: ThreadView) {
                remove tickets -= [slot => (stamp, ordinal, view)];
                assert(pre.attached.dom().contains(slot) && pre.attached[slot] == (stamp, ordinal, view));
                update attached = pre.attached.remove(slot);
            }
        }

        property! {
            identify(slot: nat, value: (nat, nat, ThreadView)) {
                have tickets >= [slot => value];
                assert(pre.attached.dom().contains(slot) && pre.attached[slot] == value);
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self) {}

        #[inductive(attach)]
        fn attach_inductive(
            pre: Self, post: Self, slot: nat, stamp: nat, ordinal: nat, view: ThreadView,
        ) {}

        #[inductive(detach)]
        fn detach_inductive(
            pre: Self, post: Self, slot: nat, stamp: nat, ordinal: nat, view: ThreadView,
        ) {}
    }
}

verus! {

pub(in crate::pool) type SlotAttachment = slot_attachment::tickets;

} // verus!
