// verus: proven
//! A claimant lends the consumer its allocation share without ending its own borrow
//! until the tag store. Only the withdrawal right needs sealing before that store.

use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::ValueToken;

verus! {

type Entry<A> = (Option<A>, Option<GhostVar<bool>>);

// Slot 0 holds the borrowed value. Slot 1 supplies the false half to the writer.
// A premature reader must exchange its true half at slot 2 for that false half.
// Either participant would then have two disagreeing halves of the same variable.
tokenized_state_machine! { loan<A> {
    fields {
        #[sharding(constant)]
        pub value: A,
        #[sharding(constant)]
        pub id_of_flag: Loc,
        #[sharding(variable)]
        pub writer: bool,
        #[sharding(variable)]
        pub reader: bool,
        #[sharding(storage_map)]
        pub held: Map<int, Entry<A>>,
    }

    init! {
        start(value: A, flag: GhostVar<bool>) {
            require !flag@;
            init value = value;
            init id_of_flag = flag.id();
            init writer = true;
            init reader = true;
            init held = Map::empty().insert(0, (Some(value), None)).insert(1, (None, Some(flag)));
        }
    }

    property! {
        borrow() {
            require pre.writer;
            guard held >= [0 => (Some(pre.value), None)];
        }
    }

    transition! {
        finish() {
            require pre.writer;
            update writer = false;
            birds_eye let waiting = pre.reader;
            withdraw held -= [(if waiting { 1 } else { 2 }) => let entry];
            assert entry.1.is_some() && entry.1.unwrap().id() == pre.id_of_flag;
        }
    }

    transition! {
        receive(flag: GhostVar<bool>) {
            require pre.reader && flag.id() == pre.id_of_flag && flag@;
            update reader = false;
            deposit held += [2 => (None, Some(flag))];
            birds_eye let active = pre.writer;
            withdraw held -= [(if active { 1 } else { 0 }) => let entry];
            assert entry.0 == Some(pre.value) || (entry.1.is_some()
                && entry.1.unwrap().id() == pre.id_of_flag && !entry.1.unwrap()@);
        }
    }

    #[invariant]
    pub fn valid(&self) -> bool {
        &&& self.writer || self.reader ==> self.held.contains_pair(0, (Some(self.value), None))
        &&& self.reader ==> !self.held.contains_key(2)
        &&& self.writer && self.reader ==> self.held.contains_key(1) && self.held[1].1.is_some()
            && self.held[1].1.unwrap().id() == self.id_of_flag && !self.held[1].1.unwrap()@
        &&& self.writer && !self.reader ==> self.held.contains_key(2) && self.held[2].1.is_some()
            && self.held[2].1.unwrap().id() == self.id_of_flag && self.held[2].1.unwrap()@
    }

    #[inductive(start)]
    fn start_inductive(post: Self, value: A, flag: GhostVar<bool>) {}
    #[inductive(finish)]
    fn finish_inductive(pre: Self, post: Self) {}
    #[inductive(receive)]
    fn receive_inductive(pre: Self, post: Self, flag: GhostVar<bool>) {}
}}

type Claim<A> = ViewAt<(loan::Instance<A>, loan::reader<A>)>;

pub(in crate::queues) tracked struct Loan<A> {
    tracked instance: loan::Instance<A>,
    tracked writer: loan::writer<A>,
    tracked auth: GhostVarAuth<bool>,
    tracked claim: Claim<A>,
}

pub(in crate::queues) type Released<A> = (Claim<A>, (GhostVarAuth<bool>, GhostVar<bool>));

pub(in crate::queues) closed spec fn valid<A>(out: Released<A>) -> bool {
    let instance = out.0.value().0;
    &&& out.0.value().1.instance_id() == instance.id() && out.0.value().1.value()
    &&& out.1.0.id() == instance.id_of_flag() && out.1.0@
    &&& out.1.1.id() == instance.id_of_flag() && out.1.1@
}

pub(in crate::queues) closed spec fn value<A>(out: Released<A>) -> A { out.0.value().0.value() }

pub(in crate::queues) proof fn receive<A>(tracked released: Released<A>, tracked seen: ViewSeen) -> (tracked out: A)
    requires valid(released), seen@.contains(released.0.thread_view()),
    ensures out == value(released),
{
    let tracked (claim, (auth, flag)) = released;
    let tracked (instance, mut reader) = claim.into_inner(seen);
    let tracked (_, Tracked(entry)) = instance.receive(flag, &mut reader, (None, Some(flag)));
    if entry.0 != Some(instance.value()) {
        auth.agree(&entry.1.tracked_unwrap());
        assert(false);
    }
    entry.0.tracked_unwrap()
}

impl<A> Loan<A> {
    #[verifier::type_invariant]
    spec fn active(self) -> bool {
        &&& self.writer.instance_id() == self.instance.id() && self.writer.value()
        &&& self.auth.id() == self.instance.id_of_flag() && !self.auth@
        &&& self.claim.value().0 == self.instance
        &&& self.claim.value().1.instance_id() == self.instance.id() && self.claim.value().1.value()
    }

    pub(in crate::queues) closed spec fn value(self) -> A { self.instance.value() }

    pub(in crate::queues) closed spec fn thread_view(self) -> ThreadView { self.claim.thread_view() }

    pub(in crate::queues) proof fn start(tracked value: A, tracked seen: &mut ViewSeen) -> (tracked active: Self)
        ensures
            active.value() == value, final(seen)@ == active.thread_view(), final(seen)@.contains(old(seen)@),
    {
        let tracked (auth, flag) = GhostVarAuth::new(false);
        let tracked mut held = Map::tracked_empty();
        held.tracked_insert(0int, (Some(value), None));
        held.tracked_insert(1int, (None, Some(flag)));
        let tracked (Tracked(instance), Tracked(writer), Tracked(reader)) =
            loan::Instance::start(value, flag, held);
        let tracked (claim, view) = ViewAt::new_incl((instance, reader), *seen);
        *seen = view;
        Self { instance, writer, auth, claim }
    }

    pub(in crate::queues) proof fn borrow(tracked &self) -> (tracked value: &A)
        ensures *value == self.value(),
    {
        use_type_invariant(self);
        self.instance.borrow(&self.writer).0.tracked_borrow()
    }

    pub(in crate::queues) proof fn finish(tracked self) -> (tracked out: Released<A>)
        ensures valid(out), value(out) == self.value(), out.0.thread_view() == self.thread_view(),
    {
        use_type_invariant(&self);
        let tracked Self { instance, mut writer, mut auth, claim } = self;
        let tracked (_, Tracked(entry)) = instance.finish(&mut writer);
        let tracked mut flag = entry.1.tracked_unwrap();
        auth.update(&mut flag, true);
        (claim, (auth, flag))
    }
}
}
