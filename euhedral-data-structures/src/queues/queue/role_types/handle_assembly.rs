// verus: proven
//! Construction of public handles from their shared queue core.

use super::{Consumer, Core, Multi, Producer, Queue, Role, Single, SlotStorage};
#[cfg(verus_keep_ghost)]
use super::{multi_permits_shared_ownership, single_requires_exclusive_ownership};
use crate::queues::consumer_claim::FlagRefused;
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::arc_adoption::Unpublished;
#[cfg(verus_keep_ghost)]
use crate::queues::{WriterLease, consumer_reader::ReaderLease, role_access::RoleRight};
use std::marker::PhantomData;
use std::sync::Arc;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};

#[verus_verify]
impl<T, P: Role, C: Role, S: SlotStorage<T>> Queue<T, P, C, S> {
    #[inline]
    #[verus_spec(queue =>
        with Tracked(pending): Tracked<Unpublished>
        requires core.accepts_adoption(pending), core.role_fields().consumer_flag().ready(), core.role_fields().producer_flag().ready(),
        ensures
            *queue.arc() == core,
            forall |view: ThreadView| #[trigger] queue.producer_checkout_ready(view)
                <==> core.role_fields().producer_flag().covers_startup(view),
            forall |view: ThreadView| #[trigger] queue.consumer_checkout_ready(view)
                <==> core.role_fields().consumer_flag().covers_startup(view),
    )]
    pub(in crate::queues::queue) fn from_core(core: Core<T, S>) -> Self {
        let queue = Self {
            core: Arc::new(core),
            roles: PhantomData,
        };
        proof! { queue.bind_arc(); }
        let _published = verus_exec_expr! { Core::register_arc(&queue.core, Tracked(pending)) };
        queue
    }

    #[verus_spec(handles =>
        with Tracked(producer): Tracked<Option<RoleRight>>, Tracked(producer_seen): Tracked<ViewSeen>,
            Tracked(consumer): Tracked<Option<RoleRight>>, Tracked(consumer_seen): Tracked<ViewSeen>,
            Tracked(pending): Tracked<Unpublished>, Tracked(reader): Tracked<Option<ReaderLease>>,
            Tracked(writer): Tracked<Option<WriterLease>>
        requires
            core.accepts_adoption(pending), core.role_fields().consumer_flag().ready(),
            core.role_fields().producer_flag().ready(),
            producer.is_some() == !P::MULTI,
            consumer.is_some() == !C::MULTI,
            producer matches Some(right) ==> {
                &&& right.matches(&core.role_fields().producer_flag())
                &&& producer_seen@.contains(right.required_view())
                &&& right.writer_id() == WriterLease::writer_id(writer)
            },
            writer matches Some(lease) ==> producer matches Some(right) && {
                &&& lease.matches(core.role_fields().producer_flag().id(), right.stamp())
                &&& core.role_fields().producer_flag().writer_head() == Some(lease.progress().head())
                &&& producer_seen@.contains(lease.progress().required_view())
            },
            consumer matches Some(right) ==> {
                &&& right.matches(&core.role_fields().consumer_flag())
                &&& consumer_seen@.contains(right.required_view())
                &&& right.reader_id() == ReaderLease::reader_id(reader)
            },
            reader matches Some(lease) ==> consumer matches Some(right) && {
                &&& lease.matches(core.role_fields().consumer_flag().id(), right.stamp())
                &&& lease.head() == core.head_counter().loc() &&& lease.at_published_head()
                &&& lease.ready_to_return()
                &&& lease.parking_id() == right.parking_id()
                &&& core.role_fields().consumer_flag().initial_reader_view().is_none() && lease.parking_id().is_some()
                    ==> lease.parking_receipt().is_some()
                &&& consumer_seen@.contains(lease.required_view())
                &&& core.reader_enrolled(lease.physical().id())
            },
        ensures
            *handles.0.arc() == core,
            forall |view: ThreadView| #[trigger] handles.0.producer_checkout_ready(view)
                <==> core.role_fields().producer_flag().covers_startup(view),
            forall |view: ThreadView| #[trigger] handles.0.consumer_checkout_ready(view)
                <==> core.role_fields().consumer_flag().covers_startup(view),
            handles.1.arc() == handles.0.arc(),
            handles.2.arc() == handles.0.arc(),
            handles.1.carried().is_some() == producer.is_some(),
            handles.2.carried().is_some() == consumer.is_some(),
            handles.1.carried() == producer,
            handles.1.carried_writer() == writer,
            producer.is_some() ==> handles.1.can_release(producer_seen@),
            producer.is_some() ==> handles.1.release_bound() && handles.1.can_use(producer_seen@),
            producer.is_some() ==> handles.0.producer_here(&handles.1),
            handles.2.carried() == consumer,
            handles.2.carried_reader() == reader,
            consumer.is_some() ==> handles.2.release_bound(),
            consumer.is_some() ==> handles.2.can_use(consumer_seen@) && handles.2.can_release(consumer_seen@),
            consumer.is_some() ==> handles.0.consumer_here(&handles.2),
    )]
    pub(in crate::queues::queue) fn from_core_with_handles(
        core: Core<T, S>,
    ) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        let queue = {
            proof_with! { Tracked(pending) }
            Self::from_core(core)
        };
        let producer = {
            proof_with! { Tracked(producer), Tracked(writer) }
            queue.producer_handle()
        };
        let consumer = {
            proof_with! { Tracked(consumer), Tracked(reader) }
            queue.consumer_handle()
        };
        proof! {
            queue.producer_binding_fact(&producer);
            producer.can_use_at(producer_seen@);
            producer.can_release_at(producer_seen@);
            queue.consumer_binding_fact(&consumer);
            consumer.can_use_at(consumer_seen@);
            consumer.can_release_at(consumer_seen@);
        }
        (queue, producer, consumer)
    }

    #[inline(always)]
    #[verus_spec(handle =>
        with Tracked(custody): Tracked<Option<RoleRight>>, Tracked(writer): Tracked<Option<WriterLease>>
        requires
            custody.is_some() == !P::MULTI,
            custody matches Some(right) ==> right.matches(&self.arc().role_fields().producer_flag())
                && right.writer_id() == WriterLease::writer_id(writer),
            writer matches Some(lease) ==> custody matches Some(right) && {
                &&& lease.matches(self.arc().role_fields().producer_flag().id(), right.stamp())
                &&& self.arc().role_fields().producer_flag().writer_head() == Some(lease.progress().head())
            },
        ensures handle.arc() == self.arc(), handle.carried() == custody, handle.carried_writer() == writer,
            custody.is_some() ==> handle.release_bound(),
    )]
    fn producer_handle(&self) -> Producer<T, P, S> {
        let handle = verus_exec_expr! { Producer { core: Arc::clone(&self.core), role: PhantomData, custody: Tracked(custody), writer: Tracked(writer) } };
        proof! {
            self.bind_arc();
            handle.bind_arc();
            handle.bind_custody();
        }
        handle
    }

    #[inline(always)]
    #[verus_spec(handle =>
        with Tracked(custody): Tracked<Option<RoleRight>>, Tracked(reader): Tracked<Option<ReaderLease>>
        requires
            custody.is_some() == !C::MULTI,
            custody matches Some(right) ==> right.matches(&self.arc().role_fields().consumer_flag()),
            custody matches Some(right) ==> right.reader_id() == ReaderLease::reader_id(reader),
            reader matches Some(lease) ==> custody matches Some(right) && {
                &&& lease.matches(self.arc().role_fields().consumer_flag().id(), right.stamp())
                &&& lease.head() == self.arc().head_counter().loc()
                &&& lease.ready_to_return()
                &&& lease.parking_id() == right.parking_id()
                &&& self.arc().role_fields().consumer_flag().initial_reader_view().is_none() && lease.parking_id().is_some()
                    ==> lease.parking_receipt().is_some()
            },
        ensures handle.arc() == self.arc(), handle.carried() == custody, handle.carried_reader() == reader, handle.held_front().is_none(),
    )]
    fn consumer_handle(&self) -> Consumer<T, C, S> {
        let handle = verus_exec_expr! { Consumer { core: Arc::clone(&self.core), role: PhantomData, custody: Tracked(custody), reader: Tracked(reader), front: Tracked(None) } };
        proof! {
            self.bind_arc();
            handle.bind_arc();
            handle.bind_custody();
        }
        handle
    }
    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(live): Tracked<Option<&RoleRight>>
            -> refused: Tracked<Option<FlagRefused>>
        requires
            !P::MULTI, self.producer_checkout_ready(old(view)@),
            live matches Some(right) ==> right.matches(&self.arc().role_fields().producer_flag()),
        ensures
            live.is_some() ==> result.is_none(),
            result.is_some() ==> refused@.is_none(),
            result.is_none() ==> (refused@ matches Some(refusal)
                && refusal.flag() == self.arc().role_fields().producer_flag().id()
                && refusal.cell() == self.arc().role_fields().producer_flag().loc()),
            result matches Some(handle) ==> {
                &&& handle.arc() == self.arc()
                &&& self.producer_here(&handle)
                &&& handle.release_bound()
                &&& handle.can_use(final(view)@)
                &&& handle.carries_enrolled_writer()
            },
            final(view)@.contains(old(view)@),
    )]
    fn acquire_producer(&self) -> Option<Producer<T, P, S>> {
        proof! {
            self.bind_arc();
            self.producer_checkout_at(view@);
        }
        let flag = self.core.role_flags().producer();
        proof_decl! { let tracked right; let ghost _receipt; let tracked _reader; let tracked writer; let tracked _refusal; }
        let _enrollment = verus_exec_expr! { self.core.writer_enrollment() };
        let acquired = {
            proof_with! { Tracked(view), Tracked(live), _enrollment => (Tracked(right), Ghost(_receipt), Tracked(_reader), Tracked(writer), Tracked(_refusal)) }
            flag.try_take()
        };
        let taken = if acquired {
            let handle = {
                proof_with! { Tracked(right), Tracked(writer) }
                self.producer_handle()
            };
            proof! {
                self.producer_binding_fact(&handle);
                handle.can_use_at(view@);
                handle.can_release_at(view@);
                handle.bind_writer_enrollment();
            }
            Some(handle)
        } else {
            None
        };
        proof_with! { |= Tracked(_refusal) }
        taken
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(live): Tracked<Option<&RoleRight>>
            -> refused: Tracked<Option<FlagRefused>>
        requires
            !C::MULTI, self.consumer_checkout_ready(old(view)@),
            live matches Some(right) ==> right.matches(&self.arc().role_fields().consumer_flag()),
        ensures
            live.is_some() ==> result.is_none(),
            result.is_some() ==> refused@.is_none(),
            result.is_none() ==> (refused@ matches Some(refusal)
                && refusal.flag() == self.arc().role_fields().consumer_flag().id()
                && refusal.cell() == self.arc().role_fields().consumer_flag().loc()),
            result matches Some(handle) ==> {
                &&& handle.arc() == self.arc()
                &&& self.consumer_here(&handle)
                &&& handle.can_release(final(view)@)
                &&& handle.carries_enrolled_reader()
                &&& handle.can_use(final(view)@)
            },
            final(view)@.contains(old(view)@),
    )]
    fn acquire_consumer(&self) -> Option<Consumer<T, C, S>> {
        proof! {
            self.bind_arc();
            self.consumer_checkout_at(view@);
        }
        let flag = self.core.role_flags().consumer();
        let _enrollment = verus_exec_expr! { self.core.reader_enrollment() };
        proof_decl! {
            let tracked enrollment = _enrollment.get();
            let tracked right;
            let ghost _receipt;
            let tracked reader;
            let tracked _refusal;
        }
        proof_decl! { let tracked _writer; }
        let acquired = {
            proof_with! { Tracked(view), Tracked(live), Tracked(enrollment) => (Tracked(right), Ghost(_receipt), Tracked(reader), Tracked(_writer), Tracked(_refusal)) }
            flag.try_take()
        };
        let taken = if acquired {
            let handle = {
                proof_with! { Tracked(right), Tracked(reader) }
                self.consumer_handle()
            };
            proof! {
                self.consumer_binding_fact(&handle);
                handle.can_use_at(view@);
                handle.can_release_at(view@);
                handle.bind_reader_enrollment();
            }
            Some(handle)
        } else {
            None
        };
        proof_with! { |= Tracked(_refusal) }
        taken
    }

    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>
            -> refused: Tracked<Option<FlagRefused>>
        requires !P::MULTI ==> self.producer_checkout_ready(old(view)@),
        ensures
            P::MULTI ==> result.is_some(),
            result.is_some() ==> refused@.is_none(),
            result.is_none() ==> (refused@ matches Some(refusal)
                && refusal.flag() == self.arc().role_fields().producer_flag().id()
                && refusal.cell() == self.arc().role_fields().producer_flag().loc()),
            result matches Some(handle) ==> {
                &&& handle.arc() == self.arc()
                &&& if P::MULTI { handle.carried().is_none() } else {
                    self.producer_here(&handle) && handle.can_use(final(view)@)
                        && handle.release_bound() && handle.carries_enrolled_writer()
                }
            },
            final(view)@.contains(old(view)@),
    )]
    pub(in crate::queues) fn try_issue_producer(&self) -> Option<Producer<T, P, S>> {
        if P::MULTI {
            proof! { ThreadView::contains_refl(view@); }
            let handle = {
                proof_with! { Tracked(None), Tracked(None) }
                self.producer_handle()
            };
            proof_with! { |= Tracked(None) }
            Some(handle)
        } else {
            proof_decl! { let tracked refused: Option<FlagRefused>; }
            proof_with! { Tracked(view), Tracked(None) => Tracked(refused) }
            let taken = self.acquire_producer();
            proof_with! { |= Tracked(refused) }
            taken
        }
    }

    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>
            -> refused: Tracked<Option<FlagRefused>>
        requires !C::MULTI ==> self.consumer_checkout_ready(old(view)@),
        ensures
            C::MULTI ==> result.is_some(),
            result.is_some() ==> refused@.is_none(),
            result.is_none() ==> (refused@ matches Some(refusal)
                && refusal.flag() == self.arc().role_fields().consumer_flag().id()
                && refusal.cell() == self.arc().role_fields().consumer_flag().loc()),
            result matches Some(handle) ==> {
                &&& handle.arc() == self.arc()
                &&& if C::MULTI { handle.carried().is_none() && handle.carried_reader().is_none() } else {
                    self.consumer_here(&handle) && handle.can_release(final(view)@) && handle.can_use(final(view)@) && handle.carries_enrolled_reader()
                }
            },
            final(view)@.contains(old(view)@),
    )]
    pub(in crate::queues) fn try_issue_consumer(&self) -> Option<Consumer<T, C, S>> {
        if C::MULTI {
            proof! { ThreadView::contains_refl(view@); }
            let handle = {
                proof_with! { Tracked(None), Tracked(None) }
                self.consumer_handle()
            };
            proof_with! { |= Tracked(None) }
            Some(handle)
        } else {
            proof_decl! { let tracked refused: Option<FlagRefused>; }
            proof_with! { Tracked(view), Tracked(None) => Tracked(refused) }
            let taken = self.acquire_consumer();
            proof_with! { |= Tracked(refused) }
            taken
        }
    }
}

type FirstProducer<T, P, S> = (Option<Producer<T, P, S>>, Tracked<Option<FlagRefused>>);
type FirstConsumer<T, C, S> = (Option<Consumer<T, C, S>>, Tracked<Option<FlagRefused>>);

#[verus_verify]
impl<T, P: Role, C: Role, S: SlotStorage<T>> Queue<T, P, C, S> {
    /// `try_issue_producer` for a thread that has seen nothing, with the refusal returned as a
    /// plain value so that code outside the attribute style can read it.
    #[inline(always)]
    #[verus_spec(out =>
        requires self.producer_checkout_ready(ThreadView::empty()),
        ensures
            P::MULTI ==> out.0.is_some(),
            out.0 matches Some(handle) ==> handle.arc() == self.arc(),
            out.0.is_none() ==> (out.1@ matches Some(refusal)
                && refusal.flag() == self.arc().role_fields().producer_flag().id()
                && refusal.cell() == self.arc().role_fields().producer_flag().loc()),
    )]
    pub(in crate::queues) fn first_producer_checkout(&self) -> FirstProducer<T, P, S> {
        proof_decl! {
            let tracked mut view = ViewSeen::new();
            let tracked refused: Option<FlagRefused>;
        }
        let taken = {
            proof_with! { Tracked(&mut view) => Tracked(refused) }
            self.try_issue_producer()
        };
        (taken, verus_exec_expr! { Tracked(refused) })
    }

    /// `try_issue_consumer` for a thread that has seen nothing, with the refusal returned as a
    /// plain value so that code outside the attribute style can read it.
    #[inline(always)]
    #[verus_spec(out =>
        requires self.consumer_checkout_ready(ThreadView::empty()),
        ensures
            C::MULTI ==> out.0.is_some(),
            out.0 matches Some(handle) ==> handle.arc() == self.arc(),
            out.0.is_none() ==> (out.1@ matches Some(refusal)
                && refusal.flag() == self.arc().role_fields().consumer_flag().id()
                && refusal.cell() == self.arc().role_fields().consumer_flag().loc()),
    )]
    pub(in crate::queues) fn first_consumer_checkout(&self) -> FirstConsumer<T, C, S> {
        proof_decl! {
            let tracked mut view = ViewSeen::new();
            let tracked refused: Option<FlagRefused>;
        }
        let taken = {
            proof_with! { Tracked(&mut view) => Tracked(refused) }
            self.try_issue_consumer()
        };
        (taken, verus_exec_expr! { Tracked(refused) })
    }
}

#[verus_verify]
impl<T, C: Role, S: SlotStorage<T>> Queue<T, Multi, C, S> {
    /// Creates a producer handle.
    pub fn producer(&self) -> Producer<T, Multi, S> {
        self.issue_producer()
    }

    #[inline(always)]
    #[verus_spec(handle => ensures handle.arc() == self.arc())]
    pub(in crate::queues) fn issue_producer(&self) -> Producer<T, Multi, S> {
        proof! { multi_permits_shared_ownership(); }
        proof_with! { Tracked(None), Tracked(None) }
        self.producer_handle()
    }
}

#[verus_verify]
impl<T, P: Role, S: SlotStorage<T>> Queue<T, P, Multi, S> {
    /// Creates a consumer handle.
    pub fn consumer(&self) -> Consumer<T, Multi, S> {
        self.issue_consumer()
    }

    #[inline(always)]
    #[verus_spec(handle => ensures handle.arc() == self.arc())]
    pub(in crate::queues) fn issue_consumer(&self) -> Consumer<T, Multi, S> {
        proof! { multi_permits_shared_ownership(); }
        proof_with! { Tracked(None), Tracked(None) }
        self.consumer_handle()
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Producer<T, Multi, S> {
    #[inline]
    #[verus_spec(handle => ensures handle.arc() == self.arc(), handle.carried().is_none())]
    pub(in crate::queues::queue) fn clone_handle(&self) -> Self {
        let handle = verus_exec_expr! { Self { core: Arc::clone(&self.core), role: PhantomData, custody: Tracked(None), writer: Tracked(None) } };
        proof! {
            self.bind_arc();
            handle.bind_arc();
            handle.bind_custody();
        }
        handle
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Consumer<T, Multi, S> {
    #[inline]
    #[verus_spec(handle => ensures handle.arc() == self.arc(), handle.carried().is_none(), handle.carried_reader().is_none())]
    pub(in crate::queues::queue) fn clone_handle(&self) -> Self {
        let handle = verus_exec_expr! { Self { core: Arc::clone(&self.core), role: PhantomData, custody: Tracked(None), reader: Tracked(None), front: Tracked(None) } };
        proof! {
            self.bind_arc();
            handle.bind_arc();
            handle.bind_custody();
        }
        handle
    }
}

#[verus_verify]
impl<T, C: Role, S: SlotStorage<T>> Queue<T, Single, C, S> {
    /// Takes the single producer if no live handle owns it.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(live): Tracked<Option<&Producer<T, Single, S>>>
        requires self.producer_checkout_ready(old(view)@),
            live matches Some(handle) ==> self.producer_here(handle),
        ensures
            live.is_some() ==> result.is_none(),
            result matches Some(handle) ==> self.producer_here(&handle)
                && handle.can_release(final(view)@) && handle.can_use(final(view)@) && handle.carries_enrolled_writer(),
            final(view)@.contains(old(view)@),
            self.producer_checkout_ready(final(view)@),
    )]
    pub fn try_producer(&self) -> Option<Producer<T, Single, S>> {
        proof_decl! {
            let ghost before = view@;
            let tracked _refused;
            let tracked witness = match live {
                Some(handle) => {
                    self.producer_binding_fact(handle);
                    handle.bind_custody();
                    Some(handle.custody.borrow().tracked_borrow())
                },
                None => None,
            };
        }
        proof! { single_requires_exclusive_ownership(); }
        let received = {
            proof_with! { Tracked(view), Tracked(witness) => Tracked(_refused) }
            self.acquire_producer()
        };
        proof! { self.retain_producer_checkout_view(before, view@); }
        received
    }
}

#[verus_verify]
impl<T, P: Role, S: SlotStorage<T>> Queue<T, P, Single, S> {
    /// Takes the single consumer if no live handle owns it.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(live): Tracked<Option<&Consumer<T, Single, S>>>
        requires
            self.consumer_checkout_ready(old(view)@),
            live matches Some(handle) ==> self.consumer_here(handle),
        ensures
            live.is_some() ==> result.is_none(),
            result matches Some(handle) ==> {
                &&& self.consumer_here(&handle)
                &&& handle.can_release(final(view)@)
                &&& handle.carries_enrolled_reader()
                &&& handle.can_use(final(view)@)
            },
            final(view)@.contains(old(view)@),
    )]
    pub fn try_consumer(&self) -> Option<Consumer<T, Single, S>> {
        proof_decl! {
            let tracked _refused;
            let tracked witness = match live {
                Some(handle) => {
                    self.consumer_binding_fact(handle);
                    handle.bind_custody();
                    Some(handle.custody.borrow().tracked_borrow())
                },
                None => None,
            };
        }
        proof! { single_requires_exclusive_ownership(); }
        proof_with! { Tracked(view), Tracked(witness) => Tracked(_refused) }
        self.acquire_consumer()
    }
}
