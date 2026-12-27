// verus: proven
//! Shared ownership of the vacant tag, the LINK release and its one withdrawal.

use super::{LinkHandoff, LinkPublication};
use crate::queues::verus::entry_markers::{MarkerInvariant, ReleasedClaim};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, store_insert_history};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

pub(in crate::queues) tracked struct LinkedClaim<C, A> {
    held: ViewAt<ReleasedClaim>,
    source: Ghost<LinkPublication<C, A>>,
}

pub(in crate::queues) closed spec fn claim_for<C, A>(
    linked: LinkedClaim<C, A>, marker: MarkerInvariant, publication: LinkPublication<C, A>,
) -> bool {
    &&& linked.source@ == publication
    &&& linked.held.value().of(marker)
    &&& publication.receipt().message_view.contains(linked.held.thread_view())
}

pub(in crate::queues) proof fn acquire_claim<C, A>(
    tracked linked: LinkedClaim<C, A>, tracked marker: &MarkerInvariant,
    tracked publication: &LinkPublication<C, A>, tracked link: &LinkHandoff<C>, tracked seen: ViewSeen,
) -> (tracked claim: ReleasedClaim)
    requires claim_for(linked, *marker, *publication), link.acquired_from(publication, seen@),
    ensures claim.of(*marker),
{
    ThreadView::contains_trans(seen@, publication.receipt().message_view, linked.held.thread_view());
    linked.held.into_inner(seen)
}

#[verifier::reject_recursive_types(A)]
pub(in crate::queues) ghost struct ExchangeKey<A> {
    pub prior: AtomicPointsTo<A>,
    pub link: spec_fn(A) -> bool,
    pub marker: Option<MarkerInvariant>,
    pub sender: Loc,
    pub receiver: Loc,
}

pub(in crate::queues) type Acquired<C, A> = (
    AtomicPointsTo<A>, LinkPublication<C, A>, LinkHandoff<C>, Option<LinkedClaim<C, A>>,
);

pub(in crate::queues) type LinkOffer = Option<ViewAt<ReleasedClaim>>;
pub(in crate::queues) type Snapshot<C, A> = Option<(LinkPublication<C, A>, AtomicPointsTo<A>)>;
pub(in crate::queues) type Progress<C, A> = GhostVar<Snapshot<C, A>>;
pub(in crate::queues) type Message<C, A> = (Ghost<LinkPublication<C, A>>, LinkOffer);
type Owners<C, A> = (GhostVarAuth<Snapshot<C, A>>, GhostVarAuth<Snapshot<C, A>>);
pub(in crate::queues) type State<C, A> = (Owners<C, A>, Option<(AtomicPointsTo<A>, Option<Message<C, A>>)>);

pub(in crate::queues) struct Transfer;

pub(in crate::queues) type Exchange<C, A> = ObjectiveInvariant<ExchangeKey<A>, State<C, A>, Transfer>;

pub(in crate::queues) open spec fn offered(marker: Option<MarkerInvariant>, claim: LinkOffer, view: ThreadView) -> bool {
    &&& marker.is_some() == claim.is_some()
    &&& claim matches Some(held) ==> held.value().of(marker.unwrap()) && view.contains(held.thread_view())
}

pub(in crate::queues) open spec fn published<C, A>(
    key: ExchangeKey<A>, point: AtomicPointsTo<A>, publication: LinkPublication<C, A>,
) -> bool {
    &&& publication.recorded_by(point)
    &&& (key.link)(publication.marker())
    &&& point.hist().is_max_timestamp(publication.receipt().timestamp)
    &&& store_insert_history(key.prior, point, publication.marker(), publication.receipt().timestamp,
        publication.receipt().message_view)
}

pub(in crate::queues) open spec fn delivered<C, A>(
    key: ExchangeKey<A>, point: AtomicPointsTo<A>, msg: Message<C, A>,
) -> bool {
    &&& published(key, point, msg.0@)
    &&& offered(key.marker, msg.1, msg.0@.receipt().message_view)
}

impl<C, A> InvariantPredicate<ExchangeKey<A>, State<C, A>> for Transfer {
    closed spec fn inv(key: ExchangeKey<A>, state: State<C, A>) -> bool {
        let ((sender, receiver), slot) = state;
        &&& sender.id() == key.sender && receiver.id() == key.receiver
        &&& sender@ matches Some((receipt, point)) ==> published(key, point, receipt)
        &&& if let Some((point, packet)) = slot {
            &&& receiver@.is_none()
            &&& if let Some(msg) = packet {
                &&& sender@ == Some((msg.0@, point))
                &&& delivered(key, point, msg)
            } else {
                &&& sender@.is_none() && point == key.prior
            }
        } else {
            &&& sender@.is_some() && receiver@ == sender@
        }
    }
}

pub(in crate::queues) proof fn share<C, A>(
    tracked point: AtomicPointsTo<A>, link: spec_fn(A) -> bool, marker: Option<MarkerInvariant>, ns: int,
) -> (tracked out: (Exchange<C, A>, Progress<C, A>, Progress<C, A>))
    ensures
        out.0.constant().prior == point, out.0.constant().link == link, out.0.constant().marker == marker,
        out.0.constant().sender == out.1.id(), out.0.constant().receiver == out.2.id(),
        out.1@.is_none(), out.2@.is_none(), out.0.namespace() == ns,
{
    let tracked (sender, producer) = GhostVarAuth::<Snapshot<C, A>>::new(None);
    let tracked (receiver, consumer) = GhostVarAuth::<Snapshot<C, A>>::new(None);
    let ghost key = ExchangeKey { prior: point, link, marker, sender: sender.id(), receiver: receiver.id() };
    let tracked state = ((sender, receiver), Some((point, None)));
    (Exchange::<C, A>::new(key, state, ns), producer, consumer)
}

pub(in crate::queues) proof fn vacant<C, A>(
    key: ExchangeKey<A>, tracked state: State<C, A>, tracked writer: &Progress<C, A>,
) -> (tracked out: (Owners<C, A>, AtomicPointsTo<A>))
    requires Transfer::inv(key, state), writer.id() == key.sender, writer@.is_none(),
    ensures out.1 == key.prior, out.0.0.id() == key.sender, out.0.1.id() == key.receiver,
        out.0.0@.is_none(), out.0.1@.is_none(),
{
    let tracked ((mut sender, receiver), slot) = state;
    sender.agree(writer);
    ((sender, receiver), slot.tracked_unwrap().0)
}

pub(in crate::queues) proof fn deposit<C, A>(
    key: ExchangeKey<A>, tracked owners: Owners<C, A>, tracked writer: &mut Progress<C, A>,
    tracked point: AtomicPointsTo<A>, tracked publication: LinkPublication<C, A>, tracked claim: LinkOffer,
) -> (tracked state: State<C, A>)
    requires
        owners.0.id() == key.sender, owners.1.id() == key.receiver,
        owners.0@.is_none(), owners.1@.is_none(),
        old(writer).id() == key.sender, old(writer)@.is_none(),
        offered(key.marker, claim, publication.receipt().message_view),
        publication.recorded_by(point), (key.link)(publication.marker()),
        point.hist().is_max_timestamp(publication.receipt().timestamp),
        store_insert_history(key.prior, point, publication.marker(), publication.receipt().timestamp,
            publication.receipt().message_view),
    ensures
        Transfer::inv(key, state), final(writer).id() == key.sender, final(writer)@ == Some((publication, point)),
{
    let tracked (mut sender, receiver) = owners;
    sender.update(writer, Some((publication, point)));
    ((sender, receiver), Some((point, Some((Ghost(publication), claim)))))
}

/// Confirm the sender's publication without waiting for the consumer. The
/// invariant keeps this evidence even after the tag and claim are withdrawn.
pub(in crate::queues) proof fn writer_publication<C, A>(
    tracked shared: &Exchange<C, A>, tracked writer: &Progress<C, A>, tracked credit: OpenInvariantCredit,
) -> (tracked receipt: LinkPublication<C, A>)
    requires writer.id() == shared.constant().sender, writer@.is_some(),
    ensures
        receipt == writer@.unwrap().0,
        published(shared.constant(), writer@.unwrap().1, receipt),
    opens_invariants [shared.namespace()]
{
    let tracked receipt;
    open_atomic_invariant_in_proof!(credit => shared.inner() => state => {
        let tracked ((mut sender, receiver), slot) = state;
        sender.agree(writer);
        let ghost p = sender@.unwrap().0;
        receipt = LinkPublication { successor: Ghost(p.successor@), marker: Ghost(p.marker@), release: Ghost(p.release@) };
        state = ((sender, receiver), slot);
    });
    receipt
}

/// Expose the stored receipt for the Acquire while the claim stays in the exchange.
pub(in crate::queues) proof fn inspect<C, A>(
    key: ExchangeKey<A>, tracked state: State<C, A>, tracked reader: &Progress<C, A>,
) -> (tracked out: (Owners<C, A>, AtomicPointsTo<A>, Option<Message<C, A>>, Option<LinkPublication<C, A>>))
    requires Transfer::inv(key, state), reader.id() == key.receiver, reader@.is_none(),
    ensures
        Transfer::inv(key, (out.0, Some((out.1, out.2)))),
        out.1.loc() == key.prior.loc(),
        out.2.is_none() ==> out.1 == key.prior,
        out.2 matches Some(msg) ==> delivered(key, out.1, msg),
        out.3.is_some() == out.2.is_some(),
        out.3 matches Some(receipt) ==> receipt == out.2.unwrap().0@,
{
    let tracked ((sender, mut receiver), slot) = state;
    receiver.agree(reader);
    let tracked (point, msg) = slot.tracked_unwrap();
    let tracked receipt = if msg.is_some() {
        let ghost p = msg.unwrap().0@;
        Some(LinkPublication { successor: Ghost(p.successor@), marker: Ghost(p.marker@), release: Ghost(p.release@) })
    } else {
        None
    };
    ((sender, receiver), point, msg, receipt)
}

pub(in crate::queues) proof fn withdraw<C, A>(
    key: ExchangeKey<A>, tracked owners: Owners<C, A>, tracked reader: &mut Progress<C, A>,
    point: AtomicPointsTo<A>, tracked msg: Message<C, A>, tracked link: &LinkHandoff<C>, view: ThreadView,
) -> (tracked out: (State<C, A>, Option<LinkedClaim<C, A>>))
    requires
        Transfer::inv(key, (owners, Some((point, Some(msg))))),
        old(reader).id() == key.receiver, old(reader)@.is_none(),
        link.acquired_from(&msg.0@, view),
    ensures
        Transfer::inv(key, out.0), final(reader).id() == key.receiver, final(reader)@ == Some((msg.0@, point)),
        out.1.is_some() == key.marker.is_some(),
        out.1 matches Some(linked) ==> claim_for(linked, key.marker.unwrap(), msg.0@),
{
    let tracked (sender, mut receiver) = owners;
    receiver.update(reader, Some((msg.0@, point)));
    let tracked token = if msg.1.is_some() {
        Some(LinkedClaim { held: msg.1.tracked_unwrap(), source: msg.0 })
    } else {
        None
    };
    (((sender, receiver), None), token)
}

/// After the handoff, the two independent witnesses name the same write.
pub(in crate::queues) proof fn agree<C, A>(
    tracked shared: Exchange<C, A>, tracked writer: &Progress<C, A>, tracked reader: &Progress<C, A>,
)
    requires
        writer.id() == shared.constant().sender,
        reader.id() == shared.constant().receiver, reader@.is_some(),
    ensures reader@ == writer@,
    opens_invariants [shared.namespace()]
{
    let tracked ((mut sender, mut receiver), _) = shared.into_inner();
    sender.agree(writer);
    receiver.agree(reader);
}

/// Reclaim the published word under sole ownership of the exchange before any receiver withdrawal.
pub(in crate::queues) proof fn reclaim_published<C, A>(
    tracked shared: Exchange<C, A>, tracked writer: &Progress<C, A>, tracked reader: &Progress<C, A>,
) -> (tracked point: AtomicPointsTo<A>)
    requires
        writer.id() == shared.constant().sender,
        writer@.is_some(),
        reader.id() == shared.constant().receiver,
        reader@.is_none(),
    ensures
        point == writer@.unwrap().1,
        published(shared.constant(), point, writer@.unwrap().0),
    opens_invariants [shared.namespace()]
{
    let tracked ((mut sender, mut receiver), slot) = shared.into_inner();
    sender.agree(writer);
    receiver.agree(reader);
    slot.tracked_unwrap().0
}

} // verus!
