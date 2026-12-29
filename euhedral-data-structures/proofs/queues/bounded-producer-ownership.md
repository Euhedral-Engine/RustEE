# Bounded producer ownership

A bounded SPSC queue installs one writer and its producer entry cache for
the original slot array. Enrollment ties the writer to the producer flag
and the Core's physical head counter. The writer carries the current
tail and epoch permissions and the cache records the head observation
that granted their credit. A held producer owns both through its role.

The constructor that issues handles puts the writer in the first
producer. The constructor that leaves the role free parks that same
writer in the producer flag. Its startup view covers initialization
beyond what the flag's first free write may show. A checked caller can
join the constructor's startup view into its own view before checkout.
A successful attempt advances the view, and the new view remains ready
for another attempt. A bounded queue with a multi role leaves the
physical writer protocol unattached and accepts any initial producer
checkout view.

A held producer returns the writer and entry cache in the flag's
existing Release. The next successful Acquire recovers the writer under
the published view and binds it to the new checkout stamp. The released
stamp cannot authorize the new handle. The Core's enrollment receipt
lets checkout confirm it recovered the original writer.

A checked bounded offer takes the writer from the actual handle. Its
Relaxed tail sample relates the writer's current credit to the physical
head, tail, and epoch words. A successful offer updates the published
tail. A refusal hands back the original item, writer, and cache. The
handle regains custody in either case.

The [writer's chunk](../../src/queues/core/assembly.rs) keeps the single
pointer write made at construction. Its lease binds the pointer to the
original slot array. The [producer](../../src/queues/queue/role_types.rs)
retains that same lease across a successful offer, a short fill and a
refusal. Neither wrapping the cursor nor reusing a slot adds capacity.

The [public checkout clients](../../tests/unit/queue_checkout.rs)
exercise startup with a joined view, checkout with the resulting view,
and unattached startup. The [bounded offer clients](../../tests/unit/queues/bounded_activation.rs)
exercise the original writer through tagged and compact publication.
The [flag clients](../../tests/unit/queues/core/actual_arc_role_control.rs)
check writer identity, view coverage, and a fresh stamp on successful
checkout. The [single-producer callers](../../tests/unit/queues/spsc_producer.rs)
also use the public handles. In the three-item case they offer one item,
fill two positions and retain the rest of the input. The next offer
returns its original item. The short fill and the refusal both report
the same observed tail and head. The producer still holds the same next
ticket after refusal.
