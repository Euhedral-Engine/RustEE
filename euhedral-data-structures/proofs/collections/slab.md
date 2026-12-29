# Slab

The [slab](../../src/collections/slab.rs) proves that each live value keeps its index
until removal. Empty slots form a LIFO sequence with no duplicates, and that
sequence agrees with the physical links. A successful insertion reuses its
head or uses a reserved slot. A full slab returns the value or the uncalled
constructor and keeps its capacity. A checked lookup returns the corresponding value
or reports absence. Mutable access can change only the returned value.
Reserve preserves the values and vacancy order. It succeeds without growing
storage when the occupied count plus the request fits the reserved slots.
Clear leaves no live slots.

A [verified caller](../../tests/unit/collections_client.rs) fills a slab,
removes two values, edits the survivor, and fills both vacancies in
reverse removal order. The survivor keeps its edit and its slot. The
first insertion after a clear reuses index zero.

The [free-list proofs](../../src/collections/verus/slab.rs) use Verus's vector
sequence model and the [Rust replacement contract](../../src/collections/verus/std_specs.rs).
The [vector capacity boundary](../../src/collections/vec_support.rs) specifies
reservation and storage-preserving vector updates. The
[shared](../../src/collections/slab/iter.rs), [mutable](../../src/collections/slab/iter_mut.rs),
and [draining](../../src/collections/slab/drain.rs) iterators yield occupied slots in
index order and report exact remaining lengths. The mutable iterator's borrow
contract ties the returned value's updates to its source slot. Each step
preserves the relation between the current and final vacancy links. After
ending the Rust iterator borrow, verified callers can use
`confirm_slot_links` on the saved final iterator snapshot to recover the
slab invariant and the values of untouched slots. The snapshot and
confirmation are erased from the Rust build.

```rust,ignore
let ghost tail;
{
    let mut iter = slab.iter_mut();
    if let Some((_, item)) = iter.next() {
        *item = 42;
    }
    proof { tail = iter; }
}
proof { tail.confirm_slot_links(); }
slab.clear();
```

The draining iterator leaves the slab empty at the original capacity. Its
standard-library boundary uses a full-range vector drain, which empties
the vector when the iterator is created. Rust tests exercise allocation
reuse, partial draining, and destructor unwinding.
