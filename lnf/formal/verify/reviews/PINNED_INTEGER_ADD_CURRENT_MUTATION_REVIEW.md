# Current pinned integer-add mutation and guard

## Source and preservation

Initial trusted Stop checkpoint: `20261007T134353Z-d71034ae278d`, commit
`d71034ae278decb55e0a0f26e4ead78acf38ee67`; 567 sources / 5,268 roots,
atomic capture and all original checker constraints passed. Previous turn:
verified progress, including the explicitly documented source correction.
The four retracted variant-source flags remain false; all prior proof files,
axiom sets, other flags, counterexamples and baseline remain preserved.

Fresh primary source read:
[pinned CPython setobject.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c),
commit `0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847`.
The actual `found_unused` tail increments fill and used, stores key and hash,
reloads fill once for the unsigned guard, and uses its **saved local mask**.
On resize, the ternary expression contains a used read for its test and
another used read for the selected multiplication. Existing keys release
the acquired query reference. No freeslot variant operation is introduced.
The source review establishes correspondence at this conditional source
expression level; it is not an installed binary/compiler/layout certificate.

## Four modules / 23 public roots

- `NativeByteLibraryRangeFrame`: six roots. Actual scalar reads/stores and
  memset/memcpy payload destinations derive protected byte-range equality by
  induction on the ordered library run. Current integer size and digit reads
  retain their ownership and initialized values. Successful optional decoding
  and total ghost decoding are both preserved. The safety input describes
  physical write destinations, not a desired final heap/frame certificate.
- `SourceNativeIntegerAddMutationFrame`: five roots. Ordinary initial
  header/table separation from query and active-key integer payload ranges
  proves range safety for every actual virgin prefix event. The query's
  initial INCREF is also framed. Current normalized integer fields and
  successful old-key decoding are derived on the actual after-heap.
- `SourceNativeIntegerAddCurrentTerminal`: three roots. Ordinary initial
  fields, query count/room, allocation/count invariants, storage, and physical
  query/mutation geometry construct the same acquisition and terminating
  pinned probe internally. Existing return restores the original byte heap.
  Missing outcomes construct the six-event byte library mutation and derive
  current byte validity, table representation using the **current decoder**,
  incremented metadata agreement, storage, allocation shape, current query
  integer fields, successful old-key decoding and retained acquired count.
  The new query is not evaluated through an arbitrary supplied object-value
  oracle. Signed fill/used room and query pointer range follow from ordinary
  initial allocation/count ownership. Dummy address/exclusion remain ordinary
  physical profile inputs, rather than inferred installed type facts.
- `SourceNativePinnedIntegerAddGuard`: nine roots. The literal one-fill-read
  guard uses the already saved mask, without an invented second mask load.
  Resize handoff retains both used source expressions. Initial array
  allocation and count-match bounds derive the selected multiplication's
  signed room. The same atomic byte packet composes with these guard reads.
  The ordinary existence theorem constructs all prior stages and classifies
  the guard/minimum internally, without a completed acquisition, probe,
  mutation, post-write heap, decoder, output, budget, or guard result premise.

The final ordinary existence root is
`LNF.Reducible.nativePinnedIntegerAddCurrentGuard_exists`.
All imports and public roots are appended to the original files.
Only the four existing cost rows gain appended roots and scope text;
no status or unrelated row is promoted.

## Exact cost and scope

Let R be actual probe rounds, C original capacity and W the sum of weights
of the actual visited entries. Active entry weight is 37 + twice the
integer magnitude digit count; other entries weigh 37. Existing termination
bounds remain R <= 13 + C, positions <= 10 * (13 + C), comparisons <= positions.

The genuine ordered modeled memory payload has at most 5 + R + W events
through existing-key return, 10 + R + W through unused-key normal return,
and 12 + R + W through resize handoff. The last two bounds include query
INCREF, the same normal probe, six mutation expressions, and respectively
one or three guard/minimum reads. Ghost value decoding is not an additional
C digit scan, and these expression counts are not machine instruction costs.

The prefix may fill the final unused slot. It has exact stored counts and
physical representation, but it is not silently declared a ready next
lookup state before a successful resize. General placement/hash invariants,
current full graph/method/caller readiness and the normal resize result are
not consequences of this prefix alone. Initial physical interval separation
is explicit; its derivation from a complete typed graph allocation history
remains part of whole-runtime binding.

Next: compose the **same** acquired-query/current-decoded probe, mutation,
saved-mask guard and selected minimum with the existing actual malloc /
embedded rebuild / original-owner retirement driver. Derive query-reference
and successful current integer decoder frames through every resize write,
fresh allocation and retirement; retain failure partial writes and pending
NoMemory construction. Then connect supported current graph and finite/GC
histories. Actual integer hash/placement/types, all general/Unicode/error /
restart/overflow/USE_STACKCHECK/deallocator paths, global/GIL/ABI/library /
allocator/compiler/vendor/source-binary/machine/full runtime costs and every
remaining reducible-first paper obligation remain open.

## Verification

Focused builds passed all four new modules and the final ordinary existence
root under Lean 4.35.0-rc3, compiler commit
`470d5ce1400764999581fd26d5d72b00d990b0f4`, through the unchanged guarded
adapter. Full unchanged guarded workspace audit passed at 2026-10-07T13:57:06.205384+00:00 with571 sources/5291 roots. All23 new roots use only accepted logical axioms; every5268 preceding axiom set and prior Lean source remains unchanged, except prefix-preserving appended imports/audit roots. Exact four new sources, current source/claim/paper hashes and compiler pin match. All24 protected inputs and all paths outside the allowed proof/bookkeeping set remain unchanged. Only four cost rows append roots/remaining; other183 rows, metadata and every status are preserved. Every prior Boolean, including the four false retracted source flags and true matched-rich flag, remains unchanged. Original checker, resource quotas, source-stability and inventory/ledger constraints passed. This supplementary preservation comparison does not replace any original checker. Both paper flags remain false. Independent immutable checkpoint passed; details below.
The persistent Goal stays active.


Independent immutable checkpoint 20261007T135940Z-cf1d18bb00c8, commitcf1d18bb00c8033a12d4f0349b057e466f9865a4, passed at 2026-10-07T13:59:47.460890+00:00 with571 sources/5291 roots, atomic capture and every full original checker constraint. All23 current-decoder/mutation/guard roots are preserved independently. All preceding5268 roots/source bytes, all prior flags and the four explicit source-attribution retractions remain unchanged. Both paper flags remain false. Trusted Stop captures final documentation.


## Current integer decoder through resize and retirement

Seven modules/35 roots now derive actual byte and live-view frames from source write footprints, including uninitialized digit padding, and compose all supported resize payload choices with the SAME acquired-query/probe/mutation/saved-mask guard. Exact entry pointer/cache origin, retained query reference and final CURRENT byte-decoded stored table are derived. See [PINNED_INTEGER_ADD_RESIZE_CURRENT_REVIEW.md](PINNED_INTEGER_ADD_RESIZE_CURRENT_REVIEW.md) for initial physical premises, represented interface scope, and remaining hash/type/graph/coordinator/runtime gates. Neither paper status is promoted.
