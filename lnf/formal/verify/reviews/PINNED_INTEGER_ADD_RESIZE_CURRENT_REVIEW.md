# Pinned normal integer add: current resize decoder and reference frames

## Baseline and source

Initial verified Stop: `20261007T140034Z-e7b13644aacb`, commit
`e7b13644aacbe45db82064eec9e0f3ba3ccfbc5f`, 571 sources / 5,291 roots,
atomic capture and all original guards passed. Previous turn: verified progress.
Original baseline and all proof/counterexample evidence remain preserved.

Fresh primary read of
[pinned CPython setobject.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c),
commit `0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847`, covers `set_add_entry`,
`set_insert_clean` and `set_table_resize`. Add inserts into unused storage;
resize uses the selected minimum, may save the embedded table to scratch,
clears the destination, reinserts active pointer/cache payloads and releases
the **original** malloced owner after rebuild. Allocation failure precedes
NoMemory construction. The four previously retracted variant flags remain
false. This review does not certify installed ABI/library/compiler/binary
behavior or erase any pending error constructor.

## Seven modules / 35 roots

- `NativeByteFootprint` (nine roots): the same old word footprint bounds
  **every written byte** of the actual scalar/bulk library payload. A byte in
  a bulk destination has a covering source word; footprint membership derives
  the entire containing eight-byte range. Every protected byte is therefore
  preserved directly. No whole-word initialization or padding assumption is
  introduced to recover a four-byte digit from a `None` word projection.
- `NativeByteLifetimeFrames` (five roots): whole-owner invalidation frames
  protected ranges, retained word ownership derives byte-field ownership,
  and the rounded integer payload buffer covers the actual size/digit range.
  Current successful optional/total decoding follows from preserved initialized
  reads and the retained live owner, even with partially initialized padding.
- `SourceNativeSetResizeByteFrames` (two roots): actual guarded allocator
  response and original-table release construct ordered lifetime packets and
  arbitrary protected live-view byte frames. Fresh-range separation derives
  allocation frames; original-owner separation derives release frames.
- `SourceNativeSetResizeFootprintDriver` (five roots): all five computed
  choices internally construct phased footprints, refining the preserved
  client path. Noop writes nothing; small-copy uses object/scratch regions;
  shrink uses the header/embedded table; malloced rebuild uses header/new table;
  allocation failure starts no rebuild. The ordinary driver constructs its
  own logical resize, fields, counts, keys, costs, owner and frame results.
- `SourceNativeSetResizeByteDriver` (three roots): the same memory/allocation /
  retirement phases lift to a single actual byte-library/lifetime run. Its
  current owner list and every protected byte range survive. For any ordinary
  initial normalized integer payload with live ownership and separation, the
  final fields and decoder are derived internally on this same result heap.
- `SourceSetResizeEntryOrigin` (four roots): every final active entry comes
  from the same initial **value/pointer/cached-hash triple**. Rehash preserves
  this provenance, stronger than a logical key-set permutation alone.
- `SourceNativePinnedIntegerAddResize` (seven roots): initial live integer
  payload geometry derives the preceding mutation geometry. Exact entry
  provenance transports current integer fields and values to the resize
  output. The final stored table uses its current byte decoder. Query count
  and its owned reference-count view survive all supported resize choices,
  while current query decoding equals the original initialized value.

The final ordinary existence root is
`LNF.Reducible.nativePinnedIntegerAddCurrentResize_exists`.
It constructs query acquisition, actual normal pinned probing, virgin stores,
saved-mask guard/minimum and conditional resize internally from initial
observations, metadata/allocation/storage invariants and physical geometry.
It assumes no completed probe/mutation/resize, selected outcome, post-heap,
decoder/frame/output/packet/budget certificate. Existing-key return is retained;
unused normal return remains represented; growing outcomes compose the same
ordered atomic/library/lifetime packet on changing owner lists. Selected
allocation failure retains the preceding inserted table/counters/query
reference before error construction. Initial allocator provenance is the
existing fresh-range primitive contract, not an installed malloc proof.

## Scope and next gate

The result includes current byte validity, stored table/counter representation,
exact metadata agreement and current physical receiver/scratch readiness.
`NativeSetCallReady` is allocation/table/scratch geometry; it does not silently
assert the graph's functional invariant, next lookup space after a failed grow,
or a complete mapped-client method history. The ordinary initial key payload
geometry still needs binding to the full graph/type/global allocation history.

This composes the **existing represented resize memory payload interface**.
It retains its actual modeled word reads/stores and whole memcpy/memset /
allocation/release events and logical scan/slot/round bounds. It does not yet
execute or charge every literal coordinator load, doubling/test/arithmetic /
control/call expression or installed allocator/library/machine operation.
The prior exact add-prefix bounds are preserved; no new constant-time hash,
comparison, bulk memory or complete n,m,d runtime bound is asserted.

Next: bind the same normal integer packet to supported source stored-call,
receiver/graph and finite/GC histories with current fields on each successive
call. Construct the actual pinned integer hash provider and placement/type
binding from ordinary initial byte/type inputs; retain digit-dependent cost.
Then discharge all literal coordinator/caller/control charges, general/Unicode /
restart/error/overflow/USE_STACKCHECK/deallocator paths, global/GIL/atomic/ABI /
vendor/library/allocator/compiler/source-binary/machine runtime and every
remaining reducible-first correctness, cost, backend and evidence gate.

## Verification

Final focused ordinary construction passed 504 dependencies under
Lean4.35.0-rc3, commit `470d5ce1400764999581fd26d5d72b00d990b0f4`.
Periodic immutable snapshot `fcd9dcda7f89` correctly rejected 24 unregistered
in-progress theorem roots; its actual audit log was read and is preserved.
All 35 new roots are now registered. No checker or quota guard was changed.
Full unchanged guarded audit passed at 2026-10-07T14:26:54.668308+00:00 with
578 sources / 5,326 roots. All 35 new roots use only accepted logical axioms.
Preservation comparison confirms all 5,291 preceding axiom sets and Lean
source bytes, prefix-preserving imports/Audit additions, exact seven new
sources, all current hashes/compiler pin and all 24 protected original inputs.
Only four cost rows append roots/remaining; all other 183 rows, statuses and
metadata are unchanged. Every prior Boolean remains unchanged, including
the four false retracted source flags and true matched-rich flag. Full
original checker, hard quotas, source-stability and inventory/ledger guards
passed. This comparison supplements the original checker. Independent immutable checkpoint passed; details below. Both paper flags false; Goal active.


Independent immutable checkpoint 20261007T142852Z-de716a2737d8, commit de716a2737d8881522a9ed144c6794583111d74b, passed at 2026-10-07T14:28:59.340254+00:00 with 578 sources / 5,326 roots, atomic capture and every full original checker constraint. All 35 new byte-footprint/current resize/reference roots are independently preserved. All 5,291 preceding axiom sets/source bytes, prior Booleans and four explicit source-flag retractions remain. The rejected in-progress unaudited snapshot remains preserved. Both paper flags false; Goal active. Trusted Stop captures final documentation.

The next stored-call/current receiver stage is recorded in
[PINNED_INTEGER_STORED_GRAPH_ADD_REVIEW.md](PINNED_INTEGER_STORED_GRAPH_ADD_REVIEW.md).
It derives the source outcome and current normal table/receiver invariant from
this actual packet. Actual hash-provider execution, physical dictionary/method
dispatch, global mapped clients and complete finite/GC packets remain open.
