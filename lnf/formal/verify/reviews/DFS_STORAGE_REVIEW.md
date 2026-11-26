# D3 ordinary fresh storage and timestamp Tree frames

Exact claim: `red:inline:dfs_d3`, still partial. The previous Goal turn passed
trusted Stop `20261008T000916Z-7ad3aa05bb7f`: 683 sources / 5,846 roots.
Current preservation baseline: `1d5cc8d646f6b17fb0bb2dd0000399455598fb51`.

## Finite gap and acceptance

The first-graph stack theorem needs current Tree children/parent reads to survive
literal timestamp writes. Child lists and interval cells are the SAME source
list type, so type discrimination alone cannot frame them. This batch proves
the finite ordinary allocation/storage dependency and its timestamp frame:
source fresh allocation constructs object roles, derives separation from the
SAME heap, carries current clock ownership through fresh list pointer stores,
and constructs current Tree read views on produced timestamp heaps. No correct
after-storage, unchanged heap, correct path or final adoption is an input.

Acceptance: exact complete constructor/storage/hybrid AST binding; universal
fresh allocation and reference-store proofs; concrete empty-clock construction
and fresh interval-store induction; literal timestamp and finite-sequence Tree
frames; unchanged full original audit and immutable checkpoint. Focused final
`LNF.Reducible.SourceDfsClockConstruction` observed terminal exit 0 under exact
Lean 4.35.0-rc3, compiler `470d5ce1400764999581fd26d5d72b00d990b0f4`.

| Module | Public roots | Exact finite result |
| --- | ---: | --- |
| SourceDfsStorageOwnership | 29 | Fresh object roles/liveness, old-object frames, separation, normal list/dictionary updates, fresh cell/pointer/contents construction |
| SourceDfsTimestampHeapFrame | 26 | Literal slot/reverse writes carry clock storage and frame every owned Tree object; finite sequence and constructed parent/ordered-child read views |
| SourceDfsClockConstruction | 8 | Fresh empty source clock dictionaries and fresh interval stores construct the clock storage representation without an initial ownership certificate |

All 63 public roots and three imports appended; old proof bytes retained.

## Source allocation and exact heap writes

`StorageOwners` is logical source provenance, not Python-accessible metadata.
A normal new list/dict/Tree storage object has a fresh identity relative to all
live objects. `allocateOwned` requires the chosen address to be absent and
constructs its object and role. Starting from no ownership certificates, finite
ordinary allocations/list mutations/dictionary writes derive storage liveness.
A fresh address cannot equal any older live owned address, so old objects and
roles are framed. Two different roles cannot share one address in the derived
ownership function. Neither empty list equality nor type alone is used to
assume disjointness; repeated stores for the SAME logical node may create fresh
versions. This is sequential normal source allocation, with allocation failure,
subclasses/callbacks and physical allocation costs outside the present theorem.

`OwnedArrayStoreRun` is exactly fresh list creation followed by the actual
dictionary reference assignment. Its proofs derive the new role, successful
stored reference and exact list contents; the dictionary cannot overwrite the
new list object by its actual object type. `sourceClockConstruction_storage`
starts with an arbitrary existing heap with NO ownership certificates, creates
the two actual-shaped empty dictionaries used by do_dfs, and inducts through
fresh interval list/reference stores. The current TimestampStorage is an output.
The same allocation/store operation covers [t,None] and [l,l+1] cells; a full
interleaved add_node_dfs method/history is not newly proved.

`arraySet` implements a checked in-range list slot store. `TimestampHeapRun`
reads the actual interval dictionary cell, writes that SAME cell's slot, then
writes the SAME reverse dictionary. The slot index/time/node are arbitrary,
which gives a stronger Tree frame; source entry/exit guards and increment order
are retained in the complete AST binding and earlier data-role semantics.
Fresh interval and reverse roles derive separation from ALL owned Tree roles:
attributes, successor/parent/optional-level dictionaries, all ordered child
lists and root_succ. Entire object equality frames dictionary domain/order and
list order as well as contents. Compatible shared references within a role
are not independently forbidden. Early-return proofs retain their stronger
arbitrary-compatible-alias frames without an ownership premise.

TimestampStorage is itself constructed on the produced heap and carried across
finite timestamp sequences. Current parent and child memories are reconstructed
on those SAME heaps from ordinary current owned Tree views. There is no given
correct post-parent or post-children representation. This closes the slot-write
frame dependency; it does not yet derive the FULL current Tree owned view from
constructor/reparent history or couple every private frame write to a shared
heap execution.

## Source binding and preserved controls

`source_dfs_storage_binding.py --check` observed exit 0. Exact complete AST
matches cover Tree.__init__, Tree.add_node, init_dfs, add_node_dfs, do_dfs and the
entire active insHybridDFS. The manifest lists every list/dict/list-copy creation
site, the literal fresh ci window, and entry/exit slot + reverse + increment
statements. It records which source sites introduce each logical storage role.
Original source hashes remain dfs.py
`46d6bb1f3fef0bac00701691f464bab92729156d3c08ca32b91e1d498f5c2f4c` and graph.py
`d619d7c2602c88341bcafcc5e6fd78ddb4f3cf53b4cc83448fb70bf2e732cebd`.
The binding is a reviewed explicit translation/provenance check, not a verified
Python parser/compiler or a claim of complete method refinement. No physical
allocator/ABI/GC/GIL/compiler extension was added. Early focused Lean failures
and successful fixes are retained verbatim in DFS_STORAGE_FAILURE_LOGS.json.

## Exact residuals and next finite job

Whole D3 remains partial. NEXT finite dependency: construct the actual Tree
constructor/current child ownership and child-parent view through SAME initial
remove/add calls, including optional level writes and all root boundaries.
Apply the newly proved timestamp frames to that constructed view and bind the
actual LCA heap seek. Then couple literal private stack/clock effects, use the
already derived earlier visits x/y to exclude graph-search x, and prove actual
clear/adopt operations preserve target y's parent and incoming lists. Finally
integrate complete normal suffix adoption/non-adoption classification with
already verified early-return whole-field frames before promoting D3.

Full interleaved constructor/restore history, post-jungle configuration,
termination/exceptions, snapshot caller binding, D1/D2 and physical cost remain
separate scopes. Both papers incomplete; Goal active, reducible first. All prior
proofs/counterexamples/retractions and original checks/resource caps retained.
Full audit, preservation comparison, queue refresh and checkpoint follow.


Full unchanged audit observed terminal exit 0 at 2026-10-08T00:26:57.470943+00:00:
**686 sources / 5,909 roots**, exact Lean 4.35.0-rc3. All 63 new roots use
accepted logical axioms. Preservation validator observed exit 0: all previous
Lean bytes and root axiom sets preserved; 37 protected inputs unchanged,
including all four earlier D3 binding scripts/manifests, original checker and
resource controls, papers, physical flags/retractions and counterexamples.
Only D3 appends roots/precise residual clauses; whole scope remains partial.
Both paper flags remain false and unfinished counts remain red55 / irred110.
All 187 queue rows refreshed from this audited ledger. Goal active, reducible
first. NEXT: actual Tree constructor/current child ownership and child-parent
consistency through SAME initial remove/add calls, then apply timestamp frames
and bind actual LCA/private writes, followed by visited-derived graph-search-x
exclusion and clear/adopt target/incoming-list preservation. Immutable checkpoint
follows; no assumed correct after-tree may replace this dependency.


Immutable checkpoint observed AFTER checkpoint-request terminal exit 0 and
actual local result.json read: `20261008T002806Z-22fc081c5ff9`, commit `22fc081c5ff947b4143dfb266817d6d69bdf7374`,
checked 2026-10-08T00:28:15.221792+00:00; **686 sources / 5,909 roots**, exact Lean
4.35.0-rc3. All original checker constraints passed; sources atomically committed.
Claims SHA-256: c8d51a224031d2c8351ab3457b8358e6df532c52d75f7966f2a20445ea4fda76.
Bundle SHA-256: 0167161c7da76510e13e309910264ac7000928e205aa2d342e952b0d7e4b59cf.
Artifacts SHA-256: 7bb978640962efc690cb9c9cce29675cac18ad601c82de6bd5b30081056b86c6.
D3 remains partial. Named finite dependency closed: ordinary fresh clock/list
storage and literal timestamp Tree-object frames, without post-storage premises.
NEXT: derive concrete Tree constructor/current child ownership and child-parent
consistency through SAME initial reparent calls; apply these frames, then bind
actual LCA/private heap writes and derive graph clear/adopt target preservation
from earlier visits. Whole constructor/history, mutable graph suffix integration
and final non-adoption classification remain; caller snapshot/restore follows
D3, then D1/D2 and repair/caller correctness. All existing proofs, counterexamples,
physical gaps/retractions and controls preserved. Both papers incomplete;
persistent Goal active, reducible first. All 187 queue rows refreshed from the
audited ledger and this checkpoint. Trusted Stop captures final documentation.
