# D3 source-created child registry, reparent and clock heap consistency

Exact claim: `red:inline:dfs_d3`, still partial. Previous Goal turn was verified
progress: trusted Stop `20261008T002934Z-241ccb418a92` passed 686 sources / 5,909
roots. Current batch preservation baseline `f2923371b95dc61b0b7bf60d34a3ab6d92e247a1`.

## Finite acceptance and clauses discharged

The missing heap clause was a supplied correct child view after source
reparenting. This batch constructs the child view from actual guarded Tree
operations on the SAME heaps as the earlier parent proofs, derives its ordinary
child/parent consistency and duplicate-free lists, constructs clock storage on
that heap, and carries the child view through literal timestamp sequences.
Source successor RHS/new-cell allocation also derives its current roles/types.
No correct after-child, after-clock, final adoption or unchanged heap is a premise.

Acceptance: actual complete constructor/Tree-write/hybrid AST binding; literal
append/first-erase/read/assignment proofs; both root branches and optional level
writes; universal child/parent and duplicate-free preservation; SAME produced
heap clock transport/timestamps; unchanged audit/preservation and checkpoint.
Final focused checks including SourceDfsTreeClockFrame and
SourceDfsChildConstruction observed terminal exit 0 under exact Lean 4.35.0-rc3,
compiler `470d5ce1400764999581fd26d5d72b00d990b0f4`.

| Module | Public roots | Exact finite clause |
| --- | ---: | --- |
| SourceDfsChildMemory | 21 | Explicit current dictionary typing/labels/pointers; constructed ordered child views under append/remove/other dictionary/root_succ/level writes; existing Tree view adapters |
| SourceDfsReparentChildren | 13 | Actual guarded remove/add child effects and source read decoding; every root branch; optional level suffix; SAME initial call composition |
| SourceDfsReparentConsistency | 12 | Child/parent and duplicate-free preservation for literal first-erase/append transforms; attached logical parent overwrite derived |
| SourceDfsTreeClockFrame | 16 | Tree writes frame every owned non-Tree object, construct clock storage on the produced heap, then literal timestamps preserve the constructed child view |
| SourceDfsChildConstruction | 14 | Actual root RHS/fresh cell-store registry, preservation through finite allocations/list/other-dict writes and current Tree child memory conversion |

All 76 roots and five imports appended. This is a closed finite bridge, not a
whole D3 ledger closure. D3's entire residual scope remains partial.

## Exact current representation and actual ordered mutations

The old TreeChildrenMemory only records successful cell reads; such reads can
also occur on a list. ChildMemory explicitly records the successor DICTIONARY
object type, injective ordinary integer node labels, actual Tree.succ pointer,
all cell reads/list contents, and current source allocation roles. Layout is
fixed ordinary pointer/label input. Each source mutation constructs its new
representation; none receives a correct output view.

Append modifies the selected list to old-values ++ [y]. Remove modifies it to
old-values.erase y, erasing the FIRST equal element exactly as Python. Other
child lists are framed by source-derived distinct child roles, not list value
inequality or an unexplained separation premise. Dictionary and Tree attribute
frames follow actual object type; a parent/level dictionary is distinct from
the successor dictionary by their current source roles. root_succ has its own
source-created role, distinct from every child list even if all are empty.

Actual Tree.remove_edge keeps its membership guard. The virtual branch changes
only root_succ if y is there; the real branch appends virtual children, erases
source children, then writes pred[y]=root. Actual Tree.add_edge keeps its
pred[y]==root guard; the virtual branch appends root_succ and returns, and the
real branch erases virtual children, appends source children and writes pred[y].
All pointers derive from actual field/dictionary reads. The AFTER child
representation and optional integer depth-write frames are conclusions.
Read-only validation contributes no heap write; success/termination or exact
depth is not assumed or newly proved.

EncodedChildConsistency and UniqueChildLists are ORDINARY CURRENT invariants.
Duplicate freedom is necessary to eliminate all target occurrences after a
first-erase. The proofs derive absence from parent consistency before appending,
use the actual erase membership theorem, and retain both virtual boundaries.
Initial remove/add produces consistent duplicate-free lists under the derived
single parent overwrite at target. No desired accepted jungle is supplied.
Existing earlier parent-heap results concern these SAME source heaps; a joint
encoded-child/parent decoder into the literal stack still needs binding.

## Clock transport and constructor provenance

ClockStorageFrame covers every owned non-Tree object, including interval and
reverse storage. It derives protected addresses from actual source role
separation and the exact append/remove/dictionary/level writes. Current
TimestampStorage is reconstructed on the attached heap, not postulated there.
Literal timestamp slot/reverse writes then frame the constructed child memory.
`reparentTimestamps_childMemory` composes the entire finite result, including
logical consistency, on the exact shared heaps produced by the source calls.

RootChildDictionaryRun models the actual RHS evaluation of {root:[]}: a
fresh empty list followed by a fresh dictionary containing that reference.
ChildCellRegistry derives dictionary/cell types and ownership from those actual
operations. Tree.add_node's fresh list/reference store preserves the registry;
finite list mutations, other dictionary writes and further fresh allocations
are covered. Starting from an unowned heap derives child roles without an
initial child-ownership certificate. A variant accepts ordinary liveness of
other already-created storage. Current actual field/pointer/content reads then
construct ChildMemory; source label/pointer and Tree instance ownership remain
ordinary current inputs.

This constructor proof is its successor RHS and cell registry, NOT complete
Tree instance allocation/attribute assignment, optional initializer loops,
all interleaved add_node_dfs/do_dfs/restore histories or complete caller fields.
Those exact clauses remain explicit. Generic registry transitions overapproximate
allowed finite effects; a full chronological caller method trace is not given
as already source-bound. No private record decoder, Python subclass/callback,
allocator/ABI/GC/GIL/compiler or physical cost result is newly claimed.

## Source binding, failures and exact residuals

source_dfs_child_binding.py --check passed. It rechecks the existing complete
constructor/storage and guarded Tree mutation AST products without modifying
them, then records exact source branches, ordinary inputs, kernel clauses and
limits in DFS_CHILD_SOURCE_BINDING.json. Source hashes remain dfs.py
`46d6bb1f3fef0bac00701691f464bab92729156d3c08ca32b91e1d498f5c2f4c` and graph.py
`d619d7c2602c88341bcafcc5e6fd78ddb4f3cf53b4cc83448fb70bf2e732cebd`.
Focused/provenance failures and fixes are retained in DFS_CHILD_FAILURE_LOGS.json.

NEXT finite D3 job: bind the actual LCA heap collect/seek and jointly decode
current parent/encoded ordered child reads into the reachable literal stack
prefix; the supplied correct after-child dependency is now removed. Bind actual
private frame/clock writes, then derive graph-search-x exclusion and preserve
parent y/incoming lists through actual clear/adopt calls using earlier visits.
Finally derive normal suffix adoption/non-adoption classification and integrate
whole-field early-return frames before promoting D3. Current field-owner/Tree
attribute initialization and full construction/restore history still require
source binding; do not replace them by an output certificate.

Full configuration, termination/exceptions, snapshot/restore, D1/D2 and
repair/caller correctness retain their separate scopes. Both papers incomplete;
Goal active, reducible first. No new physical runtime layer. Every earlier proof,
counterexample, flag/retraction and original checker/resource guard retained.
All 187 statuses may advance after WHOLE scopes are proved/reviewed; no permanent
freeze is imposed. Full audit, queue refresh and immutable checkpoint follow.


Full unchanged audit observed terminal exit 0 at 2026-10-08T01:03:13.771394+00:00:
**691 sources / 5,985 roots**, exact Lean 4.35.0-rc3. All 76 new roots use
accepted logical axioms. Preservation validator passed: every prior Lean byte
and root axiom set retained; 39 protected inputs unchanged, including all five
earlier D3 binding scripts/manifests, papers, original checks/resource guards
and physical flags/retractions/counterexamples. Only D3 appends progress roots
and exact residual clauses; entire row remains partial. Counts unchanged:
red55 / irred110 unfinished; both full-paper flags false. All 187 queue rows
refreshed from audited ledger. Goal active, reducible first. NEXT finite D3
job: actual LCA heap collect/seek and joint parent/encoded child decoder into
the reachable literal stack prefix, then private writes and visited-derived
graph clear/adopt target preservation. Keep full attribute/history bindings
and final non-adoption classification explicit. Immutable checkpoint follows.


Immutable checkpoint observed AFTER request terminal exit 0 and actual local
result.json read: `20261008T010837Z-924c5d2988d5`, commit `924c5d2988d5b351c924a2287ec11e22527fc8f9`,
checked 2026-10-08T01:08:46.069837+00:00; **691 sources / 5,985 roots**, exact Lean
4.35.0-rc3. All original checker constraints passed; sources atomically committed.
Claims SHA-256: 64205f0bc8fa9bda60616a198130b80725623f09f8e13439d81c3d0609539f94.
Bundle SHA-256: a2d0072557c6d275a2c4da5201a60683f1e85c4d78a576e4642185d5fe6114db.
Artifacts SHA-256: 5fa613c31c7469bdf93a00a3c702749024494c11137bdbbb300698c9adb7177b.
Named finite gap closed: source-created successor-cell registry and actual
ordered child/parent consistency through SAME guarded reparent/optional-depth
and timestamp heaps. Whole D3 remains partial. NEXT finite job: actual LCA
heap collect/seek and joint parent/encoded ordered child decoder into the
reachable literal stack prefix; then actual private frame/clock writes,
visited-derived graph-search-x exclusion and clear/adopt target/incoming-list
preservation, and normal suffix/non-adoption classification. Full Tree attribute
/current field-owner/enclosing construction and restore histories remain
explicit. Snapshot/restore follows D3, then D1/D2 and repair/caller correctness.
No correct after-view or unchanged result replaces any of those clauses.
All earlier proofs/counterexamples/physical gaps/retractions and original
controls preserved. Both papers incomplete; persistent Goal active, reducible
first. All 187 queue rows refreshed from the audited ledger and this checkpoint.
Trusted Stop captures final documentation for the next substantive Goal turn.
