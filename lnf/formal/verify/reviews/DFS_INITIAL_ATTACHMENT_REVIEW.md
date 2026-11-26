# D3 initial attachment: source write footprints produce the parent heap

Exact claim: `red:inline:dfs_d3`, still partial. The previous goal turn was
verified progress: trusted Stop `20261007T230427Z-791f917763f2` passed
675 sources / 5,769 roots. Local preservation comparison for this batch:
`c8b4281578e5ebc4cf87d8a6de8f92b00e7a2162`.

## Finite claim, acceptance and result

The prior initial-guard theorem took a represented heap of the computed
attached parent map as an input. This batch removes that gap: the SAME guarded
Tree remove/add write footprints now **construct** that representation and
derive the initial false graph-search guard on their produced heap. Current
ordinary parent/root/level representation and actual normal write traces are
inputs; no desired after parent, correct depth, validation output, final jungle,
path, adoption or unchanged state is an input.

Acceptance for this finite dependency: literal Tree guard/mutation/optional
write binding; generic kernel heap effects and datatype-derived frames; a
constructed attached parent memory; focused and unchanged full audits. The
focused final target `LNF.Reducible.SourceDfsInitialAttachment` exited 0 under
Lean 4.35.0-rc3, compiler `470d5ce1400764999581fd26d5d72b00d990b0f4`.
Full audit and immutable checkpoint follow this scope review.

| Module | Public roots | Exact finite result |
| --- | ---: | --- |
| SourceDfsHeapMutation | 15 | Constructed dictionary/list updates, key order, first-occurrence erase and datatype frames |
| SourceDfsTreeCore | 11 | Every normal literal add/remove core branch, with retained guards, derives its parent effect |
| SourceDfsTreeLevelFrame | 7 | Optional integer level writes cannot alias the nil-anchored parent dictionary |
| SourceDfsTreeWrites | 10 | Level typing is derived through the core and arbitrary finite depth write footprint |
| SourceDfsInitialAttachment | 4 | SAME remove/add footprints construct attached parent memory and false initial guard |

All 47 roots and five imports are registered by appending to the previous
audit/import files. Earlier Lean proof bytes and root axiom sets are preserved.

## Guards, heap effects and aliases

The source core semantics retains remove's membership guard, add's parent-to-
virtual-root guard, both virtual-root branches and the literal list/dictionary
mutations. List append constructs the appended array; remove fails if absent
and otherwise erases the first equal entry. A dictionary update preserves key
order for an existing key and appends a new key only when absent. Array updates
frame dictionaries and Tree attribute objects by their different object types;
no caller-supplied address separation is needed for those frames.

The virtual-root add case returns before a parent assignment, but its literal
guard already establishes `parent[y]=virtual_root=x`. The non-virtual case
derives the result from its actual parent dictionary write. Removal changes
only y's parent entry, or none in the virtual case. Composing the two source
write footprints overwrites the target with x and frames every other parent
entry, using ONE actual chronological sequence of heaps.

The optional Tree depth code writes integers through `self.level`; validation
does not write backend fields. The parent dictionary's virtual-root entry is
Python None, while a represented ordinary level dictionary has no None payload.
This derives that the level dictionary cannot alias the parent dictionary.
Arbitrary finite integer level writes then preserve the actual parent entries,
and the core's list/parent writes preserve level typing. A current datatype
input is not an assumed desired after representation: typing after each core
and depth write is proved. No correct depth or successful validator conclusion
is supplied.

`TreeLevelWriteRun` deliberately proves a stronger write-footprint frame for
ANY finite sequence of integer level stores. Actual optional guards select a
subset of those writes; readonly validation and fresh private local worklist
operations add no backend field write. This is a relevant-field footprint
refinement, not a complete evaluator/termination/exception theorem for Tree
methods. The source AST check retains their full bodies and guards. Normal
source traces are the inputs to a partial-correctness effect theorem; an
unchanged result or target representation is never a run-constructor premise.

The resulting `TreeParentMemory` is of the computed `attachedSourceParent`,
not an assumed valid final Jungle. Old intervals are used only for the already
proved strict rank and LCA seek ancestor fact, giving the literal initial
`isAncestor(r,y)` false result on the SAME produced heap. Complete actual
heap binding of the LCA collection/seek and the full hybrid remain open.

## Exact source binding

`source_dfs_tree_writes_binding.py --check` passed. It compares complete AST
templates for actual `Tree.add_edge`, `remove_edge`, `redepthSubTree` and
`checkTreeValid`, every optional guard and the caller's initial remove/add.
It enumerates all existing dictionary field stores: core stores touch `pred`
and `level`, depth recursion touches only `level`, and validation has none.
Template bodies, source lines and complete hashes are recorded in
`DFS_TREE_WRITES_SOURCE_BINDING.json`. Both earlier D3 source checks also
passed unchanged.

- `dfs.py`: `46d6bb1f3fef0bac00701691f464bab92729156d3c08ca32b91e1d498f5c2f4c`
- `graph.py`: `d619d7c2602c88341bcafcc5e6fd78ddb4f3cf53b4cc83448fb70bf2e732cebd`

Scope is the paper's ordinary sequential dictionary/list operations, integer
labels and graph.Tree instance. Read caching applies to ordinary dictionary
fields and unchanged Tree attributes; arbitrary subclasses/descriptors/key
callbacks and physical runtime refinement are not newly asserted. Existing
physical proofs and honest remaining flags/gaps remain preserved and parked.

An initial binding template incorrectly nested validation's `visit.extend`
inside its child loop. The exact AST guard rejected it. The template was fixed
to the actual source (outside that loop), and all complete templates then
passed; no source or guard was changed. Resolved Lean and binding failures are
retained in `DFS_INITIAL_ATTACHMENT_FAILURE_LOGS.json`.

## Whole-claim residuals and next finite target

Whole D3 remains partial. Next bind actual LCA heap seek and mutable hybrid
stack/current child snapshots to the first-graph path; derive earlier visited
x/y; then derive the target-parent and incoming-list frame through graph-search
clear/adopt operations and visited filters. Ordinary concrete child-list and
interval storage/ownership conditions must be stated and source-bound; no
correct path or snapshot/after-state certificate is allowed. The earlier
early-return frames already cover every compatible alias without separation.
Do not present the new parent footprint as a full unchanged backend result.

Only after combining final normal suffix adoption with those guard frames and
reviewing every exact clause may D3 advance to verified. Then snapshot/restore,
D1/D2 and repair/caller correctness remain the scheduled targets. Total normal
method/function return, exception rollback, full constructor/history and
physical refinement retain their separate exact scopes. All prior proofs,
counterexamples, source flag retractions, manuscripts and original checker/
resource controls are preserved. Both papers incomplete; Goal active,
reducible first. Refresh the full 187-row queue from the new audited ledger.


Full original audit observed terminal exit 0 at 2026-10-07T23:29:04.264956+00:00:
**680 sources / 5,816 roots**, exact Lean 4.35.0-rc3. All 47 new roots use
accepted logical axioms. Preservation validation passed: every prior Lean byte,
root axiom set and all 33 protected inputs preserved,
including both earlier D3 binding scripts/manifests, original checker/resource
controls, manuscripts, counterexamples and physical flags/retractions. Only D3
appends roots and exact remaining scope; no whole-row promotion is asserted.
The 187-row queue is refreshed from the audited ledger. Both paper flags false;
Goal active. The prior attached parent-memory input is now constructed from
source writes; NEXT is actual LCA heap seek and mutable-stack/current-snapshot
binding, then visited-derived target/incoming-list preservation. Complete
method/function totality, exception restoration, ownership/history and physical
refinement remain scoped separately. Immutable checkpoint requested next.


Immutable checkpoint observed after request terminal exit 0 and actual local
result.json read: `20261007T233122Z-0a008fb2ece2`, commit `0a008fb2ece2e7404e66baa0f72c8fc6c875f88b`,
checked 2026-10-07T23:31:31.672838+00:00; **680 sources / 5,816 roots**, exact Lean
4.35.0-rc3. Sources atomically committed; full original checker constraints passed.
Claims SHA-256: 8f244daad2765cc74d50b44c253d3b1810b1d7e8fab50a5facf7df7207fd7314.
Bundle SHA-256: 23d6bac06526494cc84e766cb45a20b4664aee50926821e66d16ba78cb7cb1da.
Artifacts SHA-256: 70c92bbb0b0beff1a217b691bab03ed8c4f428f097290bfaf1ba75476279a91d.
Both paper flags false; Goal active. D3 still partial. Its formerly assumed
attached-memory input is now constructed from source write footprints; no whole
suffix adoption or whole D3 completion is asserted. NEXT: actual LCA heap seek,
mutable-stack/child-snapshot binding and source-owned child/interval array roles,
then visited-derived target-parent/incoming-list preservation. Early-return
frames already cover arbitrary compatible aliases. Do not assume child/interval
storage disjointness without ordinary source representation and fresh-allocation
binding; any such bridge is a finite source semantic dependency, not permission
for physical allocator/ABI/GC/compiler expansion. All prior proofs/counterexamples
and original controls preserved. Queue refreshed from audited ledger and this
checkpoint. Trusted Stop captures final documentation before the next Goal turn.
