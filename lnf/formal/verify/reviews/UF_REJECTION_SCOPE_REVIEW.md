# UF rejection: exact scope, refutation and prepared correction

## Claim, finite gap and acceptance

Immediate claim: `red:inline:snapshot_binding`. The finite blocker is the
UFHybridLNF insertion docstring's exact pre-call DFS/loop rollback promise,
specifically its fallback ValueError branch. Acceptance for this batch: preserve
and replay the supplied source witness in the capped tree, compute a kernel
counterexample from the source value transitions and a constructed prefix,
prepare a separately bound general rollback correction, preserve all old
inputs/proofs/guards, run the original full audit, refresh all187 queue rows and
checkpoint. This does not close the whole ledger scope.

## Paper and caller classification

* Main paper lines302–318 promises exact jungle rollback by the artifact
  callers in both directions. The broad ledger row also demands every concrete
  mutated DFS/graph field and excludes probe/apply idempotence.
* The original UF companion's `insert_edge` explicitly promises pre-call graph,
  DFS and loop values, including auto-registration. Its direct rejection calls
  `_restore_dfs`; its fallback rejection instead withdraws and `_rebuild`s.
  That rebuild replaces DFS references before the sweep can raise. Therefore a
  second consistent rebuild cannot be treated as restoration of the old DFS.
* The main maintained algorithm uses uncompressed header chains (paper
  lines2077–2087). The union-find insertion-only bound is a conjecture for a
  variant (lines2453–2455). The UF companion is not silently identified with
  that main dynamic algorithm. Its own rejection promise is false; the ledger's
  artifact-wide scope must account explicitly for this companion. The main
  paper and its existing proofs are not retracted by this classification.
* D3 is the actual `dfs.py` non-adopting insertion / non-tree deletion clause.
  Here old post(3)=6 < pre(5)=9, so this insertion can adopt. The UF caller's
  later rejection/rebuild does not refute D3's guarded branches.
* `red:inline:fallback_switch` is the paper's switch to a general irreducible
  representation. It is distinct from UFHybridLNF's recomputation fallback.
* UF deletion always rebuilds, has no False rejection path and requires that the
  caller already withdrew the edge. Do not invent a symmetric UF rollback
  claim for it. Main LNF insertion/deletion caller binding remains required.

## Computed kernel counterexample

`SourceUfRejectionWitness.lean` builds the root1 constructor, registers4,2,3,5,
and runs (1,4),(4,2),(2,3),(1,5),(5,2),(1,2), checking each acceptance. It then
executes (3,5), the fallback candidate DFS and sweep escape, withdrawal and the
second DFS/sweep. The failed full sweep result and returned False are computed;
no observed old/after state, accepted oracle or rollback equality is a premise.
Work/last_size and factor1000000 guards are tracked so no forced-budget rebuild
is silently omitted on the constructed prefix.

The kernel derives old parent2=4, rejected parent2=1, restored graph values,
unchanged root-list values and changed ordered children/intervals/reverse.
`rejection_rollback_claim_false` refutes the universal value rollback assertion
for these source paths. Twelve theorems/59 audited declarations support this
finite source-bound refutation; declaration count is not paper closure.

Exact domain: ordinary complete dictionaries on this integer-labelled fixture,
default root-zero Tree with depth/validation disabled; one explicit ascending
native set enumeration; singleton-root find where both compression loops skip;
empty graph-search clear rows. Other dispatch branches, nonroot find and
nonempty mutable-list clearing are excluded by no normal result, rather than
replaced by an oracle or accepted state. Fuel exhaustion also yields no normal
result. The maps are a value projection with defaults outside this complete
fixture domain; they are not a total Python subscript/error model. Native
set order is a chosen permitted enumeration, not a universal order theorem.

The binding freezes whole original source bytes and complete relevant ASTs,
records exact line scopes and the reviewed value mapping, and checks all80
preceding bindings. This source-to-value review is not a kernel proof of a
physical Python interpreter. Heap ownership/identity, general callback and
caller domains, allocator/runtime behavior and unrestricted termination retain
honest separate gaps. The kernel theorem is stronger than a recorded-output
inequality and narrower than full universal native caller correctness.

## Actual finite replay

The exact supplied script runs under the existing cgroup and a lowered256MiB
address-space cap. The pack omits optional cfg.py, used only by standalone DFS
examples; an import-only placeholder supplies no cfg API. The first import
failure and original supplied Python3.14 evidence are retained. Python3.9
replay terminal0 matches the supplied prefix/before/after/differences and all
three frozen source hashes. It returnsFalse, preserves graph values and changes
parent2 4→1, children, intervals and reverse. These are finite source observations,
separate from the kernel proof and not universal validation.

## Minimal general correction prepared, original unchanged

`corrected/uf_rejection_v1/lnf_inc_unionfind.py` and `rollback.patch` are a
separate prepared edition. CORRECTIONS.json records original/current hashes,
status prepared_unapplied, failure, replacement, scope and actual kernel roots.
The original live UF, DFS, graph, manuscript, old correction and frozen bindings
remain unchanged.

The replacement captures BEFORE auto-registration. It retains old DFS objects,
child/time row references and values, old UF forest/items/links/ranks, loop
parent/type/count objects and values, and work/last_size. A shared rejection
routine preserves original edge memberships, deletes only freshly registered
graph keys, restores saved DFS/row/UF references and contents, then counts and
returnsFalse or raises. The fallback handler now calls that routine; its second
rebuild is removed. Direct rejection uses the same path, including restoration
of path compression caused by a dry-run find. Fresh self-registration is
uniquely enumerated. Diagnostic operation/rejection counters remain counters;
they are not part of the graph/DFS/loop semantic rollback promise.

Eight finite checks pass: both modes of the supplied fallback rejection, both
modes of direct rejection with old/fresh source, helper restoration after actual
old-UF path compression/rank changes and replaced live references, and fresh
self insertion. Checks compare ordered contents, scheduler fields and saved
object/row/item identities. They are not a universal correction proof.

General kernel/native capture/restore binding is pending. Allocator/dictionary
capacity bits are not claimed restored by clear/update. The O(n) extra UF/row
capture and removed rejected rebuild require an explicit cost review before
any cost claim can be advanced. Existing unconditional “bit-for-bit” wording
and budget/fast-path cost promises are not newly certified by this preparation.
No fixed branch is silently installed under old source hashes.

## Whole D3 review and shortest snapshot dependency path

The [all17-field review](ROOT_LIST_LABELS_REVIEW.md) remains valid and partial.
Actual constructor/reference/owner/optional-field, parent/Tree/ordered/LCA,
vc-subset/control, separate root-list capture/restore and iterator results are
preserved. Six-field restoration under ordinary saved-content/key/depth domains
is reusable; it does not imply an arbitrary rebuild retains old saved targets.

| Immediate dependency | Finite acceptance | Residual kept separate |
| --- | --- | --- |
| UF prepared capture/restore | Derive BEFORE saved references/data and exact restored DFS/UF links/ranks/loop/scheduler fields on both direct and fallback rejection; no desired AFTER certificate | General physical bits, allocation/error/termination |
| Graph rollback and fresh nodes | Bind original candidate membership, fresh keys and actual candidate-only writes; restore without calling remove_node after pre-registration capture | Unsupported lifecycle/invalid label/native error domains |
| Main snapshot callers | Specialize actual capture, probe, normal/rejected/raise paths and paired graph restoration; cover insertion/deletion/fresh cases without idempotence | Accepted joint repair/caller correctness |
| Remaining whole D3 domain | Legal constructor/update/restore history and complete17 current fields; interleaved child/root/cursor/reverse/control/clock/Jungle correspondence | D1/D2 region/configuration and totality |

For the17 fields, childField/parentField/parentTyped/levelTyped/reverseTyped/
rootRead source effects are already derived in stated domains; childCells,
childValues, parentReads, consistent/unique/rootNil, intervalCells/intervalValues,
reverseRead, nilOnlyRoot and bindings retain their exact legal-history,
interleaved phase and semantic Jungle consequences. Separate root_succ never
becomes succ[virtual_root]. A normal run does not prove legal-history
initialization, existence/termination, enumeration order or an accepted oracle.

The immediate next finite target is source binding of the prepared UF
pre-registration capture and shared restore, beginning with the old target
references and UF find links/ranks. Reuse existing actual six-field restore
proofs; add only the necessary missing UF/row/reference effects. Then graph
fresh-key rollback and main caller snapshot coverage. D1/D2, exact
configuration, joint repair/caller correctness, totality and physical tasks
remain explicitly separate. No additional CPython/ABI/GC/GIL/compiler layer.

## Preserved scopes and completion gates

All187 ledger scopes remain; only snapshot proof roots and remaining text
advance in this batch. Whole snapshot and D3 status/review remain partial, and
may advance only after the entire scope is proved and reviewed. Previous
selector/first-shortcut/repair-alone/raw-bound/repeated-body counterexamples,
corrections, retractions, native/alias/cost/cache/evidence/irreducible gaps,
supplementary successes and failures, original checker/toolchain/resource limits
are retained. Both papers remain incomplete; the full-paper Goal stays active,
reducible first. Full audit/checkpoint observations are recorded after success.


2026-10-09 red:inline:snapshot_binding UF rejection batch: original capped replay terminal0 reproduces False/graph values restored but parent2 4->1 with changed Tree children/intervals/reverse; supplied Python3.14/prior3.9/raw probe/import-only cfg and failed/success logs retained. Exact paper/caller review in UF_REJECTION_SCOPE_REVIEW.md distinguishes UF companion promise from main noncompressed dynamic algorithm, D3 guarded clauses and irreducible fallback_switch. SourceUfRejectionWitness constructs constructor/registrations/six accepted edges and factor1000000 budget guards, computes candidate DFS/sweep escape, graph withdrawal and second DFS/sweep without recorded old/after/False/oracle premise. Twelve kernel theorems/59 declarations refute universal rollback in these normal source value paths; complete dictionaries, explicit native enumeration, singleton find and empty graph-search clearing are finite domains, with native/physical/general caller refinement still open. Separate uf_rejection_v1 plus patch and CORRECTIONS prepared_revisions retain original edition/hashes; shared pre-registration snapshot and both reject routes restore old DFS/row/UF refs, UF links/ranks/loop/scheduler values and original graph memberships/fresh keys. Eight finite correction checks passed, not universal source/kernel proof. Original full audit terminal0:1054 sources/8588 roots, exact Lean4.35.0-rc3 commit470d5ce;80 preceding bindings preserved. Streaming strict preservation terminal0 under SAME lowered256MiB cap after one retained JSON MemoryError: all1053 old Lean sources/8529 roots+axioms,334 frozen controller inputs, original algorithms/papers/bindings/corrections/supplementary successes/failures preserved. Only partial snapshot roots/remaining advanced; all187 scopes/whole statuses retained, both paper flagsFalse, Goal active/reducible first. Next finite target: prepared capture old targets/rows and actual UF find link/rank restoration, then graph/fresh keys/main caller binding; existing17-field D3 legal-history/interleaved/Jungle/normal/error/termination/control/cursor/reverse gaps, D1/D2/configuration/repair/caller/physical/cost/evidence/irreducible scopes separate and preserved. No new runtime/checker/limit/daemon layer. Immutable checkpoint request follows.


## Planned finite lemmas and paper domain boundary

These are planned declarations, not claimed proofs:

| Planned lemma | Ordinary BEFORE inputs and source bridge | Acceptance |
| --- | --- | --- |
| sourceUfInsertionCapture_oldTargets | Default current DFS field/dictionary/row reads, UF forest/item reads and scheduler scalars; actual capture occurs before add_node | Derive saved target/row/item references and copied values from actual reads; no desired saved/after object certificate |
| sourceUfInsertionRestore_savedRows | Source-generated saved child/time rows and old target refs, ordinary native dictionary key completeness/uniqueness; actual rebind, slice, clear/update | Reuse actual six-field restore proofs, derive restoration on old rows including both value and alias projections |
| sourceUfInsertionRestore_unionFindLinks | Captured old forest/item/value/parent/rank reads; actual find compression/makeSet/probe and literal restore writes | Restore old forest key order/items and each original parent/rank; do not assume dry-run reads are mutation-free |
| sourceUfRejectedInsertion_graphAndFreshKeys | Old candidate memberships, exact registration key list and graph-read/write footprint | Actual reject removes only inserted membership and fresh keys; old graph objects/other memberships retained without AFTER equality premise |
| sourceUfRejectedInsertion_snapshotValues | Previous source-derived captures/effects, literal shared reject and fallback catch, both error modes | Derive graph/DFS/UF/loop/scheduler rollback and False or ValueError; general corrected caller theorem and exact review before promotion |

The paper's D3 domain is fixed-vertex edge updates with ordinary BEFORE
graph/Jungle and current representation inputs. Full arbitrary node-add/remove
APIs or unrelated optional Tree modes are not made new D3 completion gates.
Constructor specialization and actual edge-update/caller restoration bridges
remain necessary; previously proved optional lifecycle/mode roots are retained.
UF fresh-node cleanup is necessary for the UF caller's own explicit
auto-registration promise and is kept separate from the paper's fixed-vertex
D3 scope. No desired AFTER memory, invariant or oracle certificate is allowed.


Observed independent immutable checkpoint 20261009T135242Z-ac82642a5aa6 (ac82642a5aa6b798842cb1cf92bd74a3a348b43c), checked 2026-10-09T13:52:53.046507+00:00:1054 sources/8588 roots; result.ok=true, atomic commit and every original checker constraint passed. Sequential comparison matches ALL1054 current Lean sources, claims, CORRECTIONS record, versioned binding and prepared source. Original source-value rejection promise refuted on computed reachable finite paths; physical/native interpreter refinement remains separate. Original UF/DFS/graph/papers/proofs preserved; correction prepared/unapplied, eight finite tests are not a general proof. All187 scopes, both incomplete paper flags and active reducible-first Goal retained. Next finite capture/restore/UF links-ranks/graph-fresh-key/shared reject/main caller proof and exact fixed-vertex D3 boundaries recorded in UF_REJECTION_SCOPE_REVIEW.md. Initial exporter log-extension rejection and immutable thread-creation failure retained; retry used identical guarded audit without waiting client, no daemon/check/limit/thread-policy change.


## General UF saved-link dependency (focused build; controller audit pending)

General UF saved-link clause CLOSED in normal source domain: SourceUfLinkCapture/Restore/RestoreBinding/OperationsRestore derive native capture, original item/parent/rank, complete old forest coverage and once-per-key under BEFORE native completeness/Nodup. Actual saved arrays survive arbitrary finite actual path-compressing finds and ordered unions including rank increments. Actual restore row reads bind saved values and derive every original forest item parent/rank equality; duplicate item aliases permitted with derived consistency. No unchanged after-state or restored-output certificate. UF_LINKS_SOURCE_BINDING.json preserves previous witness/prepared source edition and binds exact helper ASTs plus new modules. Focused build passed; full controller audit pending. Next sourceUfInsertionCapture_oldTargets: literal full17 snapshot BEFORE registration, derive old DFS/row/UF/loop targets and data from ordinary BEFORE reads and existing capture frames. Residual original forest identity/key order, makeSet/new-key cleanup, saved old DFS row aliases, loop/scheduler/graph/shared rejection and caller both modes; whole D3/snapshot, D1/D2, totality/native/physical/cost remain partial. Original scopes/statuses and corrections preserved.


## Literal17 capture and original targets (focused; audit pending)

Literal prepared insertion capture old-target/full UF-link dependency CLOSED: SourceUfInsertionCapture evaluates all17 slots before registration using existing actual snapshot/shallow/list/link capture operations; derives original DFS/child/UF/loop/scheduler targets from ordinary BEFORE object/field reads, returned17 array and every-old-object frame. SourceUfInsertionLinks derives saved list/rows and original UF item/parent/rank/forest/native key data through the complete capture; finite actual find/ordered-union followed by actual saved-row restore restores every original forest item parent/rank. BEFORE complete forest enumeration and existing original items are explicit; no saved-output/desired AFTER/unchanged state certificate. Both changed targets passed focused Lean4.35.0-rc3; full controller audit pending. UF_INSERTION_SOURCE_BINDING.json extends all prior frozen bindings without changing prepared/original editions. NEXT sourceUfInsertionCapture_savedValues: ordinary BEFORE DFS payload and child/interval/forest/loop dictionary/count list data + actual17 capture -> all saved payloads; compose existing capture contents and frames. Remaining literal old-row/forest/loop/scheduler restore, graph/fresh keys, actual caller/shared rejection both modes; whole D3/snapshot, D1/D2, totality/physical/native/cost remain partial. Prior full audit failure was stale REDUCIBLE_LEDGER.md; render current ledger without changing gates.


## All non-link saved payloads (focused; audit pending)

All non-link saved payloads of literal prepared17 capture CLOSED: sourceUfInsertionCapture_savedValues derives full six-field DFS contents/tuple, shallow child/interval original row-reference dictionaries, original forest/item dictionary, loop parent/type dictionaries and count list from ordinary BEFORE UfInsertionPayloadReads. Existing snapshot data and native key completeness/Nodup remain explicit; exact absence/key order retained. SAME actual source operations and prefix/suffix existing-object frames, no desired saved/AFTER certificate. UF_INSERTION_VALUES_SOURCE_BINDING.json preserves prior bindings/original/prepared editions. Focused Lean4.35.0-rc3 build passed; controller full audit pending. NEXT sourceUfSavedRowsRestore_values: source-generated shallow old-row refs + saved deep row values, ordinary BEFORE compatible alias data and literal items()/subscript/slice fold -> every original row has saved values; derive consistency/coverage from capture and preserve saved rows. Then full forest/loop/scheduler/graph/fresh-key/shared reject/caller composition. Whole snapshot/D3 remains partial; exact scopes, D1/D2, accepted repair, totality/native/physical/cost gates retained.


## Original mutable row restore fold (focused; domain binding pending)

Literal saved old-row restore fold/coverage CLOSED in explicit native saved-data domain: sourceUfSavedRowsRestore_originalValues restores every labelled original row object to its original BEFORE array, permitting repeated aliases with consistency derived from original reads. sourceUfSavedRowsRestore_allEntries derives coverage of EVERY old-row dictionary entry using actual finite native key order/completeness, old dictionary frames, target/source subscript reads and literal slice writes. Saved source arrays require ordinary saved contents and explicit target/source separation; capture-derived separation/domain and complete registration/probe protection remain OPEN, not assumed as correct AFTER certificates. UF_SAVED_ROWS_SOURCE_BINDING.json preserves all original/prepared editions and previous bindings. Focused Lean4.35.0-rc3 passed after two retained tactic failures; controller audit pending. NEXT sourceUfCapture_savedRowsDomain: actual capture and ordinary BEFORE list-valued dictionaries -> original row reads, saved copied source values, native key coverage and old-row/fresh-copy separation. Use actual fresh allocation and existing-object frames; then bind entire literal restore and caller. Whole D3/snapshot remains partial; forest/order/loop/scheduler/graph/fresh-key/shared rejection/caller, D1/D2, accepted repair, totality/native/physical/cost retained.


## Capture-derived old-row domains

Capture-derived saved-row domain: sourceUfCapture_savedRowsDomain derives original row reads, saved copied-source values and old-row/copy separation for child and interval rows from ordinary BEFORE payload reads, the actual complete 17-slot capture and actual native dictionary selections. Freshness follows actual list-copy allocation/write induction and existing-object frames; no correct AFTER state is assumed. UF_CAPTURED_ROWS_SOURCE_BINDING.json preserves previous source bindings. Both changed targets passed focused Lean4.35.0-rc3. NEXT sourceUfInsertionRestore_oldRows: compose capture-derived domains with literal restore tuple unpack/rebind/slice/clear-update to recover original child/interval row values, references and native key order. Complete saved-data protection through registration/probe, full helper/caller/graph/forest/loop/scheduler, whole D3/domain review, D1/D2/accepted repair, totality/native/physical/cost remain OPEN. Correction prepared/unapplied; whole D3 and snapshot_binding remain partial pending full-scope proof and review.


## Literal old-row restore blocks

Literal old-row blocks now bound: sourceUfInsertionRestore_oldRows composes actual items/subscript/slice with dictionary clear/update, restoring old row contents and saved dictionary references/native key order, including repeated aliases and all original keys. sourceUfInsertionRestore_capturedChildRows and sourceUfInsertionRestore_capturedIntervalRows derive row domains from ordinary BEFORE payload and actual17 capture. Entry saved-object protection, target dictionary type and target/saved dictionary separation remain explicit input obligations; no correct AFTER certificate. UF_OLD_ROWS_SOURCE_BINDING.json matches both exact prepared source blocks and preserves prior bindings. Focused Lean4.35.0-rc3 passed. NEXT sourceUfInsertionRestore_rowEntryFrames: actual probe and literal restore prefix derive saved dictionary/array protection, live target type and dictionary separation at each old-row block. Tuple/rebind/interleaved phases, entire17 helper/caller/forest/loop/scheduler/graph/fresh keys/shared rejection, wholeD3/domain review, D1/D2/accepted repair, totality/native/physical/cost remain OPEN. Correction prepared/unapplied; whole rows partial.


## UF-operation old-row entry frames

UF-operation row-entry dependency discharged: actual shallow allocations in17 capture derive old-target/saved-dictionary separation; actual find compression/ordered-union preserves all native dictionary and copied row array contents. sourceUfInsertionRestore_rowEntryFrames and sourceUfCapture_operations_restoreChildRows/restoreIntervalRows compose actual capture, arbitrary finite actual UF operations and literal row/slice/clear-update blocks, recovering original row contents, references and native key order without protection/type/separation or correct AFTER certificates supplied by the caller. Ordinary BEFORE payload, actual saved row selection and key completeness remain representation inputs. This discharges ONLY the UF-operation probe subphase, not registration/DFS mutation/rebuild or intervening restore statements. UF_ROW_ENTRY_SOURCE_BINDING.json preserves prior bindings and original/prepared editions. Both changed Lean4.35.0-rc3 targets passed. NEXT sourceUfInsertionRestore_prefixRowsFrame: literal17/six tuple unpack and h DFS-reference rebind derive actual old references and preserve saved rows; compose pred/root/optional-level restore between child and interval blocks. Full probe/helper/caller/graph/fresh keys/forest/loop/scheduler, wholeD3/domain review, D1/D2/accepted repair/totality/native/physical/cost OPEN; whole rows partial and correction prepared/unapplied.


## Literal tuple/DFS-reference restore prefix

Literal restore prefix discharged: SourceUfTupleUnpackRun reads current array values and checks actual arity; sourceUfCapture_operations_unpack derives complete17/six local lists from actual capture and finite actual UF operations. SourceUfInsertionRestorePrefixRun selects actual tuple locals and performs the three literal DFS-reference assignments. sourceUfInsertionRestore_prefixOldReferences recovers original DFS references; sourceUfInsertionRestore_prefixRowsFrame preserves saved child dictionary/arrays and old target type through the prefix. No correct AFTER or unchanged probe premise. UF_RESTORE_PREFIX_SOURCE_BINDING.json matches the exact prepared unpack/rebind source prefix and preserves prior editions/bindings. Focused Lean4.35.0-rc3 passed after retained equality/identifier fixes. NEXT sourceUfInsertionRestore_interleavedRowsFrame: compose child row block, native pred clear/update, roots slice and optional-level restore; derive interval saved input protection and original child rows retained before interval block. Registration/DFS/rebuild probe, entire17 helper/caller/graph/fresh keys/forest/loop/scheduler, wholeD3/domain review, D1/D2/repair/totality/native/physical/cost remain OPEN. Whole rows partial; correction prepared/unapplied.


## Literal pred/root/optional-level interleave

Interleaved old-row frame discharged: SourceUfDfsInterleaveRun models the literal pred clear/update, root slice and optional-level restore. sourceUfInsertionRestore_interleavedRowsFrame derives preserved restored child arrays and saved interval dictionary/arrays. Actual TreeFieldRegistry field reads identify nonprivate mutation owners and derive root/child separation from ordinary owner roles; no desired AFTER state is assumed. Entry child contents/owners and saved private30/private34 ownership remain representation inputs requiring capture/prefix/child composition. UF_RESTORE_INTERLEAVE_SOURCE_BINDING.json matches the exact prepared source block and preserves prior source editions/bindings. Focused Lean4.35.0-rc3 passed after retained placeholder/dependent-case failures; optional-level elimination factored through a free source parameter. NEXT sourceUfInsertionRestore_twoRows: compose actual prefix and child block with interleave and interval block; derive saved ownership and current registry inputs from capture/native owner frames. Full registration/DFS/rebuild probe, entire17 helper/caller/graph/fresh keys/forest/loop/scheduler, wholeD3/domain review, D1/D2/accepted repair/totality/native/physical/cost remain OPEN. Whole rows partial; correction prepared/unapplied.


## Actual capture-derived saved ownership

Capture-derived saved ownership discharged: sourceUfLinkCaptureLoop_history and sourceUfLinksCapture_history embed actual UF tuple allocation and append in existing maintained histories. sourceUfInsertionCapture_history composes all seventeen-field capture operations. sourceUfInsertionCapture_savedMemory derives SnapshotSavedMemory and both old-row dictionary private30 owners from ordinary BEFORE MaintainedBackendStorage and actual capture. These saved owners are no longer supplied as capture outcomes. UF_CAPTURE_SAVED_MEMORY_SOURCE_BINDING.json preserves preceding bindings and prepared source. Focused Lean4.35.0-rc3 passed after retained intermediate-heap elaboration failure. NEXT sourceUfInsertionRestore_twoRows: transport this memory through actual native owner frames, prefix and child block, then interleave and interval block. Current registry and intermediate restored row conditions must be derived. Entire17 helper/caller/graph/fresh keys/forest/loop/scheduler, registration/DFS/rebuild probe, wholeD3/domain, D1/D2/accepted repair/totality/native/physical/cost remain OPEN. Whole rows partial; correction prepared/unapplied.


## Actual UF and prefix entry representation

UF/prefix entry representation discharged: sourceUfCapture_operations_prefix_entryMemory derives current TreeFieldRegistry, complete UfInsertionSavedMemory and owner equality from ordinary BEFORE MaintainedBackendStorage plus actual capture, UF operations and restore prefix. Derived SourceUfScalarWrites histories enumerate actual parent/rank/dfs_tree/dfs_int/dfs_revint attribute writes. Pointer field registry is preserved even if a write receiver aliases the tree; typed dictionary/array exclusion preserves saved containers. UF_RESTORE_ENTRY_MEMORY_SOURCE_BINDING.json preserves prior bindings and prepared source. Focused Lean4.35.0-rc3 passed after retained Ne.symm and OwnedHeap transport elaboration failures; harmless unused-simp warnings retained. NEXT sourceUfInsertionRestore_twoRows: derive old child row receiver owners through capture/UF/prefix, frame saved interval inputs through actual child slice loop and dictionary clear/update, transport registry and memory, apply interleave, then interval block and final child frame. Full registration/DFS/rebuild probe, entire17 helper/caller/graph/fresh keys/forest/loop/scheduler, wholeD3/domain, D1/D2/accepted repair/totality/native/physical/cost remain OPEN; whole rows partial and correction prepared/unapplied.


## Actual child restore entry memory

Child restore entry memory discharged: sourceUfCapture_childRowOwners derives captured old receiver childList roles from ordinary BEFORE ChildCellRegistry and actual captured subscript selections. sourceUfSavedRowsRestoreLoop_privateFrame inducts over actual slice steps; sourceUfOldRowsRestore_entryFrame combines those steps with literal child dictionary clear/update. sourceUfCapture_prefix_restoreChild_entryMemory derives current TreeFieldRegistry, complete saved memory, captured owner equality and exact preserved saved interval dictionary/arrays after capture/UF/prefix/child sequence. No unchanged AFTER state or outcome certificates. UF_CHILD_RESTORE_ENTRY_SOURCE_BINDING.json preserves prior bindings/source editions; focused Lean4.35.0-rc3 passed after retained missing intermediate owner elaboration failure. NEXT sourceUfInsertionRestore_twoRows: compose derived child entry with interleave and interval restore; derive current interval target typing and final preserved child dictionary/rows by native role separation. Registration/DFS/rebuild probe, entire17 helper/caller/graph/fresh keys/forest/loop/scheduler, exact wholeD3/domain, D1/D2/accepted repair/totality/native/physical/cost remain OPEN; whole rows partial and correction prepared/unapplied.


## Complete old child and interval row composition

Two old-row source composition CLOSED for its finite exact domain: sourceUfInsertionRestore_twoRows proves that actual capture/UF/prefix/child/pred-root-level/interval restores both original dictionaries exactly, including native key order/references, and every original referenced row array equals BEFORE. Captured receiver roles, current registries, saved interval input protection, target typing, native owner equality and all foreign receiver separations are derived from ordinary BEFORE maintained storage/payload, actual capture and source runs; no unchanged AFTER or outcome certificate. Native key completeness and actual captured selections are representation/iteration inputs, with final universal outcomes for all old references. UF_TWO_ROWS_SOURCE_BINDING.json binds the exact prepared helper prefix through interval update and preserves preceding bindings/source editions. Focused Lean4.35.0-rc3 passed after retained owner-projection elaboration failure. NEXT sourceUfInsertionRestore_dfsFields: compose literal pred/root/level result observations and reverse clear/update, preserving both row families, using existing snapshot contents and receiver-role frames. Registration/DFS/rebuild probe, entire17 helper/caller/graph/fresh keys/forest/loop/scheduler, exact wholeD3/domain, D1/D2/accepted repair/totality/native/physical/cost remain OPEN; whole rows partial and correction prepared/unapplied.


## Reverse restoration preserving both old row families

Reverse restore with both old row families CLOSED for its finite exact domain: sourceUfInsertionRestore_twoRows_reverse composes actual capture/UF/prefix/child/pred-root-level/interval/reverse clear-update. Final reverse dictionary equals BEFORE exactly including native key order, both restored old row dictionaries equal BEFORE, and every original child/interval array equals BEFORE. sourceUfInterleave_treeRegistry derives current tree registry through actual pred/root/optional-level operations. Saved reverse input protection, current target typing, ordinary receiver roles and all foreign-owner separations are derived from BEFORE maintained storage/payload and actual runs; no unchanged AFTER or outcome certificate. UF_REVERSE_ROWS_SOURCE_BINDING.json binds the exact prepared helper prefix through reverse update, preserving predecessor bindings and originals. Focused Lean4.35.0-rc3 passed first build. NEXT sourceUfInsertionRestore_dfsFields: prove captured pred/root/optional-level result observations and frame these through interval/reverse restores while retaining both row families. Entire17 helper/caller, registration/DFS/rebuild probe, graph/fresh keys/forest/loop/scheduler, exact wholeD3/domain, D1/D2/repair/totality/native/physical/cost remain OPEN. Whole rows partial; correction prepared/unapplied.


## Captured DFS auxiliary contents and full row/reverse composition

DFS auxiliary and old-row/reverse composition CLOSED for its finite exact domain: sourceUfInsertionRestore_dfsFields derives pred/root payloads and each enabled captured optional-level payload from actual capture, UF operations, prefix, child, pred/root/level, interval and reverse writes. sourceUfInsertionRestore_childAuxiliaryInputs protects precise captured parents/roots/level through actual UF/prefix/child transitions; sourceUfInterleave_contents observes literal writes with source-derived receiver separation; sourceUfAuxiliary_tailFrame derives frames through interval/reverse. Final reverse and both old row dictionaries equal BEFORE exactly including native key order/references, and every original referenced child/interval array equals BEFORE. Ordinary BEFORE maintained storage/payload, finite source runs, native key completeness and actual captured selections suffice; no desired AFTER premise. UF_DFS_FIELDS_SOURCE_BINDING.json preserves predecessor bindings and binds the literal prefix through reverse update. Focused Lean4.35.0-rc3 builds passed after retained None-case simplification and field-name failures. Optional level observation is conditional on enabled captured payload; use_depth and disabled-level observations are not certified. NEXT sourceUfInsertionRestore_forestLinks: compose literal h.lp/forest clear-update and saved item parent/rank restore while framing proved DFS contents. Entire17 helper, loop/UF/scheduler, actual caller/registration/DFS/rebuild probe/graph/fresh keys, exact wholeD3/domain review, D1/D2/repair/totality/native/physical/cost remain OPEN. Whole rows partial; correction prepared/unapplied.


## Capture-derived forest/link input protection through DFS restore

Necessary forest/link input-protection bridge CLOSED: sourceUfInsertionCapture_outerSavedMemory derives private roles for every remaining outer snapshot container and every saved item-parent-rank tuple by induction on actual fresh capture allocation/append and existing maintained histories. sourceUfInsertionRestore_forestInputs derives exact forestValues dictionary/key order, linksList ordered references, every saved row tuple and outer17 tuple contents at complete DFS restore exit, plus all outer saved roles. UF/prefix container frames and source-derived child/interleave/interval/reverse private frames carry actual captured inputs; no protected-input or unchanged AFTER premise. Ordinary BEFORE maintained storage/payload and existing objects for every old forest item, actual captured selections and finite source runs suffice; signature retains ordinary key-completeness inputs unused in this bridge. UF_FOREST_INPUTS_SOURCE_BINDING.json binds exact17 capture and restore prefix through reverse update, preserving predecessor editions. Focused Lean4.35.0-rc3 passed after retained structure-field shadowing and ownership-only transport elaboration failures; two unused completeness warnings retained. Forest/link restoration outcome is NOT certified by this input lemma. NEXT sourceUfInsertionRestore_forestLinks: derive original lp.djs_forest receiver with named-field frames and actual outer locals; compose literal forest clear/update and saved parent/rank loop while deriving ordinary UF item separation to frame DFS outcomes. Remaining loop/UF/scheduler/full17 helper/actual caller/use_depth/disabled-level/wholeD3/domain/registration/DFS/rebuild/graph/fresh keys/D1/D2/repair/totality/native/physical/cost OPEN; whole rows partial, correction prepared/unapplied.


## Original UF receiver and literal forest/link rollback

Actual UF forest/link rollback finite clause CLOSED: sourceUfOperations_namedFieldFrame derives named-field preservation through actual compression/ordered union, including observer/item aliasing. sourceUfInsertionRestore_forestReceiver derives original lp.djs_forest and outer tuple locals6/7/8 through actual capture/UF/prefix/complete DFS restore. sourceUfInsertionRestore_forestLinks composes literal h.lp assignment, original forest clear/update and actual saved-value restore loop. Final forest dictionary equals BEFORE exactly including key order/original item references; h.lp is original lp; every old forest item parent/rank equals BEFORE by actual tuple reads and complete native key coverage. Original forest-copy nonalias derives from fresh allocation; saved input protection reuses the prior derived bridge. Ordinary BEFORE maintained DFS storage/payload, old lp attribute typing and existing forest item objects, actual selections and native key completeness suffice. No desired AFTER, unchanged forest receiver, protected inputs or prelabelled original-value run premise. UF_FOREST_LINKS_SOURCE_BINDING.json binds helper through actual link restore loop, preserving predecessor bindings/editions. Lean4.35.0-rc3 focused builds passed; receiver elimination failure and named-field deprecated-if warning retained. NEXT sourceUfInsertionRestore_forestLinks_dfsFrames: prove already-restored DFS outputs retained through forest/link suffix using ordinary forest role and actual owner transport/container/named-field frames. Entire UF item objects and complete17 helper/caller are not certified; loop dictionaries/counts/work/last_size, depth-mode/disabled-level/wholeD3/domain/registration/DFS/rebuild/graph/fresh keys/D1/D2/repair/totality/native/physical/cost OPEN. Whole rows partial, correction prepared/unapplied.


## DFS retention through literal UF forest/link suffix

DFS retention through actual UF forest/link suffix finite clause CLOSED: sourceUfInsertionRestore_forestLinks_dfsFrames derives exact pred/root/enabled-level payloads, ordered reverse dictionary, both original child/interval dictionaries and every original referenced row through literal h.lp assignment, original forest clear/update and actual arbitrary saved-value parent/rank loop. Current forest and DFS dictionary separation derives from ordinary BEFORE private72 forest owner and maintained DFS roles transported through actual capture/UF/prefix/child/interleave/interval/reverse operations. Actual outer tuple unpack and original forest field bind the receiver. Array/container and named pointer frames follow actual writes, without desired AFTER, unchanged contents, protected receiver or AFTER separation premises. Existing forestLinks supplies original forest/order/item-parent-rank and lp rollback. Original forest private72 role is a constructor representation premise; full constructor-to-actual-caller domain binding remains required. UF_FOREST_DFS_FRAMES_SOURCE_BINDING.json binds unchanged helper through link loop and preserves prior bindings/editions. Lean4.35.0-rc3 focused build passed first: 1 compiled/249 exact cache hits; unused simp warnings retained. NEXT sourceUfInsertionRestore_forestOuterMemory: retain copied parent/type/count values and outer tuple through capture/UF/complete DFS/forest/link using existing saved-values, private frames and ordinary forest role. Final loop dictionaries/counts/work/last_size/helper17, whole UF item objects, depth-mode/disabled-level/actual caller/wholeD3/domain/registration/DFS/rebuild/graph/fresh keys/D1/D2/repair/totality/native/physical/cost remain OPEN. Whole rows partial; correction prepared/unapplied.


## Saved helper inputs and final count/scheduler steps

Capture-derived saved helper inputs and actual final count/scheduler finite clauses CLOSED: sourceUfInsertionRestore_forestOuterMemory derives original parent/type ordered copies, count copy and outer17 tuple plus saved owners at actual forest/link exit. sourceUfInsertionRestore_dfsPrivateFrame derives complete DFS tail private frame and owner transport; actual saved-value loop/forest suffix owner preservation is proved. SourceUfLoopRestoreRun binds actual locals9-16, three loop-reference assignments, both dictionary clear/update transitions, count slice and work/last_size writes. sourceUfInsertionRestore_loopCountsAndSchedule derives final original count contents and captured work/last_size from the full actual capture/UF/DFS/forest/link/loop sequence. Actual tuple unpack binds local values, native container frames protect copied counts through the preceding writes, actual slice/scalar assignments establish results. No protected saved-input, desired AFTER, unchanged before-tail contents or AFTER separation oracle. Ordinary BEFORE maintained DFS storage/payload, lp typing and original constructor forest private72 role, captured row selections and finite actual runs suffice; key completeness and existing-old-item premises are not required by these two bridges. UF_FOREST_OUTER_MEMORY_SOURCE_BINDING.json and UF_LOOP_COUNTS_SOURCE_BINDING.json preserve all prior editions; latter binds full unchanged literal prepared helper AST. Lean4.35.0-rc3 focused checks each passed first: 1/250 and 1/251 compiled/cache hits, with exact evidence retained. NEXT sourceUfInsertionRestore_loopDictionaries: derive saved-copy/original-target separation from actual fresh capture; establish both old loop dictionary/order payloads, handling original-target alias with ordinary BEFORE equality. Then retain DFS/forest/link/helper results through this final tail, all named references and whole UF item objects. Constructor-to-actual-caller/depth-mode/disabled-level/wholeD3/domain/registration/DFS/rebuild/graph/fresh keys/D1/D2/repair/totality/native/physical/cost OPEN; whole rows partial, correction prepared/unapplied.


## Actual alias-aware loop dictionaries and final references

Actual alias-aware loop dictionary/reference finite clauses CLOSED: sourceUfInsertionCapture_loopDictionariesFresh derives original BEFORE absence of both saved dictionary addresses by actual allocation and existing-object capture frames. sourceUfInsertionRestore_loopDictionaries derives exact final original loopParent/looptype dictionary values and native key order through actual full capture/UF/DFS/forest/link/loop sequence. Native outer tuple unpack binds locals9-12; saved-copy/original-target separation follows freshness. Original loop targets may alias: ordinary BEFORE dictionary reads establish equal payload and order in that case; otherwise actual address frames preserve the first result. sourceUfCapture_operations_restoreLoop_references derives all three final original loopParent/looptype/loopcounts pointers from capture, actual probe unpack and literal final helper. sourceUfLoopRestore_pointerFrame preserves other pointer observations through literal attribute writes, dictionary restores and count slice, permitting observed receiver/self alias. No desired AFTER, protected saved-input, extra original loop-target nonalias or AFTER receiver-separation premise. Ordinary BEFORE maintained storage/payload, lp typing and forest private72 representation role, actual selections and finite normal source runs suffice for dictionary bridge; reference bridge only needs actual capture/operations/unpack/final loop. UF_LOOP_DICTIONARIES_SOURCE_BINDING.json preserves predecessor editions and binds unchanged full prepared helper. Focused Lean4.35.0-rc3 passed first: LoopDictionaries 1/252 and LoopReferences 1/253 compiled/cache hits, exact logs retained. NEXT sourceUfInsertionRestore_loopDfsFrames: retain established DFS/forest/item-parent-rank/helper results through final tail; use final original loop/count contents plus BEFORE object equality for aliases, native address/slice/container frames otherwise, and bind auxiliary receivers through named-field histories. All named helper references/whole UF items/constructor-to-actual-caller/depth-mode/disabled-level/actual caller/wholeD3/domain/registration/DFS/rebuild/graph/fresh keys/D1/D2/repair/totality/native/physical/cost OPEN. Whole rows partial, correction prepared/unapplied.


## Final-tail DFS containers and original auxiliary receivers

Actual final-tail DFS finite clauses CLOSED: sourceUfInsertionRestore_loopDfsContainers derives final original child/interval dictionaries and native order, every captured old child/interval row object and reverse dictionary through the actual full capture/UF/DFS/forest/link/loop sequence. sourceUfInsertionRestore_loopDfsFrames derives original pred/root/enabled-level receiver identity and saved native contents. sourceUfCapture_restore_pointerFrame composes capture existing-object frames, actual UF/prefix named-field histories, DFS attribute frames, forest/link and loop pointer frames. Native final-tail named-field, dictionary, array and attribute-type frames are proved. Aliases with original loop dictionaries/count array use their already-proved rollback and ordinary BEFORE object reads; other cases use literal native frames. No desired AFTER result, AFTER separation, protected-input or receiver oracle is assumed. Main premises are ordinary BEFORE maintained storage/payload, lp typing, forest private72 representation role, child/interval key completeness, captured selections and finite normal actual source runs. Generic pointer history needs only actual runs, BEFORE pointer read and excluded literal written names; observed receiver/self may alias. UF_LOOP_DFS_FRAMES_SOURCE_BINDING.json preserves predecessor bindings and unchanged prepared full helper/capture ASTs. Focused Lean4.35.0-rc3: LoopFrames 1 compiled/254 cache hits, LoopDfsContainers 1/255 first pass; LoopDfsFrames 1/256 passed after explicit address/equality type annotations, exact failed and passing logs retained. NEXT sourceUfInsertionRestore_loopForestLinks: preserve original forest dictionary, h.lp and captured old item parent/rank through final tail using existing rollback/native frames; derive item typing from actual restored parent reads. Whole UF item objects, all named helper references, exact constructor/caller/domain/depth-mode/disabled-level/wholeD3/registration/DFS/rebuild/graph/fresh keys/D1/D2/repair/totality/native/physical/cost remain OPEN. Whole rows partial; correction prepared/unapplied.


## Final forest/item fields and helper receiver binding

Actual final forest/item and helper-reference finite clauses CLOSED: sourceUfInsertionRestore_loopForestLinks derives final original forest dictionary/native order, h.lp and original parent/rank observations for every old captured forest item. Complete original forest-key capture derives old parent reads; those supply item attribute typing for sourceUfLoopRestore_parentRankFrame. Forest aliases with loop targets use proved final original loop rollback; other cases use actual native dictionary frames. sourceUfParent_readAttribute derives the native parent field from the actual DS parent read. sourceUfInsertionRestore_dfsReferences carries all three original h.dfs_* pointers through literal DFS/forest/link/loop suffix; sourceUfInsertionRestore_forestReference derives final original lp.djs_forest. sourceUfDfsForestLoop_pointerFrame composes native suffix frames. No desired AFTER or unchanged-state oracle. Whole forest/item premises are ordinary BEFORE maintained storage/payload, lp typing, forest private72 role, existing original items, forest/child/interval key completeness and actual row selections; reference lemmas need only actual runs, plus BEFORE lp typing for forest reference. Probe domain is SourceUfOperationsRun: actual registration/DFS/sweep/rebuild probe and shared rejection caller remain UNCOMPOSED. UF_LOOP_FOREST_LINKS_SOURCE_BINDING.json preserves predecessor bindings and unchanged prepared helper/capture ASTs. Focused Lean4.35.0-rc3: LoopForestLinks 1 compiled/257 cache hits passed after one retained native-read equality fix; HelperReferences 1/258 passed first. UF_D3_CLOSURE_PATH.md reviews exact D3 versus UF caller scope and every17 SourceOuterReads field; no whole promotion. NEXT sourceUfCapture_restore_namedFieldFrame: ordinary BEFORE tree attributes and arbitrary excluded field -> actual full-path field frame, including Boolean depth flag and absent disabled level. Whole UF item objects/order, actual constructor/registration/DFS/sweep/rebuild/caller, graph/fresh keys and legal D3 domain remain OPEN. D1/D2, accepted repair, totality/native/physical/cost separate; correction prepared/unapplied.


## Depth-mode/absence and whole original native UF items

Depth-mode/absence and whole original native UF item finite clauses CLOSED: sourceUfCapture_restore_namedFieldFrame derives arbitrary excluded original field reads, including absence, through actual capture/UF/prefix/DFS/forest/link/loop runs. Original succ pointer supplies native attribute typing even for absent fields; sourceUfInsertionRestore_depthMode preserves true/false use_depth and original level absence. UfItemAttributeShape tracks native attribute order and present parent/rank. ufAttributeAssign_itemShape proves actual writes overwrite present fields without appending keys. sourceUfOperations_itemShape and sourceUfRestoreValuesLoop_itemShape induct on actual loops; sourceUfCapture_restore_itemFrame preserves original order and every other field through complete helper. sourceUfLoopRestore_attributeOther proves exact literal tail object frame. sourceUfInsertionRestore_wholeItems composes those results with capture-derived parent/rank rollback to restore the entire original native attribute object, including arbitrary other fields/order; sourceUfRank_readAttribute derives actual rank/native field binding. No desired AFTER, unchanged-state or protected-input oracle. Named/depth frames need ordinary BEFORE succ pointer plus Boolean read for specialization. Whole item bridge retains ordinary BEFORE maintained storage/payload, lp typing, private72 forest role, original existing items, key completeness and actual selections; observed original item attribute typing and item/self separation are explicit BEFORE inputs. Parent/rank presence is derived from complete actual capture. Constructor/caller separation specialization remains OPEN, as do actual registration/DFS/sweep/rebuild probes: current probe is SourceUfOperationsRun. UF_WHOLE_ITEMS_SOURCE_BINDING.json preserves all predecessors and unchanged prepared source/helper/capture ASTs. Four changed targets pass focused Lean4.35.0-rc3: DepthMode 1/259, ItemOrder 1/260 (retained deprecation warning), ItemFrames 1/261 and WholeItems 1/262 compiled/cache hits; exact failed/passing logs retained. UF_D3_CLOSURE_PATH.md refreshed with proved conditional helper scopes and remaining caller dependencies. NEXT sourceOfflineDsuItemRun_existingFrame: fresh allocation plus actual value/parent/rank writes preserve all originally defined native objects; compose makeSet insertion for saved-memory registration protection. Whole snapshot_binding/D3/all17 legal caller domain, graph/fresh keys/shared rejection, D1/D2/accepted repair/totality/native/physical/cost remain OPEN; correction prepared/unapplied.


## Fresh DSU constructor and actual makeSet frames

Fresh DSU constructor/makeSet finite frames CLOSED: sourceOfflineDsuItemRun_existingFrame derives every original native object equality from allocation freshness and literal value/parent/rank writes. SourceUfMakeSetRun binds actual makeSet membership branches: existing key returns; absent key constructs and inserts a fresh item into the same forest. sourceUfMakeSetRun_existingFrame derives original object equality outside the originally read forest. Only ordinary BEFORE object typing and non-forest address/read separation are inputs; no unchanged AFTER oracle. UF_MAKE_SET_FRAMES_SOURCE_BINDING.json preserves all predecessors and binds original graph.py whole bytes, makeSet and item constructor ASTs. Focused Lean4.35.0-rc3 passes 1 compiled/224 exact cache hits; two explicit-placeholder failures retained. Next sourceUfMakeSetRun_savedMemoryFrame: derive saved-private/forest address separation from captured private ownership and old-owner history, then transport saved memory through actual registration. Whole snapshot_binding/D3, constructor/caller separation, broader registration/DFS/sweep/rebuild/shared rejection and graph cleanup, all17 legal reads, D1/D2/repair/totality/native/physical/cost remain OPEN; correction prepared/unapplied.


## Actual makeSet captured saved-memory protection

Actual makeSet saved-memory finite clause CLOSED: sourceOfflineDsuItemRun_oldOwners derives original owner retention through fresh allocation and three literal constructor writes. sourceUfMakeSetRun_privateExceptForest derives native heap/owner frames for every original private role except token72; the actual forest has role72 and changes, so a universal PrivateStorageFrame would be false. Separation follows incompatible BEFORE owner roles and StorageLive. sourceUfMakeSetRun_arrayRegistry transports original dictionary/list registries; sourceUfMakeSetRun_savedMemoryFrame preserves captured UF/DFS snapshot memory through both membership branches, with tokens7/30/31/33/34 provably distinct from72. Existing capture theorem supplies saved memory; no desired AFTER, unchanged-probe or address-separation oracle. UF_MAKE_SET_SAVED_MEMORY_SOURCE_BINDING.json preserves predecessors/original source bytes and ASTs. Focused Lean4.35.0-rc3 first pass 1 compiled/239 exact cache hits; exact log retained. Next sourceUfCapture_makeSet_savedMemory composes actual capture/history with makeSet, deriving live storage, original forest owner transport and current read from existing-object frames. Then compose remaining actual add_node graph/DFS/loop writes. Whole snapshot_binding/D3/caller, registration/DFS/sweep/rebuild/shared rejection/graph cleanup, legal all17 reads, D1/D2/repair/totality/native/physical/cost remain OPEN; correction prepared/unapplied.


## Capture-derived actual makeSet caller bridge

Capture-derived makeSet caller finite bridge CLOSED: sourceUfInsertionCapture_forestRead derives actual current forest read using existing-object equality and original lp native typing. sourceUfCapture_makeSet_savedMemory composes actual capture/history and original makeSet; maintained projection derives captured live storage, oldOwners transports original forest72 role, and actual capture supplies saved memory. No intermediate live-storage/snapshot-memory certificate or AFTER equality is supplied. sourceUfMakeSetRun_attributeFrame preserves every original native attribute object through both actual membership branches; forest dictionary separation follows native types, not a supplied address oracle. UF_CAPTURE_MAKE_SET_SOURCE_BINDING.json preserves all predecessors and original source/ASTs. Focused Lean4.35.0-rc3 first pass 1 compiled/250 exact cache hits. Next sourceAddNodeDfs_savedMemoryFrame: frame captured private snapshot objects/owners through actual DFS registration, using existing child/root/clock primitive roles and allocation freshness; then compose remaining UF add_node graph/loop writes. Whole snapshot_binding/D3/caller, registration/DFS/sweep/rebuild/shared rejection/graph cleanup, legal all17 reads, D1/D2/repair/totality/native/physical/cost remain OPEN; correction prepared/unapplied.


## Actual DFS registration saved-memory protection

Actual DFS registration saved-memory finite clause CLOSED: sourceAddNodeDfs_privateFrame derives equality of all original private objects/owners through actual default Tree node/virtual-edge, interval allocation/store, reverse writes and root-interval augmented slot. Current receiver/roles derive maintained storage; primitive dictionary/array/reverse frames use incompatible ownership and allocation freshness. sourceAddNodeDfs_savedMemoryFrame transports captured UF/DFS snapshot roles/cells/registries from that proved frame. No desired AFTER, unchanged-registration or supplied protected frame. UF_DFS_REGISTRATION_MEMORY_SOURCE_BINDING.json preserves all predecessors and binds original dfs.py whole bytes/exact add_node_dfs AST plus prior graph.py. Domain is actual SourceAddNodeDfsRun with default depth/check flags, not enabled callbacks. Focused Lean4.35.0-rc3 first pass 1 compiled/297 exact cache hits. Next sourceUfGraphRegister_savedMemoryFrame: protect captured snapshot objects/owners through actual fresh successor/predecessor graph-cell allocation/store, separating saved tokens7/30/31/33/34 from graph role5/6. Then compose UF loopParent/type/work writes and complete add_node with established DFS/makeSet subcalls. Whole snapshot_binding/D3/caller, broader registration/DFS/sweep/rebuild/shared rejection/graph cleanup, legal all17 reads, D1/D2/repair/totality/native/physical/cost remain OPEN; correction prepared/unapplied.


## Actual UF graph registration saved-memory protection

Actual UF graph registration snapshot clause CLOSED: sourceUfGraphCellStore_snapshotFrame derives saved payload object/owner equality from actual allocation and native dictionary write, role5 separation and freshness. ufInsertionSavedMemory_payloadFrame reuses existing DFS payload transport and frames captured child/interval rows. sourceGraphCellStore_liveOwners derives intermediate live storage and old owners; sourceUfGraphRegister_savedMemoryFrame and sourceUfGraphRegister_twoStoresSavedMemory preserve captured memory/registries through literal successor then predecessor fresh-set stores. No desired AFTER or supplied protected frame. UF_GRAPH_REGISTRATION_MEMORY_SOURCE_BINDING.json preserves predecessors and binds original graph.py/dfs.py plus original UFHybridLNF.add_node exact AST/whole source bytes. Scope: BEFORE StorageLive, graph dictionaries owned role5, captured saved memory and actual allocation/write runs. Focused Lean4.35.0-rc3 passed after fixing a name collision by reusing SnapshotPayloadFrame; 1 compiled/298 exact cache hits. Next sourceUfLoopRegistration_savedMemoryFrame: derive snapshot preservation through actual loopParent/type dictionary writes and work attribute increment using ordinary BEFORE ownership/current receiver reads, then compose full UF add_node with existing DFS/makeSet bridges. Whole snapshot_binding/D3/caller, registration/DFS/sweep/rebuild/shared rejection/graph cleanup, all17 legal reads, enabled callbacks, D1/D2/repair/totality/native/physical/cost OPEN; correction prepared/unapplied.


## Actual UF loop registration and work snapshot protection

Actual UF loop registration/work snapshot clause CLOSED: SourceUfLoopRegistrationRun binds current loopParent/type reads and literal parent0/NONHEADER0 dictionary writes. sourceUfLoopRegistration_payloadFrame and sourceUfLoopRegistration_savedMemoryFrame derive captured UF/DFS memory preservation from native writes and ordinary BEFORE dictionary ownership outside saved payload roles. SourceUfRegistrationWorkRun models current integer read and final work+=1; sourceUfRegistrationWork_savedMemoryFrame protects snapshot memory and sourceUfRegistrationWork_value proves exact increment. sourceUfAttributeAssign_payloadFrame derives actual native attribute replacement/owners, not an AFTER certificate. makeSet intervenes in original add_node, so loop assignments and final work stay separate pending whole composition. UF_LOOP_REGISTRATION_MEMORY_SOURCE_BINDING.json preserves predecessors, binds original UF add_node AST/bytes, and exact NONHEADER0 assignment/common source bytes. Focused Lean4.35.0-rc3 passed after making an underdetermined replacement-object frame explicit; 1 compiled/299 exact cache hits. Next sourceUfAddNode_savedMemoryFrame: compose actual graph/DFS/loop/makeSet/work order from ordinary BEFORE maintained storage/current references, deriving intermediate live storage, owners and receiver reads rather than taking intermediate certificates. Whole snapshot_binding/D3/caller, registration/DFS/sweep/rebuild/shared rejection/graph cleanup, all17 legal reads, enabled callbacks, D1/D2/repair/totality/native/physical/cost OPEN; correction prepared/unapplied.


## Complete actual UF add_node saved-memory composition

Complete actual UF add_node captured DFS/UF saved-memory finite clause CLOSED: sourceUfAddNode_savedMemoryFrame composes literal successor/predecessor fresh stores, default DFS registration, loop assignments, makeSet and work increment. Intermediate live storage and graph registries derive actual stores; loop/self/forest owners transport through allocation and maintained history; arbitrary DSU attributes/forest read frame through actual graph/DFS/native dictionary writes. maintainedHistory_anyAttributeFrame extends existing history induction to arbitrary old attributes; sourceUfGraphStore_otherMaintained and sourceUfMakeSetRun_oldOwners provide exact composition bridges. BEFORE domain: maintained backend/successor registry, predecessor registry, loop/self ownership outside saved payload roles, native DSU attributes/current forest/owner72 and captured saved memory. No intermediate certificates, desired AFTER or supplied protected frame. SourceUfAddNodeRun binds actual source reads/calls/order. UF_ADD_NODE_MEMORY_SOURCE_BINDING.json preserves predecessor/source/constant bindings. Focused Lean4.35.0-rc3 passed 1 compiled/300 exact cache hits after fixing tree-only attribute frame and explicit current heap/case binders. Next sourceUfAddNode_outerSnapshotFrame: preserve capture-derived outer17 tuple, link list/rows and forest/parent/type/count copy native contents through this actual complete call; derive from ordinary BEFORE saved typing/ownership and existing native frames. Whole snapshot_binding/D3/caller, constructor/caller domain, registration-loop/DFS/sweep/rebuild/shared rejection/graph cleanup, enabled callbacks/all17 legal reads, D1/D2/repair/totality/native/physical/cost OPEN; correction prepared/unapplied.


## Complete actual UF add_node native outer snapshot

Complete actual UF add_node native outer snapshot finite clause CLOSED: sourceUfAddNode_outerSnapshotFrame preserves UfInsertionPayloadContents (DFS payload/tuple, child/interval row maps, forest/parent/type/count copies), exact outer17 tuple, link list and every saved item-parent-rank row. sourceUfAddNode_payloadFrame derives captured dictionary/list payload frames; sourceUfAddNode_privateArrayFrame derives old private array equality through graph allocation/native dictionary writes, DFS private frames, makeSet forest72 separation and final work attribute array frames. sourceUfMakeSetRun_payloadFrame and sourceUfGraphCellStore_arrayFrame reuse existing primitives. BEFORE domain is prior complete add_node storage/current receiver/ownership plus capture-derived saved/native contents/outer owners and DFS tuple32. No AFTER, unchanged-call or supplied protected frame. UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json preserves all predecessors/frozen source bindings. Focused Lean4.35.0-rc3 passed 1 compiled/301 exact cache hits after extracting a typed makeSet frame; first failed log retained. Exact whole-D3 review reuses sourceOuter_literalCall_adopts and sourceInsertionLiteral_nonAdopting_allFields: outcome-based non-adoption is already proved under SourceOuterMemory, distinct from earlier early-guard-only review. Remaining whole scope is deriving SourceOuterMemory/current all17 reads from constructor/legal history; no row promotion. Next sourceDfsLegalHistory_outerFieldReads derives current childField/parentField/parentTyped from actual constructor/prior source history, then remaining mapped17 clauses. Snapshot caller/capture-registration wrapper/loop, full DFS/sweep/rebuild/shared rejection/cleanup, constructor/item-self, enabled callbacks, D1/D2/repair/totality/native/physical/cost OPEN; correction prepared/unapplied.
