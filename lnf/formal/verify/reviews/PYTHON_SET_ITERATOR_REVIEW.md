# CPython predecessor-set iterator refinement

## Source and runtime identity

The current verification interpreter is CPython 3.9.25. Its binary digest,
word/digit sizes and unchanged prototype source digests are recorded in
`RUNTIME_ENVIRONMENT.json`. These observations do not establish vendor-source
identity or empirical benchmark provenance.

The primary upstream release link resolves to commit
`0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847`:
[release commit](https://github.com/python/cpython/commit/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847).
The iterator and layout were re-read at this immutable commit:
[Objects/setobject.c](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c),
[Include/setobject.h](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/setobject.h).
The reviewed functions are `setiter_iternext`, `set_iter` and
`set_discard_entry`. Upstream iterator scanning skips NULL/dummy entries,
yields live keys in slot order, advances its position and detaches on
exhaustion. Its used-count guard precedes the table scan. Discard replaces
a found entry with a dummy and decrements used without resizing there.

Workspace download of the upstream files failed because DNS is unavailable.
No complete C blob digest or local signature verification is claimed.
The installed vendor build has not been linked to matching source/patches.
`implementation_source_verified` and the vendor-binding flag remain false.
The current result concerns the reviewed upstream scan kernel and its
source-trace transfer; it is not a theorem about that installed binary.

## Scan kernel

`LNF/PythonSetIterator.lean` represents the allocated table slots as distinct
empty, dummy and active-key entries. The list is a representation of the
array interval, not a replacement list implementation or its runtime.
`pythonSetNextScan` expands the indexed scan from the current position to
the first live slot or the table end. Its partition theorem derives the
consumed slot count and remaining physical suffix, together with the exact
logical key decomposition. At exhaustion it inspects every remaining slot.
`pythonSetNextPosition` retains the extra `i+1` assignment at exhaustion;
no out-of-range entry is read.

`pythonSetCheckedScan` expands repeated iterator calls and an early-stop
callback. `pythonSetCheckedScan_next` proves the expansion equals successive
`pythonSetNextScan` chunks. Total inspected slots are at most allocated
capacity. Exhaustion inspects all slots and returns exactly the physical
key enumeration. The returned keys are always a prefix. Rejection retains
the last yielded key whose callback failed, and every earlier callback
passed. Calls equal yielded-key count plus one on exhaustion, with no final
exhaustion call after callback rejection.

An inspection counts a visited in-range slot in the iterator's key-category
test. It does not count every generated machine load/instruction, callback,
reference count, allocation or garbage-collection action. Stable set type,
table and used fields, successful iterator allocation and valid memory
ownership still require a concrete heap/frame realization. The complete
guard/interpreter/object-lifecycle and machine-cost proof is not supplied
by this scan kernel.

## Same incoming scan and collector

`SourceIncomingSetIterator.lean` decodes each predecessor table to its
active keys, with ordinary set/edge representation defined separately.
The callback is exactly the collector's raw-candidate/allowed-lift guard.
For every before-state and physical table, the yielded keys and exhaustion
result equal `incomingScan`'s examined prefix and pass/fail result. Queue
guards are still handled by that same `incomingScan`; their ordering and
partial enqueue rows are unchanged.

`SourceSetCollectLoopRun` and `SourceSetCollectRun` annotate the existing
source rules. Every existing source run admits an annotation, and every
annotation projects back to the same source run. The physical scan keys
equal its actual per-pop incoming rows. Arbitrary legal worklist pops are
preserved, including the final rejected pop and failed predecessor key.
Inspection count is at most the sum of predecessor capacities over those
same pops. Iterator calls are at most actual examined logical predecessors
plus the pop count. No desired body, acceptance or cost certificate occurs
in the construction.

## Same complete first-rehang chronology

`SourceRepairSetIterator.lean` annotates every existing chronological
`SourceRepairTraceRun`. Each queried occurrence has the full raw predecessor
iteration used by its first seed comprehension, followed by the actual
partial collector predecessor scans, if invoked. Repeated seedless queries
remain present, and rejection ends the annotation at the same query and
partial scan. Successful continuations retain the same overlay writes,
seeds, body, query rows, structural envelopes and result.

The allocation-weighted inspection bound is derived as the sum of head
capacities over queried occurrences plus the capacity weight of their
structural envelopes. It uses internally derived pop uniqueness and
structural inclusion. The two distinct candidate phases derive at most
twice the complete registry's capacity weight for raw head scans; the
combined chronological head list is not assumed unique.

`SourceFirstRehangSetIterator.lean` transfers this to every actual live
first-rehang run for both TREE branches, with arbitrary legal parent order.
Deletion's constructed nonback/NONE boundary gives weighted envelope
incidence at most current depth for the actual chosen query order.
Insertion derives its sole real starting parent and the same canonical
query order, then obtains the analogous weighted envelope bound. Thus,
writing `C = sum_v allocated_capacity(pred[v])`, the actual annotated raw
seed-predecessor and collector-predecessor slot inspections satisfy

`inspected <= C * (d_current + 2)`.

This is a bound on these predecessor iterations only. The second seed-set
comprehension, seed validation, worklist/body/affected/parent set operations,
sorted/list/dictionary operations, hashes and the rest of the update still
need physical refinement. In particular, no premise assumes `C = O(m)` or
constant-time hashing. A capacity bound from the literal mutation and
allocation history is still required to recover a graph-size runtime bound.
No new refutation of a whole paper claim is asserted by the capacity model.

## Verification and next job

Four modules register 51 public audit roots. Focused guarded verification
passed through `SourceFirstRehangSetIterator` for 290 local modules under
Lean 4.35.0-rc3. The full original guarded checker passed on 2026-10-06 at
18:46:16 UTC with 353 sources and 3357 roots. All 51 new roots are audited;
only accepted logical axioms occur, and current Lean/claim digests match
the report. Inventory and both ledgers agree.

Four existing cost rows gain roots and scoped remaining-work evidence; their
statuses are unchanged. The other 183 rows, paper and binding-input hashes,
all prior corrections/counterexamples and frozen checker inputs are preserved.
Both paper-completion flags remain false. The trusted Stop hook will capture
the completed state; a new immutable checkpoint has not been asserted here.

Next substantive job: formalize physical set mutation, retained capacity,
and literal probing/resizing from ordinary integer-key/table and graph
update history; then account for concrete integer hash/equality costs.
Keep the same chronological predecessor scans and all-outcome source runs.
Matching vendor-source provenance and full heap/runtime binding remain open.

Subsequent allocation/mutation/probe batch: `PythonSetAllocation`, `PythonSetMutation`, `PythonSetProbe` and `SourceSetCapacityHistory` register 66 roots. Literal resize doubling and successful-add allocation size are derived, found-discard retains capacity/fill while reducing active count, and computed history peak gives capacity <= `8+8*peakUsed` with a derived unused slot. Ordinary matching history metadata transfers BOTH actual TREE predecessor-scan bounds to `(8*n_current+8*sum historicalPeakUsed)*(d_current+2)`, preserving the SAME all-outcome source trace. Concrete graph/lifecycle/lookup/rehash/heap realization remains open. Partial probe windows and exact return prefixes have <=10 slot inspections per ACTUAL round and <=one equality call per inspected slot. Literal wrapped right-shift/AND updates have a proved modulus decode; 64-bit perturb vanishes after thirteen updates. No uniform round budget or complete lookup termination is assumed or proved. Focused and full original guarded verification passed with 357 sources and 3423 roots; all 66 new roots have accepted axioms only. Four cost-row statuses and both paper flags remain unchanged. Next: full-period coverage of the SAME zero-perturb schedule and lookup existence/bounds from the derived unused slot, then actual mutation/rehash/history and integer hash/equality binding. See [PYTHON_SET_MUTATION_PROBE_REVIEW.md](PYTHON_SET_MUTATION_PROBE_REVIEW.md).
