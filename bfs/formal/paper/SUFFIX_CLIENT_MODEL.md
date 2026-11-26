# Resumed suffix and reclamation client operations

Claim anchors: `LEX:thm:complexity`, `LEX:lem:fringe` and
`LEX:extra:reclamation`; necessary dependencies of S03.cost/maintenance.
These are mathematical pseudocode proofs. Python, interpreter, ABI, compiler
and host allocation properties are outside the required completion scope.

The programs reuse `PaperVerifierMeter.Result`: separate scalar/control/record
words and indexed requests; `units` is their sum with one token per request.
The same standard bounded-word client interpretation applies. Indexed graph
rows are stored row handles, not arbitrary free callbacks. A visited read and
mark, owner/cell/done get/set, heap read/write and link get/set each pay a
request. Straight-line arms pay 64 words (or compose already costed clients),
including tests, fixed fields, dispatch, cons construction and return/control
work. All recursive calls add both of their counters. These are ghost meters;
their arithmetic and the ghost proof witnesses are not executed pseudocode.

`PaperLeafReach` performs the actual early-exit predecessor scan. Empty input,
successful tests and exhausted rows are covered. `PaperLeafStep` composes the
same certificate pop, leaf-index maintenance between pop and refinement,
computed neighbor grouping/refinement and visited insertion. Its output is
exactly `LeafMachine.advance`, on every input state. The adjacency-row request
and visited insertion are included. Its complete volume is at most
`32768*(outdegree(v)+1)`. A proved lower bound on the old selected charge,
derived from actual neighbor collection, gives universal normalization against
that counter. It is not an assumed scan-multiplicity law.

`PaperLeafFinish.finish` executes the same peek/test/advance loop and all
failure/fuel exits as `LeafCompletion.finish`, with exactly the same suffix
and leaf-machine state. `finish_refines` proves, for every store and fuel,
`units <= 131072*old_charge+64`. `correct_client_bound` uses the already proved
graph invariant, adjacency laws and sufficient finite fuel to derive a valid
complete execution, coverage, terminal state and full leaf-machine invariant.
For `R = remaining(V,seen)` it proves

```
units <= 8388608 * (|R| + sum(v in R, outdegree(v))
                          + sum(v in R, indegree(v)) + 1).
```

The deliberately loose allowance is a full client-volume bound, not measured
latency. The graph proof bounds the very selected counter normalized above.
No correct output, new invariant, successful run or cost is a caller contract.

`PaperReclaim.clear` follows actual child fields and removes actual heap,
cell and completed-vertex indices. Universal same-output normalization holds
even with absent keys and insufficient fuel. Under the old stored shape,
unique handles and sufficient depth, `clear_correct_client_bound` derives
precisely which entries disappear and `units <= 512*|handles|+64`. Actual
clear-and-restore collapse preserves the original root/header and also
normalizes. Mathematical deletion is covered; concrete host allocator
behaviour is not a prerequisite.

`PaperCutPreparation` locates actual leaf handles in linear input volume,
drains the linked partition by actual front removals and collects the actual
cut/replacement rows. All have exact returned-value equivalences; drain and
collection universally normalize against their existing counters. The
held member lists are shared row handles rather than silently copied payloads.

The remaining composition is explicit: normalize the memoized fringe walk,
boundary discovery/surgery and partition seeding, then compose these clients
inside `StoredExecutable.update` and the outer growing update. No static
whole-graph recorder is substituted into the suffix procedure. Dictionary
internal expected time, the global word/address convention, covered model
space, corrected component accounting and ordinary BFS claims remain open.
This card closes no additional whole manuscript claim.
