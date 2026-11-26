# Same suffix execution: probability law and paper correspondence

Necessary D2 / S04.expectation dependency of `LEX:thm:complexity`,
`LEX:complexity:probability`, `LEX:lem:aux` and `LEX:extra:reclamation`.
Read `SUFFIX_MEAN_CARD.md` and the exact targets in `SUFFIX_MEAN_FROZEN.json`.
Acceptance requires the source-bound receipt `SUFFIX_MEAN_ACCEPTED.json`;
the presence of the declarations alone is not acceptance.

`PaperSuffixMeanProgram.step` calls the existing executed mark, stored-row
reader and first-hit adjacency-row procedures. Its `run` iterates suffix
pivots. Returned stored-row values supply the actual candidate lists; they
are not external callbacks, supplied traces or uncharged logical neighbors.
`clearStep` and `clear` perform a second traversal of those stored rows and
erase both scratch flags, including repeated candidate hits. `finish` executes
both phases with the SAME retained seed and actual returned dictionary states.
The clients already implement the justified standard dictionary operation law;
this component introduces no additional field, tag, ABI or native encoding.

`PaperSuffixMeanProgram.source_pass`, `source_clear` and `source_finish` link
the logical effects to the exact `PaperFirstHitPass`, `PaperFirstHitReset` and
`PaperFirstHitFinish.run` definitions used by `PaperActiveStored`. This is
phase replacement by proved equality, not a cost bound for unrelated output.
`PaperSuffixFinishMean.correct_mean` returns representation of that exact
output for every seed and the complete mean for the executed two-pass program.

The first-pass induction derives each pivot's presence, level, visited status
and next readiness from the old invariant, rooted order, graph rows and
shortest-distance facts. The existing tree clients derive their returned
models. The second pass derives the precise erased supports; no free full-
prefix initialization, new invariant, termination or traversal budget is an
input. Recursions are on actual finite row/suffix lists. Their lengths and
client growth determine the summed bound.

Write `v = suffix length + sum of stored outgoing degrees of suffix pivots`.
The full first pass has unconditioned mean at most `8589934592 * (v+1)`;
the full second pass has mean at most `67108864 * (v+1)`;
the composed result has mean at most `17179869184 * (v+1)`, including scalar
work and dictionary internals. Constants are conservative proof allowances.
Lean states each normalized finite mean after multiplication by the number of
uniform seeds. All dictionary tables use the same seed; no independence of
their layouts or accumulated costs is assumed. Logical inputs and requests
are independent of the hidden seed; the theorem is not conditional on a
timing-revealing adversarial history.

Old dictionary models, representations, graph/position input invariants,
finite label/level/handle bounds and numeric load margins remain explicit
phase-entry premises. They are not total-cost assumptions. Instantiating them
from initialization and from the actual cut/head phase, composing the remaining
active/cached/all-entry clients and proving the final per-update/history
expectations remain D2/D3. Global finite domains and simultaneous storage
remain D4. This component alone does not close the whole expected-time claim,
change a whole-paper claim status, or establish a latency/Python theorem.

The existing optional `PaperFirstHitSuffixSource`, `State` and `Flags` drafts
are included in the fresh required closure because their source correspondence
and client composition are reused here. Their earlier unverified status
conferred no proof credit. `SUFFIX_MEAN_BINDER_REPAIR.json` records the first
compiler's graph-parameter shadowing error and the exact binder rename needed
to make its intended structure type elaborate. Original failed bytes remain
recoverable; theorem statements and algorithm definitions are unchanged.
