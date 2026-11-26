# Maintained cache through the actual active update

This card discharges the active-cache dependency of S02.correct and
S03.maintenance for `LEX:extra:cache`, `LEX:extra:registration`,
`LEX:extra:mixed_sequences`, `LEX:thm:correct` and `LEX:thm:complexity`.
[The card](CACHE_REPAIR_CARD.json) names its complete target and attempt budget.

`PaperCachedRepair.update` computes the edit boundary from the stored pivot
position. Before mutation it walks upward from the cached rightmost leaf,
reading parent and birth fields while the birth is at least that boundary.
It then calls the **same `PaperLexCore.update` / `CircularRawUpdate`**, walks
rightward in the new heap from the computed saved handle, and applies the
already checked end-cell normalization. Fuel is the stored registered count
plus three. It is not a supplied height bound or a traversal of a ghost tree.

The right-spine event count is derived from replay. The final miss cell is
passive: no already selected pivot hits its members. Validity therefore
prevents pop events there. Each remaining pivot can add at most one right-spine
hit event. Bounded prefix replay supplies zero events at or after the boundary,
so their number is at most the replay suffix length.

The old heap representation and chronology determine the result of the actual
parent walk. Earlier-branch record preservation, proved for the complete
actual update, keeps the retained right-child addresses. Equality of replay
before the changed pivot determines the new retained event structure. Together
these facts place the saved handle on the new rightmost path. Cutting the old
ancestor before the boundary gives a cell, so the corresponding new subtree
contains no earlier event. This derives its suffix-sized height; a desired
new path or height bound is never a caller contract.

The composed theorem derives the full new graph and cache model. Upward reads
are at most `oldSuffix.length+2`; downward reads are at most
`newSuffix.length+2`. Each walk has selected charge at most twelve times its
read bound. Normalization has selected charge at most twenty. Including the
existing update and the declared setup allowance gives
`2048*suffixWork`, or `4096*(s+D_out,new+D_in,new)` after absorbing the constant
using the non-inert hypotheses. Both suffix lengths are bounded by the actual
registered vertices outside the retained prefix.

These are actual procedure read counts and the stated selected-charge units,
not complete RAM costs, dictionary expectation or concrete allocation latency.
The remaining operation families, global word/address interpretation and
simultaneous modeled workspace still need their own proofs. The later
[growing-history proof](GROWING_HISTORY_MODEL.md) now composes initialization,
registration and the inert/active dispatcher. Python, interpreter behavior, ABI/compiler output
and concrete runtime allocation remain outside scope.
