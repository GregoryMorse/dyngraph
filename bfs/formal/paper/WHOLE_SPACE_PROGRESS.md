# Whole-call space proof

Guarded Lean 4.35.0-rc3 attempt 84 compiles 814 source-bound modules and 368 supporting theorems. Active correction derives exact returned registers, amended history, the canonical certificate inventory, and expected work from the actual cut, discovery, surgery and assigned reseed. Collection and surgery preserve lookups outside certificate fields and only remove done keys. The actual stored suffix starts from those returned banks and registers. Its stopping test yields a valid terminal history and exact reachable coverage. The proved correction and search cost bounds apply to this same execution.

Attempt 90 derives the two empty scratch regions on the actual active return.
`correct_scratch_returns` accounts for the reset, drain, surgery and reseed.
`active_search_with_scratch` carries that fact through the installed pop,
successor read, grouping, released splits, and the stored suffix's exit
branches. It retains the correctness, bank model, inventory and expected cost
for that same active call. The [affected rebuild](evidence/wholespace_90/screen.json)
passed all 26 modules on Lean 4.35.0-rc3. The
[scoped audit](evidence/wholespace_90/scoped_receipt.json) checked 13 exact
types and their allowed axioms, with fresh imported-kernel replay. It covers
the active scratch result and the supporting cache and position lemmas.

Attempt 93 [compiled all 27 affected modules](evidence/wholespace_93/screen.json).
`active_search_with_ending` derives the full rooted order and its replay
equivalence from the corrected prefix and the suffix the stored search
actually returns. It also supplies a valid rightmost ending of that returned
certificate. `descend_ending` connects a descent from an identified rightward
subshape to that ending and counts the reads. This follow-up is compile
checked. The scoped kernel receipt above applies to the exact attempt 90
sources at commit `6ebd09ba22`.

The [active search task](WHOLE_SPACE_ACTIVE_SEARCH_TASK.json) records the
paper claim dependencies and the remaining work by round. The
[strategy review through attempt 90](WHOLE_SPACE_STRATEGY_REVIEW_90.md)
records the strategy for the next-call invariant. The remaining cache link
is to derive the descent's starting anchor from the executed pre-cut ascent
and the old branch entries preserved by correction and resumption.
Normalization and the position update must then use those same returned
banks.
