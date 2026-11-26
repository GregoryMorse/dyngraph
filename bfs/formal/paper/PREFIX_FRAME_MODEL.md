# Retained prefix fields in the actual stored update

This card advances S02.correct/S03.maintenance for `LEX:extra:cache`,
`LEX:lem:correction`, `LEX:thm:correct` and `LEX:extra:mixed_sequences`.
[PREFIX_FRAME_CARD.json](PREFIX_FRAME_CARD.json) fixes the target and audit budget.

`PaperHeapFrame.Before T old new` says that every old branch with event time
strictly before `T` retains its entire node record, including parent/birth
fields, event identity/time and both child addresses. It is a conclusion of
the program-specific theorems, not an input to the main update theorem.

The local proof uses actual representation theorems. Two heaps representing
the same shape agree on its stored fields. Replacing a subtree while retaining
its root handle similarly gives agreement outside the replacement context.
Recorded chronology derives that a collapsed future subtree contains no old
prefix branch. The actual cut loop therefore preserves earlier branches.

Boundary surgery edits a cell or the hit event at the boundary time. Its four
cases cannot contain an earlier branch, and each retains the edited root
handle. The checked surgery result supplies its post-representation; the caller
never supplies a desired new frame. Assembly and partition seeding preserve
that field agreement.

Forward pop and hit recording replace only cell leaves, so they preserve old
branches. This is composed through the actual grouped-neighbor loop and stored
continuation, deriving each intermediate model from existing correctness.
`PaperResumeFrame.circular_raw_before` targets the same `CircularRawUpdate`
used by `PaperLexCore`. Its projection to the stored machine is the same
procedure, not a second functional algorithm or a ghost tree traversal.

These statements discharge prefix-field preservation needed by saved-ancestor
cache repair. The later [cache-repair development](CACHE_REPAIR_MODEL.md)
uses this result to derive actual ancestor ascent, new rightmost-path placement,
post-resume descent and suffix-event walk charges. The prefix-frame receipt
itself remains evidence only for field preservation. The later
[growing-history proof](GROWING_HISTORY_MODEL.md) supplies initialized action
composition. Full RAM/expected-time/model space remain open. Ghost shape
inductions are proofs, not runtime scans. Python,
interpreter behavior, ABI/compiler output and concrete allocation are outside scope.
