# S04 finite-word child clients and update segments

Necessary dependency of `LEX:thm:complexity`, `LEX:complexity:probability`
and `LEX:prop:verify`, within the four exits of
[PAPER_REQUEST_LIFT_CARD.md](PAPER_REQUEST_LIFT_CARD.md). This card does not
add a backend, compiler, ABI, interpreter or host-allocation requirement.

Use bounded tagged keys `(field,owner,slot)` in one concrete dictionary.
Prove the mixed-radix packing range and injectivity; explain its fixed word
shift/add cost. A logical nested map can be represented by its flat
owner/child entries. No function is a machine-word payload. Prove this
equivalent representation against the actual `PaperChildIndex` operations;
one concrete get/edit must fit the existing two/three-request allowances,
rather than adding redundant operations merely to match a counter.

The local deliverables are:

1. Explicit bounded word keys, default values and get/put/erase lookup laws.
2. A representation of child-index, row-head and row-count fields with exact
   source-view refinement for reads and indexed writes. Actual concrete
   dictionary calls must return the same result and represented logical state.
3. Actual fresh/empty-owner initialization, with charged head/count writes.
   The index row is already empty under the old-state precondition supplied
   by the tree semantics (`CircularIndexInit.init_identity`); do not assume
   arbitrary nonempty rows can be cleared in constant time. Prove frames.
4. A same-seed segment theorem from the actual state after an earlier
   initialized history, with a zero ghost cost accumulator. Derive finite-word
   safety from a numeric record-count/request-length margin. Do not subtract
   two prefix upper bounds, resample seeds or assume a total expected cost.

The segment and concrete client procedures must be tied to their actual
executions, including exact/upper request observations and full word work.
All state/trace observations are proof data, not added runtime logs.

Global full-client encoding, remaining primitive/caller request observations,
seed-independent graph iteration and the complete suffix/verifier expectation
lift remain open until instantiated. Whole-algorithm space, corrected component
accounting, ordinary BFS S05-S07 and final S08 retain their separate exits.
Keep the original eight rounds and 17 obligations and six exact claim closures.

Use at most six submissions per unchanged approach. Require strict Lean
4.35.0-rc3, complete source/type/axiom binding and fresh imported-kernel replay
including audit roots, with the existing local/server resource safeguards.
Preserve first/final code-only freezes and changed-source recovery, then retire
redundant caches. No old receipt may be relabeled.
