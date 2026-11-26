# Next S04 exit: compose actual requests with the local resizer

Claim anchors: `LEX:thm:complexity`, `LEX:complexity:probability` and
`LEX:prop:verify`. This is the existing dictionary-law instantiation, not a
new backend/ABI/host-runtime requirement. Start after source/type/axiom/fresh
kernel acceptance of the local resize card. Reuse its concrete probability,
cursor, split/merge and numeric policy proofs unchanged.

## Four concrete deliverables

1. **Unordered-row lookup.** Prove lookup-none iff key absence, lookup-some
   implies membership, and lookup invariance under row permutation with unique
   keys. Instantiate `PaperBucketRows.Rows`; a merge does not preserve the
   former canonical insertion order. Derive actual selected-chain replies
   from the old representation, rather than imposing a response contract.
2. **Actual row edits and counters.** Execute the closed selected-chain
   lookup and erase/replacement walks. For insertion, increment the stored
   counter exactly when lookup reports absence. For erasure, decrement it
   exactly when lookup reports presence. From key uniqueness, prove the
   counter equals the new semantic record count and changes by at most one.
   Prove the post-request rows under the OLD cursor and word-field invariant.
   The runtime program must not compute a global record-list length or filter.
3. **Same-request composition.** Execute that actual get/put/erase, then
   `PaperLinearPolicy.repair` with its computed counter, and install the
   computed `choose` cursor. Derive all new rows, capacity and field invariants.
   Prove linear-route equality implies equality of the old coarse hash prefix.
   Use the concrete affine pair law to bound the actual request chain under
   the derived load, and the fixed-bucket law for actual resizing. Charge
   both stages and all dispatch work. Target a fixed explicit per-request
   mean, e.g. at most 65536 word operations, for this SAME executed program.
4. **Initialized retained-seed history.** Create the one-head empty table
   explicitly, pay seed initialization and head/control work, and run arbitrary
   finite valid word-key actions with ONE retained multiplier/offset pair.
   Derive each successive invariant, semantic answer and numeric cursor.
   Prove semantic answers/counters, and therefore the logical stream and
   cursor schedule, are seed-independent. Use finite-sum linearity for the
   actual history; costs at different requests need not be independent.
   State the numerical finite-word capacity domain and derive local load
   from the policy, rather than asking for the old fixed-capacity `LoadSafe`.

Keep the history executable as successive updates or a tail-iterative fold.
Do not retain a runtime answer/state log or a recursion stack proportional to
the history merely to carry the proof. Accumulated proof costs are ghost
quantities, not newly introduced machine counters requiring a larger word.

## Acceptance and exact remaining boundary

Record definitions, target theorem names, complete old input invariant,
termination measure and cost interpretation before submission. Use at most
six submissions per unchanged approach, inspect terminal diagnostics, and
preserve first/final freezes plus intermediate changed-source recovery.
Require strict Lean 4.35.0-rc3, exact source/type/axiom binding and fresh
imported-kernel replay including audit roots with the existing resource caps.

After this exit, connect the SAME initialized LexBFS/static-verifier
word-encoded request execution to this dictionary, including seed-independent
graph iteration. Do not infer that lift from request counts alone or insert
a desired total expected-cost field. Global word/address encoding and
simultaneous whole-algorithm storage remain S01/S04, corrected component
accounting remains S02, ordinary BFS remains S05-S07 and final reconciliation
remains S08. No seventh whole-paper claim closure is licensed by a helper count.

Acceptance: [attempt 04](evidence/dictionary_04/result.json),
467 source-bound modules / 2,577 declarations,
including 36 declarations in this card. All four local exits are checked.
Full-paper request/word instantiation and whole-algorithm space remain open;
continue with [PAPER_REQUEST_LIFT_CARD.md](PAPER_REQUEST_LIFT_CARD.md).
