# Word-hash backend: complete update and physical History

This milestone concerns the word-hash dictionary backend. The full graph-update runtime theorem remains a separate obligation.

Lean `leanprover/lean4:v4.35.0-rc3` checked **10 new statements in 4 connected modules**. The incremental development contains 1247 named statements / 312 named modules / 1067 dependency modules.

| Completed obligation | Statements |
| --- | --- |
| Computed actual frontend, accepted/rejected dispatch, complete stored state and acceptance | 3 |
| Actual returned-frame read, published-frame equality and preserved complete update result | 3 |
| PhysicalStep continuation preserves stack prefix/SP and heap | 1 |
| Actual recursive History validity and refinement to InteriorHistory and PhysicalHistory | 3 |

The actual complete producer/preparation/birth/metadata/ready frontend now supplies its computed optional next frame directly to the actual accepted/rejected dispatch. This is a connected complete update, with its stored state, saved input and acceptance proved against the original OwnedNativeStep.reference. The call reads its returned frame from resulting RAM and proves equality with the published reference frame. No desired next frame, result or cost is supplied as a premise. Every intermediate observation and Valid proof follows from actual execution under the original initial full-bank/control/Cache/OwnedRep and word-width hypotheses.

PhysicalStep continuation now preserves the represented stack prefix, stack pointer and outside-stack heap. The actual recursive History preserves validity and matches the returned frame and outside-stack heap of InteriorHistory and PhysicalHistory. These theorems retain the original represented valid sound initial-state, layout and stack-budget hypotheses. Constructing that initial state from the actual graph remains open.

The per-update charge is the checked frontend bound plus the selected dispatch bound; reading the returned frame adds at most 600 selected operations. Host RAM observations/decoding, packaging, dispatch, source construction, allocation/lifetimes and latency remain excluded. Whole-history cost, expected-runtime and allocated-space theorems remain open. Python, manuscripts and performance tables are unchanged.

Remaining obligations:

- Construct the actual initial graph-to-CPU bank/Cache/physical stack/soundness/layout state for the checked complete update and History.
- Finish whole-history cost and finite stored controller/code/source ownership; count host dispatch, RAM observations/decoding, packaging and source construction.
- Prove allocation, lifetimes and simultaneous allocated RAM.
- Close graph expected time and ordinary BFS.
- Reconcile both corrected manuscript claim ledgers and regenerate performance tables if implementation changes.
- Run fresh whole-source/imported-kernel audit and reproducible CI; prepare public artifact, referee and Palomar submission.

[Itemized ledger and exact evidence hashes](R11_complete_step_progress_910.json).
