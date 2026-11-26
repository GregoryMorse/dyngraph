# Actual entry and complete protected Core dispatch

Lean `leanprover/lean4:v4.35.0-rc3` checked **39 new statements in 18 connected modules**. The incremental development contains 1106 named statements / 259 named modules / 1014 dependency modules.

| Completed obligation | Statements |
| --- | --- |
| Actual argument installation and input-independent ingress | 7 |
| Complete Step entry and producer save/capture prefix | 4 |
| Actual caller callbacks and complete owned-input capture | 4 |
| Marshal, complete Core call and protected register-stack save/restore | 8 |
| Return-input preparation, return ingress and commit | 7 |
| Complete accepted finish and edit-argument instantiation | 5 |
| Complete rejection and accepted/rejected dispatch | 4 |

The complete Core is now inside the actual marshal/protected-call/return/commit pipeline. Both accepted and rejected dispatch branches prove the original physical reference, saved input, frame, heap and acceptance. Argument and return preparation read/write all 29 actual RAM input words. The original 79-instruction ingress and 15-instruction return ingress execute directly; Incoming and every intermediate Valid follow from execution. The producer save/capture prefix is also complete.

The next-frame value is an explicit dispatch input. The actual selector/candidate/preparation frontend still has to produce it, and complete Step/initialized History is not yet verified. Initial full CPU bank/control/Cache/OwnedRep and the original word-width premise remain; initial graph-to-bank construction is open.

Selected primitive bounds: argument preparation 1392; ingress 27 per instruction; marshal/Step entry 3525; raw callback and full capture A+1679; producer prefix A+5204; return 1797; commit A+3476; protected stack 448 per original instruction plus the checked complete Core and marshal charges. A is the existing native-call allowance. Host dispatch and Boolean packaging, source/AST construction, allocation/lifetimes and latency are excluded from these literal counts. Python, manuscripts and performance tables are unchanged. Fresh whole-source/imported-kernel and whole-paper audits remain required.

Remaining obligations:

- Finish the actual selector/candidate/preparation frontend and compose this checked dispatch into complete Step/initialized History.
- Construct the initial graph-to-physical bank and Cache with reachable representation.
- Finish finite stored controller/code/source ownership and count host dispatch, Boolean packaging and source construction.
- Prove allocation, lifetimes and simultaneous allocated RAM.
- Close graph expected time, ordinary BFS and both corrected manuscript claim ledgers.
- Run fresh whole-source/imported-kernel audit and reproducible CI; prepare public artifact, referee and Palomar submission.

[Itemized ledger and exact evidence hashes](R11_step_dispatch_progress_894.json).
