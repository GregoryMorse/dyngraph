# Complete CPU scheduled migration and physical core body

Lean `leanprover/lean4:v4.35.0-rc3` checked **41 new statements in 12 connected modules**. Together with the preceding dual/transfer component this turn adds 69 statements in 24 modules. The incremental development contains 1029 named statements / 229 named modules / 984 dependency modules.

| Completed obligation | Statements |
| --- | --- |
| Actual RAM counter-zero test and arbitrary-length transfer batch | 21 |
| Full represented core/frame/heap/acceptance result and single-bank dispatch | 5 |
| Actual represented current-tag test | 2 |
| Complete scheduled put and erase, including four-transfer continuation | 7 |
| Migrating dispatch with actual frame finishing | 4 |
| Complete physical core-body dispatch and selected executed charge | 2 |

The actual executed core body now selects single-bank or migrating insertion/deletion from the represented current-tag test. The migrating path composes scheduled put/erase, up to four actual transfers, and dual frame finishing. The result retains a full CPU bank/control/Cache/OwnedRep witness and proves exact original physical core, saved frame, heap and acceptance, together with the sum of measured selected primitive charges. The batch proof covers every natural-number length, including the scheduled length of four.

The new counter-zero lowering performs a direct represented RAM read and hardware comparison: 4 primitives. It preserves RAM and the original physical result/predicate; its private scratch effects differ from the older guard. Checks 871/875 factor recursion and its full refinement induction into an independent generic module. Generic recurrence equations and uniqueness, concrete runtime aliases, execution/profile agreement, and the full concrete all-length state/cost result are checked. The concrete theorem discharges every premise using actual procedure results and original reference equations. Check 878 retires two unused, never-verified concrete equation/uniqueness duplicates; their generic counterparts and every original algorithm theorem remain. Check 879 factors identical scheduled/migrating/core control flow through three checked generic equations. Original references, cost bounds and runtime callbacks remain. Historical failed sources are retained. Supplemental reviews bind each exact definition change and identify the two retired uncompiled interfaces.

Selected CPU primitives are counted; host dispatch/Boolean packaging, source/AST construction, allocation/lifetimes and latency are excluded. The outer initial normalization, whole Core/Step/initialized History, expected whole-update time and simultaneous allocated RAM remain unclosed. Python, manuscripts and runtime tables are unchanged. Fresh whole-source/imported-kernel and complete-paper audits remain required.

Remaining obligations:

- Compose actual initial frame normalization and complete Core/Step/initialized History with the checked physical core body.
- Instantiate initial physical bank/bootstrap and reachable representation.
- Finish finite stored controller/code/source ownership and count host dispatch, Boolean packaging and source/AST construction.
- Prove allocation, lifetimes and simultaneous allocated RAM.
- Close graph expected time, ordinary BFS and both corrected manuscript claim ledgers.
- Run fresh whole-source/imported-kernel audit and reproducible CI; prepare public artifact, referee and Palomar submission.

[Itemized ledger and exact evidence hashes](R11_core_body_progress_882.json).
