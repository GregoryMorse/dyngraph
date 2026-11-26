# Complete CPU dual acceptance and record transfer

Lean `leanprover/lean4:v4.35.0-rc3` checked **28 new statements in 12 connected modules**. The incremental public-module development now contains 988 named statements / 217 named modules / 972 dependency modules.

| Completed obligation | Statements |
| --- | --- |
| Instantiated Boolean composition, arbitrary-field argument capture and loaded-record capture | 10 |
| Complete dual insertion, acceptance, destination counter record and old-bank erase | 6 |
| Dual insertion from the actual loaded packet key/value | 2 |
| Original29-slot zero-key load setup without hashing | 2 |
| Cursor/recordLoad callbacks and complete refreshed load pipeline | 4 |
| Missing-load guard, conditional captured dual and exact physical transfer | 4 |

The actual dual caller now composes raw new-bank insertion, the returned-packet acceptance guard, conditional destination-counter recording and old-bank erase. Both accepted and refused outcomes refine PhysicalControl.dual, including its exact state, acceptance and original saved-input result. Generalized argument capture supports all four fields; record capture saves the actual loaded packet key/value before invoking dual.

Complete transfer now executes old-bank refresh, the original29-slot zero-key setup without hashing, cursor and recordLoad callbacks, the actual load-missing guard and conditional captured dual. Empty/missing and accepted/refused transfer outcomes all refine PhysicalControl.transfer. The generic conditional theorem is fully instantiated by checked guard/procedure results; every observation and next Valid comes from actual execution under the original initial bank/control/Cache/OwnedRep and width premises.

Selected bounds: argument capture48; record capture96; load setup2A+3635; cursor/recordLoad2A+110; complete transfer load6A+7380. Complete dual/transfer charges sum the actual selected subprocedure costs and original query/unlink visit bounds on the actual source states. A is the existing native-call allowance. Host dispatch/Boolean packaging, source/AST construction, allocation/lifetimes and latency remain outside these counts; whole-update expected time and simultaneous RAM remain open.

Exact failed/passing sources, compiler/type/allowed-axiom logs and unchanged resource receipts are retained. Frozen runtime definitions, theorem interfaces and costs remain; repairs are proof-only. Shipped Python, manuscripts and runtime tables were unchanged.

Remaining obligations:

- Compose actual counter-zero transfer batch, scheduled put/erase and migrating/single core dispatch, then the same Core/Step/initialized History.
- Instantiate initial physical bank/bootstrap and reachable representation.
- Finish finite stored controller/code/source ownership and count host dispatch, Boolean packaging and source/AST construction.
- Prove allocation, lifetimes and simultaneous allocated RAM.
- Close graph expected time, ordinary BFS and both corrected manuscript claim ledgers.
- Run fresh whole-source/imported-kernel audit and reproducible CI; prepare public artifact, referee and Palomar submission.

[Itemized ledger, exact hashes and executable-definition inventory](R11_dual_transfer_progress_867.json). Final whole-source/imported-kernel and complete-paper gates remain open.
