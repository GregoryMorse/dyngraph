# Complete CPU owned unlink composition

Lean `leanprover/lean4:v4.35.0-rc3` checked **46 new named statements**, giving **855 statements / 170 named modules / 925 dependency modules** in this public-module development.

| Completed component | Check | New statements |
| --- | --- | --- |
| bank_frame | 843 | 8 |
| materialized | 844 | 22 |
| owned_unlink | 846 | 5 |
| protected_unlink | 847 | 11 |

The actual caller now executes all 29 materialized input slots, the complete original bank unlink and the return-counter moves. Its result refines the original `OwnedUnlink.reference`, carries full CPU bank, physical-control, Cache and saved-input representation, and establishes actual typed zero depth. The selected bound is **5A + 9400 + (3A + 9682) visits**.

Every incoming observation and intermediate Valid invariant is constructed from execution. The callable bank runtime takes only stored CPU state and proof-only readiness; it does not choose semantic inputs or reference states. State and measured-charge equalities connect it to the original checked bank procedures. Both original clears, both destination banks and arbitrary key operands are retained. The weak bank frame allows depth to change during descent/unwind while preserving saved input, counters, incoming words and limit.

The complete protected call additionally composes the original refresh ingress/portsLoad/refresh callbacks and both savedCode/resavedCode variants followed by pop. It refines the original `OwnedProtectedUnlink.reference`, preserves saved input and actual typed zero, with selected bound **7A + 16619 + (3A + 9682) visits** on the saved/refreshed source state. Complete refresh costs at most **2A + 3635**.

A is the existing native-call allowance. These are selected prepared CPU-operation counts along actual intermediate states. Host control, source/AST construction, allocation/lifetimes and latency are outside the literal counts. This does not establish the whole-update expected-time or total-RAM theorem.

Proof repairs preserve each component's first-frozen runtime definitions, theorem interfaces and bounds. Exact failed/passing sources, compiler logs, literal types, allowed-axiom reports and resource receipts are retained. No limits were raised. Python, manuscripts and runtime tables were unchanged.

Remaining work:

- Compose fixed plant/close, captured first key, Found and complete erase branches.
- Compose the same Core/Step/initialized History and initial physical bank/bootstrap.
- Finite stored controller/code/source ownership and all source/AST preparation costs.
- Allocation, lifetimes and simultaneous allocated RAM.
- Graph expected time, ordinary BFS and both manuscript claim ledgers.
- Fresh whole-source/imported-kernel audit, reproducible CI, public artifact, referee and Palomar submission gates.

[Exact ledger, source/results hashes and runtime inventory](R11_owned_unlink_progress_847.json). Final whole-source/imported-kernel acceptance and both complete papers remain open.
