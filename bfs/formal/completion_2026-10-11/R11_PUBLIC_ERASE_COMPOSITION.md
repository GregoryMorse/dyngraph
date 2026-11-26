# CPU erase and caller-input composition

Lean `leanprover/lean4:v4.35.0-rc3` incrementally checked **73 new statements** in this work, bringing this public-module development to **809 named statements / 155 named modules / 910 dependency modules**.

| Completed proof work | Check | New statements |
| --- | --- | --- |
| Original erase search/location/load and three guards | 831 | 29 |
| Actual lookup/query/search full frame and seven owned-control frontend instances | 835 | 20 |
| Actual 29-slot CPU refresh and derived incoming RAM observation for both banks | 838 | 15 |
| Actual CPU post-erase head/live counter synchronization for both banks | 839 | 9 |

The original search, source-code order, location decrement, tail load, missing/loadMissing guards and final-slot comparison are preserved. Full CPU bank, CoreRep and Cache follow the actual calls. The actual fuel-decreasing lookup carries the saved input, counters, depth and limit frame; seven frontend instances transport it into the original physical-control and owned-input relation.

The original refresh plan is lowered to actual CPU moves and checked source programs. The state-only runtime executes all 29 slots. The final incoming RAM observation is proved for both banks, with at most **1392 selected primitive operations**. Its initial Valid invariant is constructed from the preceding checked Result; its output invariant is derived from execution. Initial physical-bank/bootstrap construction remains separate.

The actual post-erase counter program sources context.initialized and context.live, then copies them to the selected head/live counters. Both banks refine the original ContextCounters.run, preserve the saved input and establish the next Valid invariant, with at most **96 selected CPU operations**.

Other selected bounds: search A+743+(A+678) source-query-work; location112; load A+167; missing/loadMissing117 each; final-slot guard173; save1792. A is the existing native-call allowance. These measure selected prepared CPU operations, excluding host control, code construction and allocation; they are not latency or whole-update expected-time claims.

Proof repairs changed proof bodies and local reducibility hints only. Runtime definitions, theorem interfaces and bounds stayed fixed. All compiler/type/allowed-axiom logs and exact failed and passing source archives are retained. No limits were raised; Python, manuscripts and runtime tables were unchanged.

Transport metadata for checks835 and838 retained a generic legacy scope and omitted the review hash. Those frozen transports are preserved. The itemized ledger above states their corrected scope; literal theorem types, exact source hashes and frozen-interface checks supply the proof evidence. Subsequent transports bind their component reviews and specific scope.

Remaining work:

- Complete original erase success and missing branches and protected unlink/fixed calls.
- Compose the same complete Core/Step/initialized History and initial physical bank/bootstrap.
- Finite stored controller/code/source ownership and all preparation costs.
- Allocation, lifetimes and simultaneous allocated RAM.
- Graph expected time, ordinary BFS and both manuscript claim ledgers.
- Fresh whole-source/imported-kernel audit, reproducible CI, public artifact, referee and Palomar submission gates.

Next concrete proof targets:

- Carry the weak limit/counter/incoming/owned frame through the same CPUBankFront hashedAfter, both UnlinkEdges, initialized Unlink and complete BankUnlink. Reuse the checked inner weak frame; do not assume it or require unchanged depth.
- Instantiate generic CPUInputRuntime on the original OwnedUnlink plan and derive all incoming RAM slots. Lower CounterResult.profile using packet true nodeTag/fuel; it is distinct from the now-checked ContextCounters context initialized/live sources.
- Compose original OwnedRefresh/OwnedUnlink, save/pop ProtectedUnlink, captured first key, fixed plant/close and Found; then both missing paths and complete OwnedInside/EraseBoth/Core/Step/initialized History.
- Lower the original OwnedCaller.boot order: save limit, IncomingBuild all29, owned copies all29, ControlInit all4. Derive its initial owned/control invariant from the existing full bank/CoreRep/Cache; retain the separate physical-bank installation and graph-state initialization obligations.

This is incremental source/type/allowed-axiom evidence. Final whole-source/imported-kernel acceptance and whole-paper verification remain open.

[Exact progress, hashes and runtime inventory](R11_erase_progress_839.json).
