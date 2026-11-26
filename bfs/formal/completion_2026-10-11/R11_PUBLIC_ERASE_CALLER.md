# Complete CPU erase and two-bank caller

Lean `leanprover/lean4:v4.35.0-rc3` checked **47 new named statements** in 16 modules. This incremental development now contains **902 named statements / 186 named modules / 941 dependency modules**.

| Completed proof obligation | Check | New statements |
| --- | --- | --- |
| Fixed plant/close, materialized body and return counters | 851 | 10 |
| First-key load and saved-input capture | 851 | 7 |
| Both Found tails and actual first/second protected unlink | 851 | 4 |
| Complete Inside search, all guards, missing/singleton/replacement branches | 851 | 11 |
| Outer stored-frame hash and complete erase with direct RAM core/counter outcomes | 856 | 8 |
| Selected-counter hash, complete control erase and sequential two-bank erase | 856 | 7 |

The actual CPU pipeline now composes fixed plant/close, first-key capture, both Found tails and every Inside branch: search, missing query, tail load, missing load, context counters, last-element test, protected unlink and replacement. Plant hashes fuel; erase hashes value. Capture changes the saved input exactly where the original procedure does.

The outer stored-frame hash and the distinct selected-counter hash are both checked. Complete ordinary erase refines the original `OwnedErase.reference` and `outputInput`; complete control erase refines `OwnedControlErase`. Sequential false-bank/true-bank calls use the actual intermediate state and saved input and refine `(PhysicalControl.eraseBoth ...).state`. Direct consequences identify the stored core with `PhysicalErase.erase` and the actual CPU head/live words with `eraseOutcome.heads/lives`.

All incoming RAM observations and intermediate Valid invariants are constructed from execution. Initial full CPU-bank, physical-control, Cache and saved-input representations and the original word-width premise remain. Executable definitions receive stored CPU state, operation parameters and proof-only readiness; they do not choose semantic input/reference states.

Selected counts include the executed preparation, leaf programs and callbacks: fixed plant/close are bounded by 6A+7910 and 6A+7476, first-key capture by 48, and each hash preparation by 2A+4069. Complete erase bounds sum checked subprocedure charges and source query/unlink visits on the actual intermediate states. A is the existing native-call allowance. Host branch dispatch, source/AST construction, allocation/lifetimes and latency are outside these counts; this is not the whole-update expected-time or total-RAM theorem.

Exact sources, failed and passing compiler logs, literal statement/allowed-axiom reports and resource receipts are retained. Proof repairs preserved executable definitions, proposition types and bounds. One proof-only readiness declaration was changed from def to theorem with its exact type and body preserved, as required by Lean. That classification accounts for one of the 47 named statements; the other 46 are new statements. The exact correction is separately reviewed and checked against the first-frozen source. No resource limits, shipped Python, manuscripts or runtime tables changed.

Remaining obligations:

- Compose single/dual acceptance, metadata/frame finishing and the same Core/Step/initialized History.
- Instantiate the initial physical bank/bootstrap and reachable representation.
- Finish finite stored controller/code/source ownership and count host dispatch and source/AST construction.
- Prove allocation, lifetimes and simultaneous allocated RAM.
- Close graph expected time, ordinary BFS and both corrected manuscript claim ledgers.
- Run fresh whole-source/imported-kernel audit and reproducible CI; prepare public artifact, referee and Palomar submission.

[Itemized ledger, exact hashes and executable-definition inventory](R11_erase_caller_progress_856.json). Final whole-source/imported-kernel acceptance and both complete papers remain open.
