# Complete CPU owned/control insertion and single acceptance

Lean `leanprover/lean4:v4.35.0-rc3` checked **38 new statements in 12 connected modules**. The incremental public-module development now contains 960 named statements / 205 named modules / 960 dependency modules.

| Completed obligation | Statements |
| --- | --- |
| Preserved caller frame through guards, mutation and every put branch | 10 |
| State-only bank put with state/charge equality and framed result | 4 |
| Original owned payload load/copy and actual payload RAM observation | 7 |
| All29 selected input slots plus payload preparation and actual incoming RAM | 4 |
| Complete raw/recorded and raw-control/control insertion | 8 |
| Returned-packet guard and complete single insertion/acceptance/finishPut | 5 |

The existing CPU put now has its full caller frame proved across actual guards, insert, overwrite, refusal, save/query, payload store and bank return. These proofs preserve the original limit, counters, depth, incoming and owned slots. The existing generic branch composition is instantiated with actual framed leaf results. The bank runtime reads stored state; state and measured-charge equations identify it with the original checked bank put for every observed input.

The owned caller executes all 29 selected input slots and the original payload load/copy, constructs both incoming and payload RAM observations, and invokes that same bank operation. Raw insertion, return-counter-recorded insertion, refreshed raw-control insertion and refreshed control insertion all refine their original physical references. Complete single insertion then tests true.answerTag of the returned packet, finishes/captures the single frame and establishes the original saved-input result and acceptance Boolean. Direct consequences identify stored core/frame with finishPut.

Selected bounds: original payload preparation 56; complete29-slot/payload preparation1448; return-counter recording96; refresh2A+3635; returned-packet guard117; single frame/capture A+3584. The original bank put branch/query-work bound is retained. Complete caller bounds sum actual selected charges on the real intermediate states. A is the existing native-call allowance. Host dispatch/Boolean packaging, source/AST construction, allocation/lifetimes and latency remain outside these counts. No whole-update expected-time or simultaneous-RAM claim is made.

All incoming, payload and next Valid premises are proved from execution under the original initial bank/Core/control/Cache/OwnedRep and word-width hypotheses. There is no desired-result/cost/preservation contract and no semantic input/reference selection in executable definitions. Exact failed/passing sources, literal types, allowed-axiom logs and unchanged resource receipts are retained. Frozen runtime definitions, theorem interfaces and costs remain; repairs are proof-only. Shipped Python, manuscripts and runtime tables were unchanged.

Remaining obligations:

- Compose actual dual success/after-put acceptance and full single/dual Core dispatch, then the same Core/Step/initialized History.
- Instantiate initial physical bank/bootstrap and reachable representation.
- Finish finite stored controller/code/source ownership and count host dispatch, Boolean packaging and source/AST construction.
- Prove allocation, lifetimes and simultaneous allocated RAM.
- Close graph expected time, ordinary BFS and both corrected manuscript claim ledgers.
- Run fresh whole-source/imported-kernel audit and reproducible CI; prepare public artifact, referee and Palomar submission.

[Itemized ledger, exact hashes and executable-definition inventory](R11_owned_put_progress_866.json). Final whole-source/imported-kernel and full-paper gates remain open.
