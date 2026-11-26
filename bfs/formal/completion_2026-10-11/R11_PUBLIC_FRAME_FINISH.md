# CPU frame finishing and complete single erase

Lean `leanprover/lean4:v4.35.0-rc3` checked **20 new statements in seven connected modules**. The incremental public-module development now contains 922 named statements / 193 named modules / 948 dependency modules.

| Completed obligation | Statements |
| --- | --- |
| Actual incoming-to-owned copies | 4 |
| Current-register source reads and complete capture | 2 |
| Actual frame preparation,19 load moves and all three callbacks | 6 |
| Frame installation followed by capture of its actual result | 2 |
| Dual installation/capture, normalization/capture and direct stored core/frame | 3 |
| Complete single erase, frame finishing, saved input and acceptance | 3 |

The state-only CPU path now executes all 29 current-register reads into incoming slots and all 29 incoming-to-owned copies. Its saved input describes the current physical core after execution. The original frame plans and all 19 load moves feed the normalize, single and dual caller callbacks; every incoming observation and next Valid invariant is derived from the actual result.

Frame/capture is composed into dual finishing in the original dual/capture/normalize/capture order. Complete single-bank erase now calls the checked control erase and single-frame/capture path, preserves the exact original saved-input result and returns the original acceptance Boolean. Direct consequences identify stored core and returned frame with the original finishDual and finishErase outcomes. Initial full CPU-bank/control/Cache/OwnedRep hypotheses are retained.

Selected bounds: copies 232; complete capture 1624; frame A+1960; frame/capture A+3584; dual finishing 2A+7168. Complete single erase adds its actual control-erase bound to A+3584. A is the existing native-call allowance. These counts include executed reads, writes and callbacks. Host dispatch and Boolean packaging, source/AST construction, allocation/lifetimes and latency remain outside the counts. They do not establish whole-update expected time or simultaneous RAM.

The first source failed to parse a multiline record field. The exact separately reviewed repair adds grouping parentheses around the same run expression; the frozen operands, operation order, proposition types and bounds remain. Further repairs are proof-only. Exact failed/passing sources, logs, literal types, allowed-axiom reports and unchanged resource/toolchain receipts are retained. Python, manuscripts and runtime tables were unchanged.

Remaining obligations:

- Compose actual owned raw/control put and single/dual acceptance with the checked frame finishes, then the same Core/Step/initialized History.
- Instantiate initial physical bank/bootstrap and reachable representation.
- Finish finite stored controller/code/source ownership and count host dispatch, Boolean result packaging and source/AST construction.
- Prove allocation, lifetimes and simultaneous allocated RAM.
- Close graph expected time, ordinary BFS and both corrected manuscript claim ledgers.
- Run fresh whole-source/imported-kernel audit and reproducible CI; prepare public artifact, referee and Palomar submission.

[Itemized ledger, exact hashes and executable-definition inventory](R11_frame_finish_progress_859.json). This is incremental source/type/allowed-axiom evidence; final whole-source/imported-kernel and complete-paper gates remain open.
