# Unlink proof card 782–787

All six attempts are terminal and their exact sources and complete compiler
logs have been retrieved. **No complete component passed and no new statements
are credited.** The passing baseline stays at attempt 778: 631 named statements,
119 named modules and an 874-module dependency closure. The whole-paper goal
remains active and incomplete.

The abstract branch-erasure proof added in attempt 784 resolves the earlier
erasure errors. Attempts 784–787 report only kernel recursion at
`CPUUnlinkAdvance.correct_cost`; `CPUUnlinkRound` is consequently skipped. The
Leaves and FlowRefinement modules compile in these incomplete builds. Named
type/allowed-axiom checks for the whole candidate and the imported-kernel gate
have not been reached. These checks do not justify a verified unlink round.

The unsuccessful transfer variants were whole-state rewriting, abstract
equality transport, explicit generalization of both results, and rewriting only
RAM memory equality. Further cosmetic variants need diagnostic evidence first.
Runtime definitions, original theorem headers, cost targets, toolchain and
resource/proof limits were preserved. No manuscript, Python implementation or
runtime table changed.

The next card starts by separating two possible causes: normalization of the
declaration's type and conversion within its proof. It will check identity
probes of the exact failing statement type and separate cost/memory projections
using the successful source prefix. Such diagnostic statements provide no
paper-proof credit. The actual failing theorem and all audit roots stay in the
candidate. The result will determine where a checked proof/interface split is
needed, with equivalence to the original algorithm retained.

All six full deliverables survive into card 788–793. Actual unlink round and
fuel, depth/descent, resume/unwind, full unlink, enclosing controller/history,
initial representation, stored controller/code ownership, allocation/lifetimes,
simultaneous RAM, graph expectation, ordinary BFS, both manuscripts and final
whole-source/kernel/CI/public artifact/referee/submission gates remain open.

The machine-readable review, exact hashes and compiler diagnostics are in
[R11_public_card_review_782_787.json](R11_public_card_review_782_787.json).
