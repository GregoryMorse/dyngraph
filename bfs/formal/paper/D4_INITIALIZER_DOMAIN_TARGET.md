# Completed exit: initialized numeric domains

Accepted in [initializeddomainfinal 02](INITIALIZED_DOMAIN_ACCEPTED.json):
680 modules / 3,353 exact statements / 11 new results, with fresh source,
type, allowed-axiom and imported-kernel checks under Lean 4.35.0-rc3.
[Progress and remaining obligations](INITIALIZED_DOMAIN_PROGRESS.md).
The target below records this completed proof task, not another open gate.

This finishes existing D4 item 1, not a new major obligation. Claim anchors:
`LEX:thm:complexity`, `LEX:complexity:probability`,
`LEX:extra:mixed_sequences`, `LEX:extra:registration`. Use the global
raw-history domain result without reopening its proofs or primitive laws.

Freeze a literal initialized-history target before helper proofs: retain every
conclusion of `PaperRawHistoryMean.initialized_correct_mean`; replace its
`Safe`, initializer word-room and dictionary-room premises with a proved bound
from the input graph, row records, universe and finite action list. Valid input
graph/row ADT representations and word-sized input labels remain explicit.
No next state, future record lengths, visit count, total cost or space is supplied.

Use an input record bound R and actual input adjacency counters. A candidate
initial envelope is their sum plus `65536*initialVolume+256`; prove it or correct
it before claiming an instance. Necessary dependencies are limited to:

1. Reuse `PaperInitializerDomains.search_counters`,
   `PaperGlobalDomainGrowth.normalize_counters` and
   `PaperInitializerSource.machine` for the actual certificate/slot counters.
2. Reuse the existing discovery-row frontier law and
   `PaperInitializerSource.tree` for the initialized tree counters. No new tree
   implementation or field encoding is required.
3. Bound `initialFootprint` directly from the input records and its literal
   definition. Reuse `PaperInitializerMean.correct_mean` for returned records;
   its existing bounds are conclusions, not new hypotheses.
4. Derive the initializer's own word/dictionary margins using the finite row
   and degree bounds, then substitute the proved global `Safe` into the exact
   initialized theorem. Display an input-computable polynomial word choice.

Exit requires a fresh complete source/type/allowed-axiom/imported-kernel audit
of this composition. Keep the six-submission/review rule and existing resource
safeguards. Retire verified duplicate diagnostics and commit BFS only.
Simultaneous mathematical storage, corrected components, ordinary BFS and S08
remain the other existing work; this card introduces no host-runtime gate.
