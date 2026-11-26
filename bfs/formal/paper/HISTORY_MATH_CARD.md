# D2/D3: same stored cached/all-entry initialized histories

Necessary S02.termination/S03.cost/S03.maintenance dependency of
`LEX:thm:correct`, `LEX:thm:complexity`, `LEX:extra:cache`,
`LEX:extra:registration`, `LEX:extra:mixed_sequences` and `LEX:lem:noop`.
Use the author's mathematical pseudocode/ADT scope and existing operation
laws. The exact dictionary expected-cost instantiation remains a separate
unproved part of D2/D3; this card must not claim it from request counts.

Entry: D1 activemath 03, suffixmath 04, preserved 605-module entry and seven
whole-claim closures. Reuse the existing cached walks/normalization,
registration, dispatcher guards, initializer and growing correctness.

Target: put `PaperActiveStored.update` INSIDE the cached caller, actual
register/insert/delete API and finite-history execution. API actions contain
no supplied adjacency functions. Read the actual stored old arc for guards;
compute both edited graph indices and every neighbor view internally. Handle
registration of new endpoints, absent-endpoint deletion, inert edits and
standalone/repeated registration. Derive successor/predecessor laws from
the edited graph representation, not an external input or desired next state.

Prove cached active equivalence and complete client-volume replacement;
derive the returned cache and graph/BFS joint invariant from the OLD model.
Then prove complete all-entry preservation and client volume in the exact
existing per-update suffix/degree budget. Finally prove every finite raw API
action list has an actual initialized execution, its returned state is unique,
every execution has the final graph/BFS/cache invariant, and initialization
plus summed scalar-word/plain-request volume is bounded by the computed
initial-work and per-step budgets. Derive every next invariant and termination
by finite-list induction. Do not supply a correct next state, terminating call,
scan multiplicity, request trace or algorithm cost as a contract.

Use minimal import closure, pinned wordclients 06 import-closed reuse and
the unchanged request-v2 source/type/axiom/fresh imported-kernel driver.
Freeze algorithms and statement text before submission; at most six
submissions per unchanged approach, then substantive review. Preserve
Lean 4.35.0-rc3, guarded local runner, remote 8 GB/no swap, all line limits,
source recovery, first/final source-only freezes and exact middle deltas.
Commit BFS-only work and retire verified duplicate metadata/failed objects.

Expected dictionary time, global finite word/address domains, simultaneous
model space, corrected component accounting, ordinary BFS and S08 stay open.
No Python/compiler/ABI/host-allocation proof is required or introduced.
