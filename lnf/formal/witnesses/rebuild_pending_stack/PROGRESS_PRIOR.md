# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn63, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildEnterClock_existingTupleFrame and sourceRebuildPre_existingTupleFrame: actual entry clock and native/sorted allocation protect old private12 tuple ownership/payload. Closed sourceRebuildPrepare_existingTupleFrame: compose actual fresh/resume branches without an AFTER premise.

Closed sourceRebuildExitClock_existingTupleFrame: actual interval mutation protects private12 tuple by role separation; reverse write frames its array. Closed sourceRebuildScan_existingTupleFrame: induction on actual finite native scan protects old tuple ownership/payload through arbitrary skip transitions, descent and exhaustion. Actual next histories transport storage and succ-field binding; updated native cursor contents supply the induction hypothesis.

Domain: BEFORE typed/owned private12 tuple; exit/scan also maintained backend storage; scan requires private2 stack ownership, typed private11 active cursor and actual succ-field receiver binding. No desired AFTER/frame or SourceOuterMemory premise, replay or new physical layer. Fixed-vertex scope; finite normal execution, termination open.

Acceptance met for five-root dependency batch. Lean4.35.0-rc3 final focused pass: 1 compiled/437 exact cache hits. First two attempts exposed intermediate heap inference and unreduced structure projection in an attribute frame; corrected. Logs/SHA archived witnesses/rebuild_scan_tuple_frame; recursive binding preserves predecessors.

Controller boundary c850a79a97e7: 1171 sources/9100 roots, healthy. Queue refreshed from hash-matching immutable ledger. Five new roots WIP pending trusted capture/controller audit; whole statuses unchanged.

Next sourceRebuildPendingStack_pop: define actual pending tuple/cursor invariant; decompose reversed-list pop and use private2/private12 separation to derive popped node/pre and surviving prefix from BEFORE facts. Then derive cursor distinctness and global pending frontier through actual prepare/scan/while; compose enumeration/exhaustion for sourceWholeRebuild_realRowCoverage.

Residual: global frontier/row coverage; Jungle/parent/clock correspondence; caller/sorted traversal; remaining12; whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.
