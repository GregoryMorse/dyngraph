# Current proof state — 2026-10-13

Goal active/incomplete; R01 turn154; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.

Closed: Seven roots derive fresh-child exclusion from initialized visited rows, distinct prefix and active-node exclusion on pop, and uniqueness of the two-row descent append. Actual setup/seed produce a singleton distinct stack. Executed native scan preserves uniqueness through skips, descent and exit together with the constructed-key frontier; executed pop/preparation retain the exact distinct prefix.

Exact domain: Native order=None rebuild, fixed-vertex scope. Actual owned pending tuples/cursors, BEFORE initialized visited rows, distinct stack and active-node exclusion for scan; fresh child exclusion is derived from the executed visited guard. Setup/seed needs BEFORE StorageLive. No desired AFTER uniqueness, unchanged AFTER heap or SourceOuterMemory premise. This batch supplies local seed/transition dependencies; whole-loop uniqueness is not yet derived.

Acceptance met for local pending-node uniqueness transitions; whole-loop propagation remains open. Focused Lean4.35.0-rc3 passed the changed target; all attempt logs/SHA retained. Seven roots/versioned binding registered for trusted capture/controller audit. No whole-scope promotion.

Controller boundary 67265fec675e verified 1318 sources/9556 roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.

Residual and exact next lemma/tactic: Next sourceRebuildPendingStack_rows_eq: derive equality of row lists from two pending-stack observations on the same actual heap using equal encoded tuple addresses and deterministic tuple reads. Use it to identify the prepared prefix in constructedKeys_pop with popPrepareDistinct, then carry pending uniqueness through the actual while frontier and combine existing unfinished-post coverage for bracket induction. Interval_laminar, ancestry_intervals, reverse correspondence, sorted ordering, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.
