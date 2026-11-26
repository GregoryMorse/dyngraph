# Current proof state — 2026-10-13

Goal active/incomplete; R01 turn141; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.

Closed: Five roots define strict interval timestamp ceilings, preserve them through actual post-slot mutation, weaken the ceiling monotonically, and prove actual entry, exit and prepare transitions preserve all interval payload bounds at their resulting clocks.

Exact domain: Finite native clock primitives on maintained backend storage. Entry and exit write the input clock and conclude every stored pre/post timestamp is below input clock plus one; prepare concludes bounds at its actual nextTime. Existing BEFORE bounds and storage are induction invariants. No desired AFTER bound, SourceOuterMemory or Jungle premise.

Acceptance met for strict payload bounds through actual clock transitions. Focused Lean4.35.0-rc3 passed the changed target; all attempt logs/SHA retained. Five roots/versioned binding registered for trusted capture/controller audit. No whole-scope promotion.

Controller boundary bb32735716d6 verified 1285 sources/9444 roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.

Residual and exact next lemma/tactic: Next sourceRebuildNext_intervalPayloadBelow: use actual private11 native cursor ownership and interval-cell ownership to frame interval payloads across iterator advancement; compose descend, scan and sourceRebuildWhile_clockEntryBounds with actual time cases. Then derive parent_pre strictness and event uniqueness on the same caller layout. Jungle interval_valid, pre/post injectivity, laminarity, distinct events and ancestry_intervals remain open, as do sorted traversal, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates.
