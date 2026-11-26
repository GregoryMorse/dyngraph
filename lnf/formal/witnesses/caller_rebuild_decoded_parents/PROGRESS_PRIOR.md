# Current proof state — 2026-10-12

Goal active/incomplete; R01 turn109; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.

Closed: Actual preparation preserves the parent value-label domain through visited insertion, interval/reverse writes and native/sorted iterator allocation. Actual next, exit-clock and finite scan steps preserve it; actual descent uses the active semantic parent label. Actual finite native while derives each active parent from executed popped semantic pending rows, obtains prepared cursor provenance and composes scan/recursive invariants. No AFTER parent-label range or per-child range oracle is supplied.

Exact domain: Fixed-vertex native rebuild dependency. Preparation/scans use BEFORE maintained storage and parent label domain; scans use an actual BEFORE virtual_root label read and active semantic parent. Native while additionally uses BEFORE graph input reads, actual root-list values/owners, visited/pending rows and semantic cursor provenance, and succ/root field reads. Every active label is obtained from the actual popped row. Whole setup/seed initialization and caller parent decoding remain to compose; no SourceOuterMemory or paper Jungle equality is assumed.

Acceptance met for actual preparation/scan/native while preservation; whole caller decoding and paper correspondence remain open. No whole-scope promotion.

Focused Lean4.35.0-rc3 passed both targets, 1 compiled each/498 and 499 cache hits. Rewrite syntax and heap projections fixed in prepare/scan attempt2. Three logs/SHA retained; nine roots and versioned binding registered for trusted capture/controller audit. Existing cache reused.

Controller boundary b4193e3f0279 verified 1225 sources/9303 roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.

Residual and exact next lemma: Next sourceWholeRebuild_parentPayloadLabelDomain: initialize the proved parent domain from actual Tree/clock seed, derive virtual_root/succ reads from constructor attributes, reuse actual setup/seed pending rows and root enumeration, compose native while and return allocation. Bind actual registration/chronological caller and decode integer native parent rows as real-or-virtual semantic nodes, yielding sourceRedSeqRegistration_wholeRebuildDecodedParentMemory. Semantic Jungle/parent/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.

Next tactic: follow sourceWholeRebuild_scopedChildPayloadLabelDomain setup/seed bookkeeping. Use sourceBackendSeed_parentPayloadLabelDomain, constructorAttributes for root read, sourceRebuildWhile_parentPayloadLabelDomain, then allocate using the maintained final tree attributes.
