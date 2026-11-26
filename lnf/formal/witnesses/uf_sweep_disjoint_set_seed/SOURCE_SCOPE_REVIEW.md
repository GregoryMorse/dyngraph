# R01 turn261: actual UF sweep DSU constructor

Exact claim: actual graph.DisjointSet(pred.keys()) produces a fresh lp receiver
and forest, retains its native djs_forest reference, and preserves all prior
objects, predecessor registry/dictionary and maintained backend storage.
The row corollary preserves both previously seeded parent/type dictionaries.

Domain: ordinary BEFORE maintained storage and predecessor registry plus actual
SourceUfSweepDsuCallRun. The call reads current predecessor dictionary keys and
executes existing SourceOfflineDsuConstructorRun, which allocates self and
forest, assigns the field, and executes actual item initialization/writes.
The row corollary additionally uses ordinary BEFORE dictionary reads. No AFTER
contents, storage, unchanged frame, key equality or SourceOuterMemory premise.
The actual constructor uses its ordinary non-None iterable path. Logical private
roles are those of the existing constructor; no old object is retagged.

Proof: induction over actual item initialization retains the receiver forest
field through existing item and native dictionary-write attribute frames.
Existing constructor memory derives prior object/owner preservation. Existing
caller-storage transport derives backend and predecessor registry after the
call. Existing receiver-owner theorem derives lp ownership; closure plus actual
field read derives forest freshness. Prior row reads transport along the derived
object frame. Actual call-state predecessor dictionary and constructor key list
are retained together, without assuming a desired result key domain.

Acceptance: changed target passed Lean4.35.0-rc3, 1 compiled/525 exact cache hits.
First attempt exposed an unresolved intermediate heap placeholder; the repair
names actual transition states. Failed source/log retained. Two roots registered
for trusted controller capture/audit. Finite leaf checks original/prepared actual
call AST and graph.py constructor/item constructor ASTs; whole source hashes
match before/after. Reuses prior seed binding unchanged; records unmodeled sweep
suffix. It does not discharge the preserved recursive256MiB source gate.

Residual: sourceUfSweep_disjointSetRows must derive per-key forest entries and
item value/key, parent/self and rank/zero from actual initialization induction.
Current theorem reads actual call-state keys; equality to earlier seed-state keys
requires chronological prefix composition. No full DSU correctness or sweep loop
result is claimed. Then sweep loop/results, rebuild counters, chronological
initializer/caller histories, scratch/layout and other rejection paths remain.
Whole D3 still needs all jungle/tree, interval and reverse fields plus current
semantic-node correspondence. D1/D2, accepted repair/caller, totality and physical/
cost separate; both papers partial. Correction prepared/unapplied, general
restoration false; Goal active. No runtime/checker/guard/cap change or row promotion.
