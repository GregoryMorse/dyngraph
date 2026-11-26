# R01 turn266: actual UF outer traversal, parent writes and ordered unions

Exact claim: sourceUfSweep_outerRunMemory derives private-memory closure through
actual reverse-index traversal, current-heap head read/skip, exact UF header,
actual body enumeration and native loopParent[z]=w followed by ordered lp.union.
Includes normal completion and ValueError escape. sourceUfSweep_traversalMemory
immediately composes SAME actual seed/DSU prefix, deriving original-state freshness
of parents/types/lp/forest from ordinary BEFORE StorageLive.

Domain: general outer root uses BEFORE SourceOfflinePrivateMemory and original
parents/types/lp freshness. Traversal root has ordinary BEFORE StorageLive and
actual chronological run only. Native reverse dictionary key order is reversed;
head and skip guards read current heap at each step; body enumeration follows
successful header; parent write precedes ordered union on the same heap/owners.
Induction on actual union rows and outer run reuses native dictionary-write,
ordered-union and exact UF-header private-closure lemmas. Rejection exits directly
from header, without executing remaining union rows or traversal. False models
raise ValueError, never a boolean source return. No AFTER state/frame/content/
ownership/domain equality assumption, SourceOuterMemory or semantic oracle.

Acceptance: first focused Lean4.35.0-rc3 build passed: 1 compiled/530 exact cache
hits. Two roots registered for trusted checkpoint/controller audit. Finite binding
reuses unchanged exact UF header leaf, checks original/prepared actual reverse
for-loop target/iterator, head/skip statements, exact union-body AST including True,
actual graph.py union template, hashes before/after and unmodeled return AST.
General induction, not finite replay. No source/checker/resource change and no
whole ledger row advance. Recursive source gate remains pending preserved256MiB
failures; finite leaf cannot discharge it. Originals and UF witness preserved.

Next sourceUfSweep_returnMemory binds the actual normal-path return tuple and
caller storage preservation, then rebuild receiver result fields/counters.
Chronological fixed-vertex callers/initializer histories, other rejection paths,
current jungle/tree/interval/reverse and semantic-node correspondence, semantic
loop correctness remain. D3/R01/snapshot_binding partial. D1/D2, repair/caller,
totality, physical/cost and both papers incomplete. Correction prepared/unapplied;
general_restoration_proved=false. Goal active; all existing proof gates retained.
