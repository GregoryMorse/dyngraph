# R01 turn267: actual UF normal return and caller storage

Exact claim: sourceUfSweep_returnMemory composes SAME actual successful UF
traversal and native return-tuple allocation, deriving original-state private
closure and freshness of parents/types/lp/forest/tuple. sourceUfSweep_returnTuple
derives exact lp/loopParent/looptype reference order and actual native private
role. sourceUfSweep_returnCallerStorage preserves full ordinary caller DFS/graph
storage through SAME complete normal sweep, using the existing frame theorem.

Domain: memory root takes ordinary BEFORE StorageLive and actual normal run.
Caller root takes ordinary BEFORE CallerGraphStorage and SAME run. Tuple root
needs actual run alone. No desired AFTER state/storage/contents/ownership/frame/
domain, SourceOuterMemory, or oracle. Prior traversal models ValueError escape;
this return relation requires true traversal, so no fabricated exception tuple.
Existing native object model represents immutable tuple values by array objects,
consistent with prior DFS return/unpack modeling. No semantic LNF-correctness,
termination, physical allocation or cost conclusion follows from these roots.

Acceptance: focused Lean4.35.0-rc3 passed first attempt, 1 compiled/531 exact cache
hits. Three roots registered for trusted capture/controller audit. Finite binder
reuses exact unchanged outer leaf, checks original/prepared final return AST,
source hashes before/after and exact Lean source/root hashes. Recursive source
binding gate remains pending preserved256MiB failures; this finite leaf cannot
clear it. No whole row promotion or source/checker/limit changes. Original source,
prepared correction, kernel witness and existing proofs retained.

Next sourceUfRebuild_sweepResultFields binds actual evaluated sweep arguments,
SAME normal return, tuple unpack and actual receiver lp/loopParent/looptype writes.
Then Counter/loopcounts/work/last_size/rebuilds suffix. Other rejection paths,
chronological fixed-vertex callers/initializers, current jungle/tree/interval/
reverse semantic-node correspondence and semantic loop correctness remain.
D3/R01/snapshot_binding partial; D1/D2, repair/caller, totality, physical/cost and
both papers incomplete. Correction prepared/unapplied; general restoration false.
Goal active, all proof gates preserved.
