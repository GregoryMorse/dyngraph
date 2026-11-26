# R01 turn253: exact initialized graph memories

Exact claim: sourceUfInitGraphPrefix_graphMemory derives StorageLive after,
both SourceCallerRootGraphMemory objects and self.succ/self.pred/rejected_ops
reads at the actual UF initializer prefix endpoint. Each graph memory includes
its dictionary role, cell role, exact singleton dictionary contents/order and
empty native set contents. These imply the ordinary graph registries through
the already-proved sourceCallerRootGraphMemory_registry. Roles are the existing
graphDictionaryRole and graphSuccessorRole (including for predecessor rows),
not fresh ABI/runtime assumptions.

Domain: only ordinary BEFORE StorageLive plus actual SourceUfInitGraphPrefixRun.
No original receiver read, graph object, target ownership, AFTER frame/content/
read/storage, taggedNativeGraph retagging or SourceOuterMemory input. Native
integer root and ordinary native attributes remain the existing source domain.
The root ends BEFORE __init__ invokes _rebuild(). It does not assert that the
complete constructor or legal caller history already has these outputs.

Proof: root/factor writes preserve liveness. Actual successor set/dictionary
allocation establishes exact first graph memory. Attribute assignment to self
preserves native dictionaries/sets because attributes cannot alias those object
types. Existing allocation liveness/freshness preserves the first graph through
actual predecessor set/dictionary allocation, which establishes the second
memory. Subsequent pred and counter writes retain both memories and ownership.
The previous initializer-prefix root supplies graph fields and rejected_ops=0.
Private native set/frame and memory transport lemmas are internal proof tools;
no runtime constructor, source action or desired observation premise is added.

Acceptance: pinned Lean4.35.0-rc3 focused target passed on first attempt,
1 compiled/428 exact cache hits. One public root registered. Existing initializer
finite leaf products still match exactly: unchanged original/prepared constructor
AST, frozen sources, initializer prefix proof/source hashes and explicit unmodeled
trailing rebuild call. A focused manifest hashes this new proof module. Neither
finite check clears the recursive prefix binding gate with its preserved
256MiB failure. No full audit, source/checker/resource change or correction
application performed. Prior proofs, witness and baseline retained.

Next exact lemma: sourceWholeRebuild_observerAttributeFrame, through actual
SourceWholeRebuildRun setup allocations, fresh backend seed and sourceRebuildWhile
history. Use existing maintainedHistory_observerAttributeFrame for the loop;
derive seed/fresh attribute separation and preservation of the original observer
from actual native actions. The BEFORE graph registry and typed observer are
ordinary domains; do not retag the whole heap or supply an AFTER frame. Then
compose actual UF rebuild DFS/sweep/result/counter/size steps and legal fixed-
vertex history. Scratch/forest/DSU role origins and other rejection paths remain.

Whole D3 remains actual dfs.py NON-ADOPTING insertion and NON-TREE deletion
preserving every jungle/tree, interval and reverse-interval field. Constructor/
legal-history current reads and Jungle/clock/current semantic-node correspondence
are still partial. This necessary UF initializer domain support does not close
whole D3 or the caller. D1/D2, accepted repair/caller correctness, totality and
physical/cost are separate open tasks. Both papers incomplete, Goal active;
correction prepared_unapplied/general_restoration_proved=false.
