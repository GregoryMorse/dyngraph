# R01 turn265: actual UF header/type writes and work loop

Exact claim: sourceUfSweep_headerRunMemory derives private closure relative to
original state and body scratch freshness through actual header, including
comprehension find calls, SELF removal/type write, REDUCIBLE type write and
nested worklist/predecessor loops. sourceUfSweep_seedHeaderMemory immediately
composes SAME chronological actual prefix so lp/types freshness is derived,
not a supplied result. Both normal and ValueError escape paths retain old objects
and owners and live storage; newly referenced objects remain original-state fresh.

Domain: general header theorem uses BEFORE SourceOfflinePrivateMemory and original
lp/types freshness. Composed root takes only ordinary BEFORE StorageLive, actual
prefix and actual header starting at prefix endpoint. Every guard reads current
heap; native operations and finite loop transitions supply the trace. No desired
AFTER memory/frame/contents/owner/domain/unchanged-state, SourceOuterMemory, or
whole-run oracle. False verdict denotes UF raise ValueError, never a boolean
return. Semantic LNF correctness and termination are not conclusions here.

Source review: UF has extra not-zprime-in-worklist guard absent from the offline
verdict algorithm. We model exact short-circuit membership/body, prime!=head,
work membership and conditional add in UF-specific enqueue/scan/work relations.
No assumption that offline whole loop is identical or idempotence shortcut.
Find/comprehension and low-level native find/set/read primitives are reused;
actual SELF=3 and REDUCIBLE=1 native integer writes appear in order. Scratch
allocations derive body/work original-state freshness; constructor-derived private
closure ensures find mutations target private item refs. Induction on actual UF
predecessor scan/work-loop retains closure through all steps and escape.

Acceptance: focused Lean4.35.0-rc3 passed, 1 compiled/529 exact cache hits. First
attempt needed explicit empty-set allocation object; source review then added
exact UF work guard/relations. Second omitted work argument in guard applications;
third supplies it. Both failed sources/logs preserved. Two roots registered for
trusted capture/controller audit. Finite binding checks original/prepared header
statements/whole while AST, constants, exact DSU find/internal-find and DFS
BackEdge/Ancestor/range_subsetof helpers, source hashes before/after, and explicit
unmodeled outer skip/union/result ASTs. Recursive prefix gate remains pending
preserved256MiB failures; finite leaf cannot clear it. No runtime, checker, guard,
resource change or whole row promotion. Live metadata typo names actual previous
SourceUfSweepSeedDsuPrefixRun; immutable prior evidence remains unchanged.

Next sourceUfSweep_outerRunMemory binds loopParent[z]=w followed by ordered union
on actual body enumeration, reverse-index traversal/skip, then composes prefix and
header closures on SAME run. Outer/result tuple, rebuild receiver field writes/
counters, chronological initializer/fixed-vertex callers and other rejection paths
remain. Whole D3 still needs all jungle/tree/interval/reverse fields and current
semantic-node correspondence. R01/snapshot_binding partial; semantic loop correctness,
D1/D2, repair/caller, totality and physical/cost separate; both papers incomplete.
Correction prepared/unapplied, general restoration false; Goal active. Prior proofs,
frozen sources and audited witness retained.
