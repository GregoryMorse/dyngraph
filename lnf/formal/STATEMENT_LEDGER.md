# LNF statement ledger and completion plan

Both LNF papers must be fully verified in Lean. The reducible paper is the
first job and the foundation for the irreducible job. The goal covers
mathematical statements, executable update correctness and termination,
exact rejection semantics, locality, costs, backend instantiation and
implementation refinement. Neither paper is complete.

The source snapshot is dated 2026-10-03. The [reducible ledger](REDUCIBLE_LEDGER.md)
contains 76 obligations: 32 manuscript declarations/algorithms and 44
unboxed jobs. The [irreducible ledger](IRREDUCIBLE_LEDGER.md) contains 111
obligations: 55 manuscript declarations/algorithms and 56 unboxed jobs.
The unlabelled deletion-side candidate-completeness theorem is included.
All sections, attached proofs, original statements and source locations
are fingerprinted in [claims.json](claims.json).

## What closes an obligation

A mathematical row closes only when its Lean statement has the same content
as the source, including every hypothesis, direction, update outcome,
boundary case and stated complexity conclusion. An exact statement review
and a successfully audited theorem root are required. A lemma that proves
one component gives a partial status for the full paper statement.

Definitions and invariants need faithful semantic representations and the
stated consequences or preservation theorems. A contract cannot be closed
by putting the desired backend theorem into a structure field. The generic
correctness proof may consume a contract, but full verification also
requires its concrete instantiation. Python comparison tests do not close
the refinement between the implemented routines and the proved programs.

All proof roots are kernel checked. No admissions, custom axioms or
unchecked execution proofs are allowed. Core logical assumptions are
reported per root. Finite kernel computation is appropriate for a stated
finite witness; a finite test universe is never substituted for an
all-orders theorem.

Experimental rows require exact workload/data provenance, count and table
arithmetic, and explicitly stated checking scope. Kernel-checkable trace
or arithmetic certificates must be distinguished from historical machine
measurements. Empirical statements cannot be upgraded to mathematical
correctness or asymptotic-cost theorems.

## Reducible work order

1. R0: finite real graphs; virtual-root jungles; interval ancestry and edge
   taxonomy; tree paths; subtree-restricted reachability; domination.
2. R1: total partition/collapse specification; direct and transitive
   membership; laminarity; header dominance; equivalence with classical
   reachable reducibility and the cited static forests.
3. R2: terminating full/overlay header climbs, NONE encoding, type/counter
   transitions, least predecessor closure and a finite set-worklist
   implementation with an exact semantic refinement.
4. R3: moved and affected sets, candidate completeness, outside-region
   rigidity, clearing/lift links, the overlay invariant, processing-order
   commutation and total clear-and-recompute repair.
5. R4: complete insertion and deletion drivers. Prove every dispatch branch,
   back/cross/forward/self behavior, deletion seed recomputation and shortcut,
   cache validity, enclosing-loop correction and bit-for-bit transactional
   rejection in both directions.
6. R5: change locality and operation counts on the same executable programs.
   Derive itemized, coarse worst-case and change-bounded results, including
   snapshots, global clearing, seed scans, pairwise ancestor tests and depth.
7. R6: discharge the DFS contract for the actual hybrid backend; verify
   caller snapshots and restores; refine all Lean programs and oracle
   semantics to the shipped Python routines.
8. R7: audit enumeration dependencies and evidence, unboxed claims and
   intermediate proof assertions, every source revision and the complete
   end-to-end theorem bundle. Run the reducible completion check.

The repair theorem proves the repair stage before the updated edge's own
remaining closure contribution. Insertion/deletion supply that contribution.
Keep these theorem statements separate to avoid a circular correctness
argument. The classical part of deletion monotonicity also remains
separate from the acceptance corollary, which depends on full deletion
correctness.

The current R1 development proves the static collapse's complete
mathematical output semantics: representative freshness, partition/subtree
invariants, representative-only entries, internal processed back edges,
exact stored-body reconstruction, first parent assignment, SELF emptiness,
exact types, dominance and laminarity. It also proves acceptance and
rejection equivalent to the Hecht-Ullman partition criterion on the chosen
virtual-root augmented graph. These properties follow from the actual
stages; dominance is not assumed as an input invariant.

The classical real-entry equivalence and DFS independence of acceptance
are also proved for valid DFS trees rooted at the entry. R1 still needs
agreement with the cited Tarjan/Havlak procedures. Canonical.lean now proves
DFS independence of the full accepted loop-family/header/type result for
valid trees rooted at the same real entry, deriving the second accepted
execution from the first. Its domination-restricted return paths depend on
the graph and entry rather than DFS timestamps. The concrete entry-first
backend obligation remains separate.
R2 has a terminating overlay-aware climb, exact operational semantics,
static-stage partition-owner correspondence and sentinel guard equivalence.
The maintained state, complete static R1--R3 initialization, exact cached
counts, every local type transition and whole ordered commit accounting
are now proved. The generic commit theorem consumes primitive registry/demotion facts.
RepairDemotion now derives all of them from the actual returned repair and
registry preservation, proving exact counters without a correct final forest
premise. RepairTypes derives affected-header type agreement with a full
current static run from HU; the remaining forest/type proof is still required.
Both fixed-jungle SELF update branches preserve all three invariants against
the full oracle and preserve bodies, owners and headers. D2 rigidity now
proves exact outside root paths, ancestry, edge classes and the
reattachment-parent bridge. The actual clear/lift phase derives new
effective ranks from the old forest; the total supplied-order candidate
prefix preserves them through every completed collector, including lift
lookup definedness and affected-header record provenance. The affected and
candidate builders, shared visited-set walks and exact demotion filtering
are proved; full candidate oracle coverage, processing-order agreement,
forest reconstruction and remaining oracle type agreement remain required. Cached-query cost, other
dynamic dispatches and Python/backend refinement remain separate jobs.

The back-insertion termination/body-identity lemma is now closed by
BackDelta.lean. Its reviewed statement uses the actual accepted old
collapse as R1, a valid finite DFS configuration, and the updated graph's
HU reducibility. The proved HU/static equivalence derives the new accepted
collapse; the unchanged pre-header execution supplies the common boundary.
R2 and R3 are not needed for this stronger collector-only theorem. The
collector is bound to the source's singleton query and old-direct-member
early return, rather than an assumed successful-body contract. Its output
membership is exactly the new stored direct representative body minus the
old stored body, for every legal pop order. All raw predecessor reads pass
validation; no key is popped twice and the number of pops is at most the
registered vertex count. The separate well-founded legal-pop relation
establishes termination without assuming a completed operational run.

This closes red:lem:term, while the complete insertion algorithm remains
partial. The complete fixed-jungle non-self back branch now also proves full
committed forest/type/count equality, exact rejection in both directions
and probe/apply agreement, as described below. The other dispatch branches,
complete-driver transaction semantics and concrete DFS/Python binding
remain separate jobs. No efficient running-time theorem follows from the
reference registry scans. InteriorLinksAgree and the actual static boundary
lemmas now reduce prospective stage-owner query correctness to primitive
proper-descendant link agreement; deriving that agreement during repair is
still part of the simultaneous forest-reconstruction proof.

The actual fixed-jungle back-insertion collector now has exact acceptance
and rejection against updated HU/static reducibility. Its success-to-HU
proof does not consume an accepted new collapse: residual acceptance plus
the validated old absorbed body gives full static-stage acceptance at a
witnessed common boundary. The prefix's entry invariant holds independently
of any suffix success; the new captured group establishes domination of the
inserted source. Inserting an edge back to an old dominator preserves the
entire domination relation, so the old accepted graph's back domination
proves updated reducibility. Conversely, updated reducibility forces the
collector to accept by the completed body-delta theorem.

The source already-captured early return now preserves the full maintained
invariant with no state write: complete updated static headers, types,
owners and every stored-body set equal the old result. Static-stage core
congruence makes any difference in stored-body list order immaterial.
NaturalLoop.lean now characterizes each actual accepted family by return
paths inside its DFS subtree. NaturalBack.lean derives that other families
grow exactly by inheriting the target's new family when they already
contained the target. Parent.lean characterizes the immediate parent as
the closest containing loop; BackForest.lean derives the exact full delta
parent-map update, preservation of every other type, and target promotion.

BackCommit.lean binds the actual maintained-array query and singleton
collector to this proved boundary using primitive R1 equality. The branch
literally returns the old state on the early-return guard; otherwise the
actual one-record source commit produces the correct full new forest and
exact types/counts. Its acceptance, rejection, R1--R3 preservation and
probe/apply verdict agreement are proved. No successful new collapse or
desired final-forest contract is an input hypothesis to branch correctness.
Every other insertion branch, enclosing extension, full transactional
rejection and concrete backend/Python binding remain required. The complete
incremental correctness and edge-effects rows stay partial; neither full
dynamic driver is claimed verified.

ForwardUpdate.lean closes red:thm:forward. Under the paper's D3
unchanged-jungle semantics, every non-tree forward deletion derives a
successful new static run with unchanged complete forest data. Insertion
is accepted exactly when the direct-header test passes, equivalently every
loop containing the target has a header ancestral to the source. The failed
header is a proper descendant of the forward source. Accepted insertion
also derives unchanged bodies, parents and types; both maintained branches
preserve counts and R1--R3. The total reference client publishes the graph
mutation only on acceptance and returns the literal old abstract snapshot
on rejection. Probe/apply agreement and the source empty-overlay accept
commit are computation theorems. Concrete D3/backend and Python snapshot
realization remain separate required bindings.

The insertion pseudocode now has the implementation's exact fast-return
predicate fE or (cE and loop-free-target). Its previous parentheses limited
the forward return to loop-free targets and incorrectly allowed accepted
loop-contained forward edges to fall through into cross extension. The
algorithm, probe and Python-refinement source jobs were reviewed after this
correction; unchanged statement/proof reviews retain their exact hashes.
The complete insertion, deletion, probe and transaction rows remain partial.

Noop.lean closes red:cor:noop for insertion and deletion, including self
edges, under D1/D3 valid fixed-jungle operation semantics. The insertion
proof reconstructs HU domination through each preserved old single-entry
region; deletion uses edge-subset HU monotonicity. Both accepted new runs
are derived. Return corridors prove exact old/new loop families, from
which actual complete headers and stored-body sets are recovered. No
self/non-self boundary is omitted from the body claim. For non-self changes,
diagonal agreement also proves full type equality, and the literal
unchanged maintained state preserves cached counts and R1--R3. The same
accept funnel used for forward edges has a true loop-free-target probe
and no maintained writes. Self type changes remain the separately proved
self branch. Concrete D1/D3 realization, mixed dispatch and Python/client
refinement are still required; the driver rows remain partial.

The fixed-jungle contained-target cross branch is now mathematically
complete in CrossSemantic.lean, CrossCollect.lean and CrossCommit.lean.
Updated HU acceptance is equivalent to old-header domination of the source;
the early ancestry guard is necessary and later validation is still required.
Exact return-path families derive full accepted cross/back oracle agreement.
The actual singleton uses the graph with (x,y). Its excluded target/head
cannot be popped, giving exact raw-read and complete list/failure agreement
with back insertion. The source one-record commit then derives the full new
forest/types/counts and R1--R3, including its no-write old-member return.
Probe/apply verdicts agree; the total reference client restores the literal
full old abstract snapshot on either rejection path. Tree adoption, rehang
repair and enclosing extension, full mixed dispatch and concrete DFS/caller/
Python realization remain required. These results update partial driver
rows without declaring either full driver or paper complete.

RepairAcceptance.lean advances red:lem:repair to partial. The current
HU criterion and valid current DFS tree imply domination for every natural
return-path member, directly from live back-edge domination. The frozen
query has a real tree path to its raw source. Induction over the unvalidated
least predecessor closure therefore proves all raw validations succeed,
without a completed-body or correct-new-forest premise. Every finite
candidate order accepts on HU inputs, including late descendants/repeats;
this is instantiated for the computed clearing, both candidate phases and
returned demotion result. Any actual repair failure implies current non-HU
reducibility. Successful real-headed records have genuine current natural
members and, under HU, header domination. The proof requires no current
registry uniqueness. It does not close source before-own-edge rejection,
full output forest/type/demotion reconstruction, map/order commutation or
missing enclosing/deletion contributions. Retained/lifted current-return semantics, remaining oracle types,
concrete bindings and costs remain explicit jobs.

## Gate before irreducible work

Start irreducible-specific proofs only after the reducible completion check
passes. Shared foundational results can be referenced in the irreducible
ledger now; this does not open a competing proof track.

The reducible gate requires all mathematical/backend/refinement obligations,
the exact end-to-end insertion/deletion roots and the evidence audit.
Compilation of the current partial development alone does not satisfy it.

## Irreducible work order

1. I0: reuse the completed reducible foundation; extend the backend interface
   with D3-prime, D5 and D6. Prove the concrete re-execution window, stack,
   attachment realization, graph-search closure, orphan processing and
   trigger order; discharge D1 as well as D2-D6.
2. I1: total marking collapse, unconditional inherited-record re-examination,
   simultaneous record/body stage invariant, white-path and SCC containment,
   exact record identity, body identity, immediate parents and coherent chains.
3. I2: propagation/unpropagation and all predecessor collectors; exact
   forward and no-op cases; single-pop/stable-lift closure; non-adopting
   back/cross insertion and back/back-cross deletion; self cases and safe
   reducible delegation.
4. I3: insertion/deletion localization and Phase-1 coverage; chain-sink
   forcedness; reduced-scan equivalence; candidate interval; exact detach;
   normalized partial climbs; re-collapse; deletion eviction and insertion
   normalization; exact dispatch-tail preconditions.
5. I4: total complete drivers and I1-I4 preservation; certified fallback
   and fast-path equality; Python/oracle refinement; representation space,
   matching record families, write/churn/rescan lower bounds, primitive
   charges and worst-case bounds, including zero-record/zero-edge cases.
6. I5: reachable-only derived-view semantics and guards; SCC/entry theorems;
   reduced Havlak with declared dominator input; Steensgaard recursion; SGL
   conversion and refined Havlak; costs; canonical-family representation
   and a kernel-checked noncanonicity witness.
7. I6: enumeration completeness and count dependencies, all core/view
   validation scopes, experimental arithmetic/provenance and full source
   audit. The exploratory dominator procedure remains evidence unless a
   separate theorem is actually proved.

The SCC-containment argument used by the chain-sink theorem is structural
and works on arbitrary jungle components. Keep it separate from the
Steensgaard header-entry election, which requires entry reachability.
Record identity and body identity need a simultaneous stage invariant;
neither may assume the other as an unproved external premise.

## Review obligations already exposed

The dominator recurrence ambiguity is resolved: the reducible manuscript
now defines domination by paths and explicitly selects the greatest
simultaneous solution. LNF/Dominance.lean proves both the recurrence and
maximality. LNF/Review.lean retains the kernel-checked cyclic example with
two distinct equation solutions. The reachable classical specialization
has a separate open entry-first/backend obligation.

The forward interval test in the reducible table now excludes tree
children explicitly. LNF/DFS.lean proves the corrected test, the other
interval cases and self precedence; LNF/NCA.lean proves the NCA
specification and uniqueness. Backend topology and query implementation
refinement remain separate required jobs.

The rigidity paragraph's claim that outside timestamp renumbering could
exchange forward and cross status was corrected. Rigidity.lean proves all
five edge classes unchanged from parent and ancestor stability, with no
numeric timestamp equality assumed. The coarse tree/back/non-back tests
consumed by collapse are a consequence of this stronger result.

The header-climb statement and proof now match the source guard: the
helper returns the first stopping element, whose parent is NONE or a DFS
ancestor of the query header, including equality. FinalQuery.lean proves
subtree-membership preservation for arbitrary sources and exact final-map
correspondence to the actual static partition owner for sources inside the
queried subtree. The processing-boundary witness is obtained from the
successful execution. This closes the corrected climb lemma. Representative
agreement with the new oracle at dynamic repair stages remains part of the
separate simultaneous forest-reconstruction job.

Repair now has exact last-write provenance and completed validation
witnesses for its real-headed records, plus first-surviving lift targets and
proper finite chains. Frozen queries are idempotent; completed closures
absorb all live back seeds at their header. Consecutive duplicate candidates
are removed by exact program equality in all verdict branches. Actual
disjoint captures preserve exact seeds, body lists and abort outcomes.
Adjacent disjoint candidate swaps commute through any common suffix;
common-prefix lifting proves arbitrary antichain permutations with equal
overlay heads, permuted capture records, recorded-header presence and exact
demotion lists. Repeats after any disjoint intervening sequence are removed
by exact program equality. Earlier-preorder captures preserve both the
query result and the direct-header exclusion guard, so their exact seed scan
also stays unchanged. Repeat elimination now covers every intervening
history with no proper-descendant candidate, including ancestors, the same
header and disjoint subtrees. Late proper-descendant parent-map captures and repeats, and full oracle map/body
equality after the final ordered commit remain open. RepairTypeOrder now
constructs the exact normalized K set/order and proves promotion/demotion/type/
count agreement; the complete order lemma stays partial.

RepairDemotion and RepairTypes now bind the real computed repair to exact
surviving-back record presence and lost-back demotions at affected headers.
Affected headers are proved old REDUCIBLE from primitive R1; the actual final
commit assigns their current full oracle types, deriving the current oracle
from HU rather than assuming correct new output. The complete commit has
exact counters from old counts and the unchanged registry. All successful
supplied orders covering A have identical demotion lists, including arbitrary
late descendants and repeats. Whole parent/body reconstruction, remaining
old-header types, parent-map commutation and before-updated-edge rejection/caller
contributions remain open; these partial results do not close the repair,
order or R1--R3 obligations.

RepairTypeOrder derives all surviving clearing targets old REDUCIBLE,
then the stronger initial target certificate needed for new promotions. Every
successful equal-set order covering A has identical actual promotion sets,
demotions, complete committed types and exact counters, including arbitrary
late descendants and repeats. The promotion list is proved to denote actual
non-reducible-to-REDUCIBLE changes. The real K and its underlying set in global
reverse current preorder are both derived to run under HU, with the complete
type/count/promotion/demotion equality. Candidate new-header types match a
current full oracle derived from HU when the non-self update preserves the
diagonal. Parent/body agreement, remaining old-header oracle types and matching
abort verdicts on non-HU inputs remain separate obligations; the full order and
repair rows remain partial.

CaptureFamilies now derives each successful capture's exact inherited-family
delta and preservation of every later-preorder family. LiftReadFrames and
NestedCollectFrames use validation-before-exclusion to derive that all raw
sources at a successful popped target lie in the queried subtree. This
transports exact later collector lists and aborts after an earlier completed
capture, without HU. It proves one nested direction; the reverse quotient/body
transport and whole parent-map equality are still required. RehangConvexity
binds clearing links to old membership and proves old-loop convexity in current
valid tree paths for real-edge-deleted graphs, deriving the retained-group
nesting needed by actual late deletion captures. Descendant-repeat suppression, remaining oracle bodies/types and caller edge
contributions remain open. No correct new forest is a premise of these roots.


CommitHeaders closes the source commit header-realization gap. The ordered
log's last touching record is formalized with a separate no-write case and a
recorded NONE case. Last real-headed provenance plus defined lift lookups proves
that its last write equals the final overlay value. Initial sparse clearing
writes have concrete log witnesses, and the actual repair retains them. The
complete committed header function therefore equals the returned effective
function for any successful source repair, with no HU or desired new forest
premise. Strict current ranks, proper parent ancestry, inherited-member nesting
and exact committed/final-overlay queries follow. The simultaneous oracle
parent/body reconstruction, inherited current returns/domination and remaining
old-header oracle types are still required; the complete repair and R1--R3 rows
remain partial.


ClearFamilies establishes an exact simultaneous initial-family invariant for
the source repair. A completed clear walk cannot pass an old anchor satisfying
its stop test. Lost-ancestry coverage proves that every old member of every
unaffected header retains that anchor in the new tree. Old-rank recursion
reconstructs the entire contracted family, including unscanned vertices.
Clearing creates no old member and leaves every affected family empty. Thus
its effective family at h is exactly the old family when h is outside A, and
is empty otherwise; this is derived from the actual old forest and D2.

DeletionFamilies proves the full noncandidate-family part of actual deletion
repair through ordered commit. It derives old membership of a current returning
key below an old member by propagating old domination along real-edge-subset
return paths. A late nested capture has its head and keys wholly inside or
outside the preserved outer family; both primitive body-write frames retain
all inherited members. Earlier captures use the existing exact frozen-query
frame. Induction covers arbitrary successful orders, late descendants and
repeats; actual clearing supplies the invariant, so no correct new forest is
assumed. Every omitted header retains its full old family. A separate source
record/demotion proof gives unchanged old types at all noncandidates for every
update. Complete candidate oracle families, insertion family reconstruction,
remaining oracle type meanings, full order/verdict equality and caller own-edge
contributions/reseeding still remain. The affected/order/repair/driver rows
stay partial.


[evidence/repair_candidate_deletion.py](evidence/repair_candidate_deletion.py)
reproduces a five-vertex review case for lem:repair(b), with exact source hashes
and outputs in [repair_candidate_deletion.json](evidence/repair_candidate_deletion.json).
It checks valid old/current interval jungles, graph/tree/DFS consistency, D2
parent confinement, a single tree-edge deletion and accepted offline runs.
Repair-only candidate h retains a source a whose sole return used the deleted
edge; the current full oracle excludes a. The full deletion caller releases a
and matches the oracle, including counts. Thus final per-operation comparisons
cannot establish the paper's stronger intermediate candidate-exactness claim.
The source statement and its empty-seed/full-static-body argument are under
review. A Lean kernel witness and precise repair/caller contribution boundary
are required before changing the manuscript; these Python checks are evidence,
not a discharged mathematical obligation.

The irreducible cost proof has an explicit zero-record review obligation.
Its scan/climb term O((m+Rmax)*n) must be retained or absorbed by a proved
bound; multiplying the dominant record-walk term by Rmax cannot by itself
cover work when Rmax is zero. This is an open audit, not a claimed
counterexample to the final asymptotic bound.

The LIFO workload limitation is another review obligation. Formalize the
precise insertion-history hypotheses before using the informal statement
that every supporting back edge is deleted before a tree edge.

DeletionCache verifies the source query helper's hit/miss behavior, checked
vertices and memoization, and preserves frozen-h queries/caches through
locally justified h/newHead relabelings and representative writes. The local
stop/enclosing/rank premises still need derivation from the complete computed
caller. DeletionContributions strengthens every extra to a current prefix to
x and current suffix from y, using first/last deleted-edge occurrences. Each
extra header is y or lies on both actual y header chains, and differs from x.
The source x's actual repair family is already current-natural exact without
HU or a new oracle premise. The concrete witness checks both chain locality
and source-family exactness. Reseed/cache/release rows record these as partial
prerequisites; final surviving membership, dispatcher/shortcut/termination
and implementation/cost proofs remain incomplete. No paper statement or
implementation binding was changed in this progress update.

DeletionBypass supplies exact repaired families under a current local bypass,
and simultaneous whole repair header/R1--R3 equality when x is a current DFS
ancestor of y in the framed deletion case. DeletionSweep now models actual
source seed scans and inner worklist mutations. Seed shape, current-natural
representatives, strict ranks, frozen original queries/caches, exact pending
identity and all enclosing header reads are derived. Every pop order is
well-founded, the executable completes without a fuel cap, and no visited
key is revisited; legal pop prefixes are bounded by the finite registry.
On an actual enclosing header chain it adds no membership and preserves
whole current R2. The literal shortcut proves current returns for guarded
pending representatives from current-natural seeds; the initial seeded sweep
is bound to actual repair output. Whole inherited-group completeness, dispatcher
guards, dissolution/types, outer ascent/release membership, shortcut charges
and backend/cost refinements remain. The continuation and shortcut rows are
partial. The verified lem:term remains unchanged: it is specifically the
back-insertion collect/body-delta lemma, not a blanket deletion termination
statement. No manuscript or implementation binding was changed.

DeletionSweepClosure derives the exact least frozen representative closure
for every completed actual pop order, with exact whole-map and pending-set
results and order-independent pop count. DeletionSweepGroups derives its
current-natural meaning for the initial level: exactly direct children of h
with surviving real returns. Complete family entries and saturated back
sources give every current natural vertex a captured representative. The
actual repair commit supplies these facts without a desired current forest
or accepted current oracle premise. Guarded pending representatives remain
exactly when non-natural; first-level headers stay unchanged; empty initial
seeds mean no non-head natural member remains. All 37 new roots are subject
to the full build and transitive logical-assumption audit. Full inherited
current groups, dispatcher selection/pending guards, later levels with the
shared body, outer ascent/release, dissolution/types, shortcut charges and
source/backend/cost refinement remain incomplete. No inner-sweep visit bound
is asserted for the release loop, which does not mark released keys visited.
The repair-stage review remains; no source or implementation binding changed.

DeletionDispatch proves the actual inclusive endpoint-chain scan and
first-match ascent, with termination, exact membership and parent-read bounds.
The computed common header is nearest; direct pending guards are derived,
and the back-cross header agrees with it on an old accepted edge using the
primitive DFS geometry. All actual header-selection cases project to that
computed head. Non-tree no-common-header deletion preserves the whole
literal maintained R1--R3 state and exact counts, deriving current acceptance.
DeletionDispatchGroups closes WHOLE initial inherited-group correctness for
non-tree deletion: proper inner headers cannot be common to the deleted
endpoints, so their old real returns survive. The completed actual seeded
closure, expanded through every inherited inner member, is exactly the
current natural family, for all pop orders and the total executable. This
is bound to the actual selected head/pending singleton without a desired
NCA, current group correctness or accepted current-oracle premise. All 48
new roots are registered for the full build/transitive-assumption audit.
Tree-repair retained-group completeness and guards, h=x reachable exclusion,
early guards, later shared-body levels, full outer ascent/release, dissolution/
types, shortcut meaning and cost charges, and concrete backend/Python/DFS
refinement remain. Neither source bindings nor manuscript statements changed;
the refuted repair-stage equality remains under review. No release no-repeat
or release cost bound is inferred from these scan or inner-sweep proofs.

DeletionRelease formalizes actual release writes with loopBody fixed,
recording only real pops in the proof trace. Proper headers, original-h
queries/caches and visited/outer header frames hold for all prefixes; an
actual enclosing header path gives membership shrinkage and whole current
R2 preservation. For destinations different from h, a decreasing count of
registered h-headed entries yields total execution, no repeated pops and
an initial-headed-entry bound. The actual parent read at h supplies an
enclosing destination different from h. Same-head release has prefix
header preservation only, without a completion or cost claim.

DeletionReleaseClosure proves exact least seeded representative closure,
complete header-map semantics and order-independent released set/map/pop
count for completed actual runs with that different destination. The total
executable derives completion and its exact result. Actual preceding
sweep history derives the residual original-h guards and body exclusion.
No desired correct final output is supplied. All-and-only current leaver
membership and the correct surviving destination, the full outer driver,
reachable tree-repair dispatcher guards and retained groups, dissolution
and types/counts, same-head completion and every shortcut/release charge,
and concrete Python/set/dictionary/DFS/backend refinement remain open.
All 64 new public roots are registered for the full axiom audit; neither
paper's full-verification gate is advanced by these partial results.

DeletionAscent now formalizes the literal outer driver, including the
executable all/any interval shortcut, actual parent reads, NONE/pending-empty
stops and surviving-back reseeds with one shared body. It terminates
without fuel; no empty-seed stopping rule is introduced. All orders derive
residual guards, actual enclosing paths, exact pending-minus-visited sets,
proper ranks, frozen queries and current R2. Actual visited level traces
are duplicate-free and registry-bounded independently of preorder density.
Returning h is equivalent to passing the first shortcut and preserves the
whole ascent state.

DeletionAscentNatural computes the actual frozen helper and initial source
scan from proper headers and selected-pending guards; real current returns
for later seeds, visited writes and residual representatives at the computed
nonempty destination are derived without a desired forest or current HU
premise. DeletionAscentRelease binds the actual normal-branch ascent and
release, deriving destination and release shape from execution. The shared
body and release trace are disjoint and duplicate-free; their real pop sum
is registry-bounded. Exact release closure/header-map semantics, every
nonempty written parent's current return, whole current R2 and actual
query/cache frames hold for this total source wrapper. All 64 outer-driver public roots
are registered for the axiom audit.

Still prove all-and-only surviving membership and nearest parents across
whole inherited tree-repair groups and later shared-body levels, every
reachable dispatcher/pending guard, initial dissolution/types/counts and
exact caller rollback. Same-head release finite completion and every
ancestor/scan/cache/degree/machine-cost charge remain separate from unchanged
header prefixes and pop/level bounds. Concrete Python/set/dictionary/DFS/
backend refinement and the reviewed repair-only false-candidate proof uses
remain required. Nine progress notes have been reconciled to these current
obligations; statuses, source statements, dependencies, paper/implementation
bindings and all full-paper gates are unchanged.

DeletionReleaseGroups derives fixed-jungle non-forward selected-pending
guards and the actual singleton frozen source representative. Computed NCA
and old collapse supply whole-group current-natural equivalence. The actual
completed FIRST sweep release closure contains all and only direct children
without a current natural return, by following real current source paths.
No correct current inherited group is assumed.

DeletionRootRelease proves root pruning preserves every other complete
family and retains exactly current root groups; ALL final families and the
complete immediate-header map agree with current natural semantics/fresh
collapse. Current acceptance follows from old HU. DeletionRootDriver binds
these results to the actual selector, frozen helper, initial surviving-back
scan and total source normal executable for a selected root whose first
literal shortcut fails. The actual outer run must complete its first sweep
and read NONE. No desired output, current oracle or completed source run is
supplied. All 18 new public declarations are axiom-audited.

These header-family results feed full maintained root R1--R3 below.
Non-root/later shared-body semantics, tree-repair retained groups and
repaired dispatcher/type/count/caller binding, same-head completion,
rollback and all machine/scan/ancestor/cache charges remain required. Nine progress notes now distinguish this verified root
case from the remaining full-caller R1--R3/backend/order/cost work. Claim
statuses, source/dependency/binding metadata and full-paper gates are unchanged.

DeletionDissolution proves literal initial empty-scan/REDUCIBLE demotion,
SELF/NONHEADER fallback and counter arithmetic. A removed back edge targets
the computed common header itself, so ALL other types are unchanged. For any
fixed-jungle computed NCA on nonself non-tree deletion, the actual frozen
scan test is exactly current loss of REDUCIBLE status and literal dissolution
matches ALL current oracle types. Counters remain exact; real reducible-count
subtractions have positive old counts.

DeletionRootState shares ONE real initial scan between this prelude and
both total source loops, which only write headers. The actual accepted-edge
selected ROOT normal executable now establishes full R1, R2 and semantic R3:
fresh-collapse headers and types, SELF/NONHEADER fallback, canonical body/type
meaning and exact cached counters. Old MaintainedInvariant and literal graph,
selector and failed-first-shortcut conditions suffice. No current oracle,
desired family or completed run is an input, and no oracle is used to compute
updated state. All 20 new public declarations are axiom-audited.

Non-root/later shared-body and tree-repair family completeness, all repaired
prefix/dispatcher/early-return/rollback bindings, same-head completion, order
agreement and concrete Python/DFS/backend/machine/scan/ancestor/cache costs
remain required. Eleven progress notes now distinguish this complete root
normal R1--R3 case. Statuses and source/dependency/binding metadata remain
unchanged; neither paper is fully verified.


DeletionEnclosingFamilies proves a whole-graph deletion localization:
every natural member lost at ANY header belongs to the old innermost
common-header family. All outside natural families and old non-h direct
parent returns survive. The original h retains its current return to every
old enclosing header, and frozen queries and the FIRST sweep's retained
whole groups remain valid during shared-body ascent.

DeletionEnclosingWrites derives whole inherited-group current returns for
every ACTUAL selected normal-program Some-parent assignment of an original
h child, including non-root cases. Computed NCA, selector, frozen helper,
initial scan and completed source loops are computed/derived, not desired
outputs supplied as premises. DeletionEnclosingLocality derives canonical
current acceptance from old HU and proves immediate-header equality outside
the old h family and type/header equality outside the closed group including
h. These 14 declarations are registered in the axiom audit.

The locality row advances only to PARTIAL canonical fixed-jungle deletion
support. The complete proposition's actual mutable captured/released sets,
insertion and moved-tree clauses remain required, as do non-root/later
all-and-only forest semantics and nearest parents, repaired groups and all
dispatcher/early-return/prefix/caller/type/count/rollback bindings, successful
first shortcuts, same-head completion, order/concrete backend refinement
and every machine/scan/cache/ancestor charge. Eleven existing progress notes
are reconciled; original statements, dependencies and implementation bindings
are preserved. Neither paper is fully verified.


DeletionAscentFrames derives literal normal-source parent locality from
actual guards/runs: only initially h-headed entries may change parents.
All other parents, all headers outside the old h family and every entry
outside the final visited/released union are unchanged.

DeletionAscentCoverage derives original-h predecessor closure of the shared
body through ALL actual ascent branches from the empty source body. Every
first residual-closure key is visited during ascent or actually released.
DeletionGlobalSoundness binds computed NCA, singleton pending, old guards,
whole-group current returns and actual source runs to the accepted-edge
selector. Every stale original h child is accounted for; ALL final direct
links and transitive families have current-natural returns, including
non-root/later normal execution. No desired current forest, oracle verdict,
correct destination or completed program run is supplied. Seventeen new
public declarations are axiom-audited.

Global normal SOUNDNESS is now proved. The MISSING-MEMBER direction and
nearest surviving parents remain required, along with repaired-tree groups
and every dispatcher/early-return/prefix/caller/type/count/rollback binding,
successful FIRST shortcuts, same-head finite completion, order/concrete
backend refinement and all machine/scan/cache/ancestor charges. Twelve
partial notes are reconciled to this scope; statuses and source/dependency/
implementation metadata are unchanged. Neither paper is fully verified.


DeletionRetainedBodies extracts the ACTUAL completed first sweep and
preserves every first h assignment through all later ascent/release,
including non-root runs. DeletionOffChainFamilies proves literal WHOLE
family frames off the strict h-enclosing chain and at ALL headers for
vertices outside old M(h), then derives current-natural equivalence there.

DeletionCommonCompleteness proves complete FINAL M/Natural equality at h,
including inherited inner groups after both source loops. The ACTUAL
accepted-edge selector derives computed NCA, singleton pending and old
guards; no desired current forest, oracle, correct destination or completed
execution is assumed. EVERY non-enclosing header is now exact, as is EVERY
vertex outside old M(h). Any missing member must satisfy BOTH old
M(outer,h) and old M(h,vertex). These 16 declarations are axiom-audited.

Still discharge completeness/nearest parents in the strict-enclosing/old-h
region, repaired-tree groups and every dispatcher/early-return/prefix/
caller/type/count/rollback binding, successful FIRST shortcuts, same-head
finite completion, order/concrete backend refinement and all machine/scan/
cache/ancestor charges. Twelve partial notes are reconciled; original
statements, dependencies, implementation bindings and statuses are unchanged.
Neither paper is fully verified.

The enclosing ascent now has 18 additional kernel-checked declarations in `DeletionOrderedCoverage.lean`. Protected parent ranks and paths put every previous capture below each actual sweep level. Completed sweeps derive original-h predecessor closure at each target's actual assigned parent; all such predecessor paths stay in the same final family through ascent and release. A nonempty stopping destination retains the entire earlier shared body in its family. The source wrappers use the literal empty body and actual execution witnesses. These are operational coverage and ordering results, with no assumed semantic family completeness. Current-return path coverage and full strict-enclosing family completeness remain open, together with nearest-parent/caller/tree/repair/first-shortcut and cost obligations. Seven partial notes gain proof roots and scoped progress; claim statuses, reviews, paper sources, bindings and checker policy are unchanged.

The normal deletion proof now has 20 additional kernel-checked declarations across `DeletionFinalClosure`, `DeletionAllChildren`, `DeletionAffectedEntries`, `DeletionAscentPassage` and `DeletionBackSaturation`. Completed capture and release together derive original-h predecessor closure with final parent labels, including the NONE branch; every admitted predecessor path retains all containing final families. Every original direct h child is accounted for in the actual trace, and it retains immediate header h exactly for its current-natural h membership. All real edges into the entire old h family satisfy final family entry closure. An actual enclosing loop is either a stopping ancestor or a completed, literally seeded sweep; its body is retained. This establishes current real back-source saturation at ALL final headers, including strict enclosing headers, without an assumed complete visited set or natural family. Full entry closure for targets outside old h and strict-enclosing natural-family completeness remain open, with nearest-parent, first-shortcut, tree/repair/caller and cost obligations. Seven partial notes gain scoped roots and progress; statuses, reviews, papers, bindings and checker policy are unchanged.

Normal non-tree deletion after a failed first shortcut now has 28 additional kernel-checked declarations across eight modules: DeletionRankPaths, DeletionFrozenPrefix, DeletionEnclosingCapture, DeletionAscentStages, DeletionStagePassage, DeletionSourceEnclosingCapture, DeletionBoundaryQueries and DeletionGlobalEntries. Actual ascent stages derive fresh enclosing seeds, strict prior-body parent order and non-h frames. A minimum-rank return-path argument handles both below-h representatives and earlier DFS subtrees; no increasing-preorder assumption is made for cross edges. Actual completed enclosing sweeps capture surviving original loop children, and predecessor scans put affected candidates in the enclosing final family even when ascent stops below it. Together with back saturation, this proves full FamilyEntries and ALL current-natural family equality for the actual normal source result at every header, including strict enclosing loops and outside-h boundary targets. Strict forest extensionality proves exact immediate-header equality with any successful current static collapse. No complete visited set or desired final family is assumed. Successful-first-shortcut, tree/repair, full caller/maintained-state refinement, current-collapse/rejection/fallback and cost obligations remain; both papers remain incomplete. Seven partial claim notes gain scoped roots and current progress; statuses, reviews, papers, bindings and checker policy are unchanged.

The fixed-jungle non-forward non-tree deletion caller now has 32 additional kernel-checked declarations across DeletionNormalDriver, DeletionNormalState, DeletionFirstShortcut, DeletionSameHeadRelease and DeletionFixedDriver. The actual optional selector handles NONE and SOME; all successful/failed first shortcuts are included. The unified continuation shares ONE initial real scan between dissolution and the actual ascent, whose computed destination chooses ordinary or same-head release, without duplicating the initial shortcut probe. MaintainedInvariant, DominanceNested and semantic TypesCountsExact hold at all headers with exact types/counters and current static header equality; guards and current collapse acceptance are derived from the old invariant and primitive edge geometry. Successful first shortcuts preserve every old natural family and type. Same-head release now has a literal total executable and arbitrary-pop well-foundedness: admitted predecessors strictly increase postorder, and a recursive frozen expansion budget decreases even with re-enqueues/duplicates. Completed trace length is bounded by that budget and headers stay unchanged. No correct current oracle, desired body/family, completed run, root or first-shortcut result is assumed. Tree/repair, other self/forward/reachable dispatch protocols, snapshot/backend refinement and paper complexity charges remain; this budget does not establish linear work. Ten partial rows gain scoped evidence; deletion_dispatch advances from open to partial for this actual complete fixed-jungle branch, with its remaining broader protocols explicit. Verified/review statuses, paper sources, binding inputs and checker policy are unchanged; both papers remain incomplete.

The classified non-tree deletion layer now has nine additional kernel-checked declarations in DeletionNonTreeDriver. Its total maintained-state caller covers SELF, FORWARD, BACK and CROSS: self performs the existing exact type/count update, forward returns unchanged arrays, and the remaining cases execute the verified optional-selector/ascent/release core with both first-shortcut outcomes. The guard-ordered classifier derives the cross flag and outside-source geometry; the old invariant derives strict header order. MaintainedInvariant, DominanceNested, current static header equality and semantic TypesCountsExact hold for every accepted non-tree deletion. The accepted configuration client installs the literal edge removal and computed loop state with the jungle fixed. No current oracle, desired family/body, completed run, classification outcome, first-shortcut outcome, root or strict-header premise is assumed. Eight partial rows gain this evidence; all statuses are unchanged. Tree repair, concrete Python fast returns and DFS/snapshot/cache/set/dictionary/backend refinement, and paper work charges remain. The existing same-head expansion budget does not establish linear work. Both papers remain incomplete.

Ten new kernel-checked declarations in DeletionReadyContinuation and DeletionTreeHead connect a successful repair to the actual tree-head deletion continuation. Every actual first-sweep order clears guarded pending keys with current natural returns and preserves the whole map; if the initial shortcut fails, ascent finishes after that first sweep. Actual surviving seeds exclude demotion, residual empty release executes unchanged, and the total maintained-state continuation preserves all arrays for either shortcut outcome. For the post-repair test committed.headers[y]=x, the actual source-family/entry/back certificates derive readiness of [y], and proper repair geometry gives a surviving current x-to-y DFS path. The bypass theorem then derives current repair acceptance and complete R1--R3, and the actual computed continuation returns those exact committed arrays. Primitive pre-deletion TREE geometry also derives wasForward=false, current cross=false, RED source type, exclusion of the loop-free source/reverse-parent branches and the literal (x,[y]) selector. No correct current oracle, desired family/body, completed run, current repaired forest or first-shortcut result is supplied. Eleven partial rows and the existing repair-review row gain precisely scoped evidence; every status is unchanged. Other tree cases, inclusive-source/indirect-target dispatch, general stale-member removal, full caller/rollback/backend refinement and work charges remain. The general intermediate repair lemma is still false and remains in review; neither paper is complete.

Nine new kernel-checked declarations in DeletionTreeEndpointGeometry and DeletionSourceEndpoint close the inclusive own-source common-header endpoint after successful old TREE-edge deletion, with an explicit old-target subtree frame and D2 outside-parent equality. Current source descendants stay in the old source subtree. A hypothetical strict current inner loop containing the target yields a strongly connected surviving return region whose minimum old DFS vertex must be the deleted tree target. Old R1 then forces that target to dominate the inner header, and backward dominance along the surviving current source-to-inner tree path would force it to dominate the old source, contradicting the original tree edge. In an accepted current forest, source-family membership therefore forces the immediate target-to-source header link. For the ACTUAL repaired query returning the source, current tree ancestry supplies the verified bypass and derives current forest acceptance; the link is proved internally. Actual scalar guards select the earlier literal (source,[target]) tree-head branch, excluding an unheaded own-source pending key in the later common-header branch. Its actual continuation includes both first-shortcut outcomes, returns the entire committed repair state and satisfies complete current R1--R3 with exact headers/types/counters, dominance and nesting. No current oracle, final family, immediate target link or shortcut outcome is supplied to that wrapper. Eleven partial rows and the existing repair-review row gain scoped roots; every status is unchanged. Other repaired-tree cases, general stale-member removal, concrete production of the subtree/D2 frame, full caller/rollback/backend refinement and paper work charges remain. The general intermediate repair lemma remains false and under review; neither paper is complete.

Six additional kernel-checked declarations in DeletionRepairedForward extend the repaired tree-head and inclusive-source endpoint results to the ENTIRE successful repaired TREE-deletion caller whenever current source-to-target DFS ancestry survives. Primitive old TREE and current forward geometry derive source inequality, the old wasForward=false bit and current cross=false, preventing confusion between old classification and the repaired jungle. Actual proper links exclude the reverse-parent branch. Every computed SOME selector result has a nonempty immediately headed pending list, including the ordinary common-header case; old R1 excludes its unheaded own-source endpoint. The actual bypass proves the committed repair forest current-exact. Derived entry/back certificates and that forest give every pending key a current natural return. The literal source loop-free early return and every NONE/SOME selector branch are executed, and SOME runs the existing shared-scan total continuation with both first-shortcut outcomes. All branches return the entire committed repair state and satisfy R1--R3, current static immediate headers/types/counters, dominance and nesting. No current oracle, final family, selected header/list, pending guard or shortcut outcome is supplied. Current source-to-target ancestry and the old-target subtree/D2 frame remain explicit geometric branch contracts. Eleven partial rows plus the existing repair-review row gain scoped evidence; statuses stay unchanged. Non-forward repaired-tree cases, stale-member removal, concrete classification/subtree/DFS frames, full caller/rejection/rollback/backend refinement and all paper work charges remain. The general intermediate repair lemma remains false and under review; neither paper is complete.

Twelve new kernel-checked declarations in DeletionTreeGeometry and DeletionUnheadedTarget establish the literal back-cross guard and the complete successful repaired TREE back-cross/target-unheaded fast return. Old TREE geometry puts the source outside the old-target moved region, and D2 fixes its root path, excluding current target-to-source ancestry. The literal Python test is post(target)<pre(source): it is equivalent to CROSS classification on a present real edge in a valid DFS input, and equals the existing classifier bit in the repaired-forward branch where both are false. This equality is not assumed for a general absent repaired edge. The actual repair's last-use certificate puts every retained extra at the target or on its containing header chain. D2 rules out the target-as-header case; a computed NONE target header rules out the remaining cases. Together with actual no-missing completeness, this derives the entire current static header function, acceptance, types and counters. An executable literal source early-guard stage uses self, the old wasForward/back-cross-unheaded guard and source loop-free; the verified back-cross/unheaded branch returns all committed arrays with complete R1--R3, dominance and nesting. No current oracle or desired final family is supplied. The classification-snapshot row advances from open to partial for these primitive old/new scalar and subtree contracts; twelve other row statuses are unchanged, including the false repair lemma's review. Exact concrete DFS change-summary/moved/snapshot production, other continued repaired-tree branches, the general source loop-free return, stale-member release, full caller/rejection/rollback/backend refinement and paper work charges remain. Neither paper is complete.

Fifty new kernel-checked declarations in DeletionPhysicalAscent and DeletionPhysicalRelease cover the literal outer ascent and unconditional ordinary release for a physical pending singleton. An accepted reducible repaired TREE back-cross example selects head 2 with pending key 3 already headed at outer header 1; the full Python caller matches the current oracle. The extension therefore removes the universal pending-header assumption from this continuation interface, while retaining guarded queued entries and the SAME source operational relations. Literal firstAncestorHeader plus post(target)<pre(source) derive strict source geometry, and the actual frozen findLoopHead query stays strictly inside that physical subtree even when its parent is above the selected loop. The total broader ascent preserves proper links, pending freshness/geometry, unique shared body, enclosing chain, frozen queries, old-member containment and outer-stage dominance/nesting. It computes the same state as the older executable when the older guard holds. Pending-list size never grows. With a failed first shortcut, the destination is computed above h and differs from h. The literal release always pops its surviving pending key first; physical geometry proves its new header proper, and the real predecessor filter then produces the ordinary directly-headed queue. Both release interfaces compute the same result under the older singleton guard. The source-facing back-cross normal continuation now computes both completed run witnesses, an empty final queue, proper final links, preserved frozen queries and finite iteration/inner/release pop bounds, without a supplied completed run, pending-header guard or current oracle. These structural and operational results do not prove complete repaired TREE R1, full demotion/type/count semantics, successful first-shortcut correctness, general early exits, backend refinement or the paper work charges. All thirteen scoped row statuses are unchanged, including the false repair lemma's review. Neither paper is complete.

Seventeen new kernel-checked declarations in DeletionSelectorNone and DeletionRepairedShortcut prove complete R1--R3 for two further successful repaired TREE back-cross branches: the actual selector NONE return and the successful first shortcut with literal same-head release. A NONE firstAncestorHeader search rules out every possible extra contribution header containing both the target and source; the literal post(target)<pre(source) guard excludes an extra headed at the target itself. The resulting committed map, kinds and counts equal an internally derived current accepted static oracle. Independently, the target's entire ancestor family and immediate header are current-exact for every successful single-deletion repair. Nearest selected-header locality gives exact current families strictly below the actual chosen loop. At a successful first shortcut, the real seed certifies the frozen source representative's return, and these inner exact families carry that return to the deleted source. Actual no-missing completeness then derives the directly-headed pending guard specifically for this shortcut. Current target-chain exactness and deleted-edge contribution certificates eliminate every enclosing extra, yielding whole current header equality. The executable successful-first-shortcut continuation derives its guard, executes the finite literal same-head release and returns all committed maintained arrays unchanged. Its proof also derives old wasForward=false, failure of all preceding early guards, the actual selected singleton, current acceptance, full R1--R3, dominance/nesting and TypesCountsExact. No correct current map, current oracle, pending guard or completed run is supplied. The known valid repaired case whose pending header is above the selected loop remains covered by the broader physical executor on the failed first shortcut. Final repaired back-cross failed-shortcut family equality, other repaired common-header and early-return branches, full backend/snapshot/rollback refinement and paper cost charges remain. All thirteen scoped row statuses remain unchanged, including the false general repair lemma's review. Neither paper is complete.

The general decremental correctness theorem is now in review because Lean proves a counterexample under its stated DFS contract. [LNF.DeletionReleaseReview](LNF/DeletionReleaseReview.lean) adds 124 audited declarations for a six-real-vertex TREE deletion a(3)->y(5). Both finite configurations are valid and reducible, the actual old initialization satisfies R1--R3, moved equals the old target subtree, all outside parents agree, and even the full outside-moved DFS event order is unchanged. Actual successful repair lifts both a(3) and b(6) to outer h(1). The literal back-cross selector chooses inner k(2), pending [a]. The initial and outer shortcuts fail; sweeps visit y,z at k and k at h, then reach NONE. The release pop clears a but skips its real predecessor b because b is headed at h rather than original k. The actual total Lean executor returns this completed trace with an empty queue. Its final headers violate R1 regardless of kinds or counters: b is still headed at h while the internally computed current oracle leaves b unheaded.

[The unchanged Python caller reproduction](evidence/deletion_release_failure.py) and [hash-bound finite data](evidence/deletion_release_failure.json) independently produce the same sole mismatch; kinds and counters match the oracle. This is source-execution evidence, not a completed general Python/DFS backend refinement. Four rows now have review status: both deletion algorithm parts, red:thm:dec and red:inline:deletion_release. The previous repair-only lemma counterexample and review remain. Existing termination, physical shape, frozen-query and correct conditional branches remain kernel-checked. The failed-first-shortcut general R1 claim requires a reviewed source/statement correction and a general proof; preserving outside DFS order does not repair this counterexample. The authoritative papers, algorithm sources and checker hashes remain bound to the original inputs. Both full-paper gates must continue to fail, and irreducible work follows reducible completion.

An unadopted correction is now reviewable in [the two-condition source/pseudocode draft](evidence/deletion_common_policy.patch). After a reported TREE repair and literal back-cross classification, use the existing nearest-common-header selection. [DeletionRepairCommon](LNF/Reducible/DeletionRepairCommon.lean) proves that the actual search excludes both endpoint exceptions, derives the directly-headed frozen pending guard, and agrees exactly with the original physical target-chain selection whenever that original selection already has its guard. The candidate leaves all other selector cases unchanged. Actual repair and nearest selection give current-exact source-chain families below the common header, hence equivalence of current natural returns for the frozen representative and the deleted source. Current acceptance is derived from actual successful repair, and the successful first shortcut's source return is proved. The candidate normal executor derives its guard and executes unchanged source ascent and release with completed traces, empty queue, disjoint registry-bounded pops and preserved frozen queries; general final R1 is still unproved.

[DeletionSelectionReview](LNF/DeletionSelectionReview.lean) computes outer h(1) on the unchanged six-vertex counterexample, executes one sweep at h, then releases both stale a(3) and b(6). Its total candidate executor returns the internally derived current oracle's whole header map, kinds and counters, satisfying full finite R1--R3, dominance/nesting and TypesCountsExact. [The isolated Python candidate experiment](evidence/deletion_common_policy.py) and [saved evidence](evidence/deletion_common_policy.json) change only one selector guard in an AST function copy. Of all 16,384 legal nonself supersets in this fixed DFS family, 1,024 pairs are old/current reducible: the original caller fails on 16, the candidate on zero. This finite census does not verify arbitrary graphs, other DFS jungles, self edges, other deletions or general Python/backend refinement. Fifty declarations are added across the two Lean modules. The authoritative paper, Python and checker inputs remain unchanged; the draft is unapplied. The existing false original deletion and repair claims remain in review, all row statuses remain unchanged, both paper gates remain incomplete, and the next obligation is a general corrected final-forest proof.

The general missing source link is now kernel-checked in [DeletionExtraSource](LNF/Reducible/DeletionExtraSource.lean): every nonnatural member of the actual committed single-deletion repair implies membership of the deleted source in the same prefix family. The initial proof splits an unaffected old return at its first deleted-edge occurrence while retaining both old and current subtree predicates. Actual real-key captures, preservation of old families and nonback entries propagate that property through arbitrary successful candidate lists, the returned repair result and commit. The proof supplies neither a desired current forest nor assumed source membership.

[DeletionExtraCommon](LNF/Reducible/DeletionExtraCommon.lean) combines that invariant with the existing target-chain result. Every stale header belongs to both actual endpoint chains. Actual common-search NONE and an actually unheaded source therefore each give the whole current header map. Every family strictly below an actual computed common header is current-exact without the earlier source-membership or gap premise. A real source return at that common header removes all extras, and the actual corrected first shortcut derives that return. Current acceptance, exact header kinds and counts then give full current R1--R3 at common-search NONE and the successful corrected first shortcut, with the target-moved condition required by the existing type proof; the unheaded-source case additionally assumes distinct endpoints. These are general results for actual successful repair, not further finite testing. Eighteen public declarations are added across two modules. The original reviewed claims and their counterexamples, both authoritative papers, Python/checker inputs and the unapplied [selector correction draft](evidence/deletion_common_policy.patch) remain unchanged. The next proof obligation is all-and-only final forest correctness of the general corrected failed-shortcut sweep and release. All statuses remain unchanged and both complete-paper gates remain open.

General release coverage is now kernel-checked in [DeletionExtraCoverage](LNF/Reducible/DeletionExtraCoverage.lean). Current predecessor closure along a restricted path either places its start in the selected family or exposes a genuine current return to that family's header. Every stale enclosing header currently contains the selected common header, so the latter case contradicts staleness. Every actual extra therefore lies in the selected committed prefix family; no assumed coverage is supplied.

For any member of that prefix family, the actual frozen `findLoopHead` representative and the member have equivalent current return semantics. Current-exact families below the selected common header discharge the inherited group. Every actual stale member consequently maps to a directly-headed selected-family representative with no current return to that header. Five public declarations supply general coverage and quotient semantics; they do not yet establish the final normal sweep/release forest. The authoritative papers, Python/checker inputs, earlier counterexamples and [unapplied correction draft](evidence/deletion_common_policy.patch) remain unchanged. All ledger statuses are unchanged. Next: derive actual corrected normal sweep/ascent soundness/completeness and all-and-only final release from these facts, then finish the remaining reducible obligations before the irreducible paper.

The general corrected normal continuation now has verified release coverage and whole final-family soundness in [DeletionRepairedReleaseGroups](LNF/Reducible/DeletionRepairedReleaseGroups.lean). The actual completed first-sweep release closure is exactly the stale original repaired-prefix direct children of the computed common header. Current entry closure, current back-source saturation, the actual real prefix to the deleted source and exact frozen-group semantics derive that result from successful repair. The actual total ascent/release visits every stale child, completes with an empty queue and has combined pops bounded by the registry. Prefix direct links with a different parent are already current-natural; actual returned-key witnesses and stale-child coverage consequently make every final direct link and every transitive final family current-natural. Every changed original child with a nonempty final parent also carries its whole inherited current-exact group to that parent.

Completeness is now verified at the selected common header: every genuine current member's frozen representative is captured by the actual first sweep, and actual header retention plus off-chain group frames preserve its descendants. The entire final selected-header family is therefore exactly its current natural family. At each original repaired-prefix direct child, the final immediate parent is that header exactly when the child currently returns to it. Eight public declarations establish these general facts, with acceptance derived from actual successful repair where required. They do not yet establish global missing-member completeness at enclosing families or the complete final corrected R1--R3 caller. Both authoritative papers, Python/checker inputs, previous counterexamples and [unapplied correction draft](evidence/deletion_common_policy.patch) are unchanged. All claim statuses remain unchanged. Next: global enclosing-family completeness and nearest parents, then complete caller integration and the remaining reducible obligations before proceeding to the irreducible paper.

The complete successful repaired common-header normal branch now has general kernel-checked R1–R3 in [DeletionRepairedCompleteness](LNF/Reducible/DeletionRepairedCompleteness.lean). Actual ascent/release traces cover every original direct child and prove final predecessor-label closure. Off-chain exactness, actual enclosing back-source passages, current DFS placement and actual enclosing natural passages prove full final back-source saturation and entry closure. These yield all-and-only current natural family equality at EVERY header, including enclosing families and inherited groups. Strict forest extensionality gives the entire actual normal immediate-header map equal to the current static collapse map.

The actual frozen real INITIAL predecessor scan is also proved nonempty: the computed common header naturally contains the current target. The maintained caller therefore preserves the committed types and counters. Combined with actual repair type equality and exact counters, full header equality proves the complete maintained R1–R3 invariant for the successful reported-TREE normal branch with the target in the moved region. The same theorem binds its headers to the actual candidate wrapper. Eleven public declarations derive acceptance, scan nonemptiness and all semantic results from actual successful repair and source branch conditions, with no desired current forest or completed-caller correctness premise.

The [selector correction draft](evidence/deletion_common_policy.patch) remains unapplied. Both authoritative papers, algorithms/checker inputs and earlier verified counterexamples are unchanged; all claim statuses remain unchanged. The original deletion and intermediate repair claims still require statement corrections. Next: integrate all corrected dispatcher/caller branches, finish concrete DFS/backend/snapshot/cache/rollback/order/cost refinements and the remaining reducible claims, then discharge the irreducible paper.

The complete corrected reported-TREE interval-gap repair/commit/caller action now has general kernel-checked acceptance, rejection and R1–R3 in [DeletionRepairedDriver](LNF/Reducible/DeletionRepairedDriver.lean). Nine theorems and two executable definitions extend the earlier normal-branch proof to the actual computed source decisions. Source dissolution is an identity after successful non-self repair at ANY queried header, because exact current types and actual current back sources exclude an empty scan at a REDUCIBLE header; arbitrary guarded normal continuations therefore preserve repaired types and exact counters.

The post-repair driver executes the existing cached-class early guards, the unapplied repair-aware selector and the EXISTING total maintained ascent/release continuation, including literal same-head predecessor release when the first shortcut succeeds. Old TREE classification computes the saved forward flag false. All early returns, selector NONE/SOME and shortcut/release outcomes are checked internally. The full action also executes the actual repair: rejection returns NONE before commit; success commits its actual overlay/demotions and executes the driver. NONE is equivalent to failure of current augmented HU reducibility. Every actual accepted return has the maintained invariant and explicit paper ForestExact/DominanceNested/TypesCountsExact R1–R3; primitive current HU reducibility yields an actual accepted execution. No selected head, successful repair, shortcut outcome or desired current forest is supplied to the full action's acceptance theorem.

This establishes the corrected reported-TREE interval-gap branch under primitive D1/D2, old tree/target-subtree geometry and single deletion, rather than the whole deletion procedure. Rejection before LNF commit does not establish graph/DFS transaction rollback. The [source correction draft](evidence/deletion_common_policy.patch) remains unapplied, authoritative papers/programs/checkers and earlier counterexamples are unchanged, and all claim statuses remain unchanged. Next: integrate other deletion branches and caller/error interfaces, then concrete backend/DFS/snapshot/cache/transaction/order/work-charge proofs and the remaining reducible claims before irreducible.

The GENERAL corrected reported-TREE deletion action is now kernel-checked over ALL current geometric cases in [DeletionRepairedTreeDriver](LNF/Reducible/DeletionRepairedTreeDriver.lean). Its actual repair rejects exactly current augmented HU irreducibility before LNF commit. On acceptance, its actual payload is committed and the computed current ancestor test selects a real source continuation: the earlier verified forward continuation or the new separated-endpoint continuation. D2 rules out current target ancestry above the old outside source, so these cases are exhaustive. Every actual accepted result has the maintained R1–R3 invariant, dominance/nesting, complete current-oracle headers and exact semantic types/counters. Primitive current HU reducibility yields an actual accepted execution without a supplied repair result or caller outcome.

The supporting [separated-endpoint facts](LNF/Reducible/DeletionSeparatedCommon.lean), [actual release/group proofs](LNF/Reducible/DeletionSeparatedReleaseGroups.lean), [global normal completeness](LNF/Reducible/DeletionSeparatedCompleteness.lean) and [total separated driver](LNF/Reducible/DeletionSeparatedDriver.lean) cover BOTH disjoint DFS interval orders using current ancestor separation. The actual selector computes NCA in both orders; both direct-parent tests are impossible in the false-gap case. The literal current gap flag still controls the real early guard, including false-gap/unheaded-target followed by selector NONE. Actual frozen queries, sweep/release traces, current entry/back boundaries, global natural-family equality, every immediate header, both shortcut outcomes and both release modes are preserved. The already order-independent off-chain theorem and generic dissolution/type/counter frame are reused. In total, 39 theorems and 5 executable definitions advance the full reported-TREE action rather than another finite case or a supplied branch outcome.

This is the corrected abstract action under primitive old invariants, D1/D2, reported old TREE/target-subtree geometry, stable registry and single deletion. It does not verify the original false selector or the full physical Python implementation, and rejection before LNF commit is not graph/DFS transaction rollback. The [source correction draft](evidence/deletion_common_policy.patch) remains unapplied. Papers, algorithms/checkers and prior proof/counterexample artifacts are unchanged; all claim statuses and both incomplete paper flags remain unchanged. Next: combine non-tree/D3/fixed-jungle/self-edge deletion branches and caller/error interfaces, then concrete DFS/snapshot/cache/pred/container/transaction/order/work-charge refinement and all remaining reducible obligations before irreducible.

The complete CORRECTED abstract deletion action at the paper's D1–D3 interface is now kernel-checked in [DeletionReportedDriver](LNF/Reducible/DeletionReportedDriver.lean). It dispatches on the actual optional DFS report. For `NONE`, D3 and the single-edge/registry equations identify the complete current input with the fixed-jungle update; the existing self/forward/back/cross caller supplies all current R1–R3 and derives HU acceptance. For `SOME`, the exact pre-deletion target-subtree report supplies D2, deriving region, target membership and old-subtree containment before the complete corrected TREE repair/commit/caller executes. Current geometry, cached old class, guards, selector, shortcut and release outcomes are computed. A current successful repair or desired current forest is never supplied.

Ten new theorems and three definitions prove rejection exactly on current augmented HU failure, every actual accepted output's full maintained invariant, dominance/nesting, accepted current-oracle headers and exact semantic types/counters, and actual accepted execution from current HU reducibility. Rejection is possible only on a reported old TREE deletion. The formal publication client accepts exactly reducible current inputs, returns the entire old configuration snapshot on rejection, and publishes the entire current input with the computed R1–R3 state on acceptance. This is formal configuration publication; physical graph/DFS/cache/container transaction and rollback refinement remains open.

The authoritative original deletion selector and intermediate repair statement retain their verified counterexamples, and the [correction draft](evidence/deletion_common_policy.patch) remains unapplied. This result verifies the corrected abstract action under primitive old invariant, old/current validity, actual edge, stable registry, D2/D3 report and exact single removal. Both papers remain incomplete; all statuses, papers, programs, checkers and prior proof/evidence/correction artifacts are unchanged. Continue with statement reconciliation, concrete backend/class-snapshot/cache/pred/container/order/transaction and work-charge proofs, and all remaining reducible obligations before irreducible.

Adopting insertion now has [16 further kernel-checked declarations](LNF/Reducible/InsertionEntries.lean): fifteen theorems and the unchanged-edge boundary predicate. The actual computed clearing has all nonback predecessor boundaries except the single inserted edge, derived from old R1, D2 and exact single insertion by reusing the existing clearing frame. The erased graph is not assumed to be a valid DFS configuration or have an accepted static oracle. Current tree paths in a source-excluding subtree avoid that edge, so every actual successful capture there preserves every inherited family and every unchanged-edge boundary. The unchanged `repairStages` program preserves these facts and processed back sources over arbitrary such sequences, including repeats. Current TREE adoption derives the geometry for every header inside the reported new target subtree; a current preorder comparison derives the condition for later-ranked candidates.

Given that boundary and whole back-source saturation, any still missing current natural member has a new-free prefix to the insertion source and a new-free suffix from the target to its header. The existing first/last occurrence proofs are reused. They also show complete source-header membership and membership of the target vertex in every current loop containing it, without a supplied current oracle or correct target header. These facts support the actual extension's at-head return and overlay-effective target-header read.

Full adopting insertion is still incomplete. Next bind the conditional capture facts to the actual computed K prefix, prove the source-containing outer repair phases and derive the whole repair's global boundary/back saturation, then verify the literal enclosing-loop extension, exact complete forest and all verdict/probe/client behavior. Source statement corrections, physical backend/Python/cache/container/order/transaction and cost refinement also remain. All claim statuses and both incomplete paper flags are unchanged; authoritative papers, implementations, checkers, earlier proof/counterexample artifacts and the unapplied correction draft are unchanged.

The insertion proofs are now connected to the ACTUAL computed K sequence. [Exact stage factorization](LNF/Reducible/InsertionStagePrefix.lean) derives a real prefix output, proper map and suffix run from any successful whole run. [Computed candidate geometry](LNF/Reducible/InsertionCandidatePrefix.lean) proves that an adopted target subtree has source as its only outside real parent; all shared reattachment candidates are source ancestors. The strictly descending recomputation phase therefore contains every later-ranked K header in its literal leading prefix, while the exact remaining suffix contains none. Source order, duplicates and both phases are preserved; the repair executable is unchanged.

[Insertion prefix completeness](LNF/Reducible/InsertionPrefixCompleteness.lean) derives unchanged-edge boundaries, retention of every initial inherited family and coverage of EVERY later-ranked current back source, including omitted headers. Current natural upper bounds and local subtree back saturation give EXACT families at every later-ranked header in the actual prefix. The real suffix then preserves those families in both directions. Consequently the WHOLE actual committed repair is complete at every header later than source, including every header in the reported adopted target subtree. Primitive current HU reducibility yields an actual accepted repair payload with those exact-family results; a successful repair, correct prefix, wanted output map or accepted current static oracle is not supplied. These 21 theorems and three definitions establish the inner-family part of adopting insertion, rather than assuming a completed prefix.

Full adopting-insertion R1 remains open: source-containing and enclosing families, the real outer recomputation/reattachment phases, whole-repair global boundary/back saturation, exact overlay-effective target read and literal enclosing-loop extension still need proof. Exact inner families do not establish every moved header's own enclosing parent. Complete verdict/probe/client behavior, source corrections, physical backend/Python/cache/container/order/transaction and cost refinement also remain. All claim statuses and both incomplete paper flags are unchanged. Papers, programs, checkers, earlier proof/counterexample/correction artifacts and the unapplied correction draft are unchanged.

The [source-capture proof](LNF/Reducible/InsertionSourceCapture.lean) derives ordinary predecessor closure at the source from the ACTUAL prefix boundary, then uses HU and exact inner families to close all inherited captured groups. Local entry closure and back saturation prove the entire source natural family for both an actual capture and an actual empty-seed source stage.

[Whole-repair source completeness](LNF/Reducible/InsertionSourceCompleteness.lean) derives source membership in the literal reattachment suffix from the adopted TREE edge and the reported current subtree. It factors the actual suffix into real singleton runs: each candidate is source or strictly earlier, and each earlier stage frames the source family in both directions. Together with the prior actual prefix theorem, primitive current HU therefore yields an ACTUAL accepted whole repair whose committed natural families are EXACT at EVERY header with preorder at least source. No accepted source stage, wanted output forest or current static oracle is supplied. The new modules contribute 11 theorems and two definitions.

Full adopting-insertion R1 remains open. Exact source-family membership does not establish source's own containing-header link or the earlier enclosing families; the exact overlay-effective target read and literal enclosing-loop extension still need proof. Complete verdict/probe/client behavior, source reconciliation, physical backend/Python/cache/container/order/transaction and cost refinement also remain. All claim statuses and both incomplete paper flags are unchanged. Papers, programs, checkers, prior counterexample/correction artifacts and the unapplied correction draft are unchanged.

The [immediate TREE geometry](LNF/Reducible/InsertionTargetGeometry.lean) now proves that source-family membership of target is exactly its direct header read in every proper current map. The actual climb at its own header stops, and every actual later-ranked prefix capture is unable to write the adopted target. [Target-read and enclosing-phase proofs](LNF/Reducible/InsertionTargetRead.lean) derive the actual prefix/suffix executions from a whole repair result and preserve the computed clearing's target read through that literal prefix.

The new executable enclosing forest phase follows paper lines 877--882: read eff(target), query the actual overlay-aware findLH(source,head), test both literal guards, then run the existing collector with the singleton seed and perform its real body write or propagate rejection. With primitive current HU, the WHOLE actual repair reads target's header as source IFF target has an inside-source return. Other actual target headers are proved strictly earlier true current natural headers for both endpoints. For the source-headed branch, the actual target read and actual climb force the first guard exclusion. Primitive HU therefore yields ACTUAL accepting whole repair AND literal enclosing-phase runs with the same overlay, preserving exact source and all later families. These modules add 16 theorems and one executable definition; a supplied successful extension, wanted current forest or accepted current static oracle is unnecessary.

Full insertion R1 remains open: earlier enclosing families and source-containing links, the complete target NONE/earlier-header classification, all guarded enclosing captures, preceding driver guards and full verdict/probe/client behavior still need proof. Commit/type/count/physical backend/Python/cache/container/order/transaction and cost refinement also remain. All statuses and both incomplete paper flags are unchanged. Papers, programs, checkers, prior counterexample/correction artifacts and the unapplied correction draft are unchanged.

The [natural-seed collector proof](LNF/Reducible/NaturalSeedCollection.lean) now derives ACTUAL collector acceptance under current HU from graph-natural seeds, reusing the unchanged raw/lift/validation callbacks, expansion skips and worklist. Its produced body contains only current-natural keys; real body writes preserve proper links and every current return.

[Enclosing acceptance](LNF/Reducible/InsertionEnclosingAcceptance.lean) derives the literal climb's natural singleton seed from the ACTUAL whole repair's target read. It covers ALL branches: absent target, either guard exclusion, the source-header case and a positive guarded capture. Primitive current HU derives actual whole repair and enclosing outputs with proper links and current returns, without a supplied successful phase, seed certificate, wanted forest or current static oracle. An actual enclosing rejection certifies non-HU input; every final inherited member has a current return.

The executable [adopting insertion forest action](LNF/Reducible/AdoptingInsertionForest.lean) composes both literal forest phases in source order. It propagates either real rejection and retains the repair's exact demotions while updating its actual overlay. Every SOME derives both actual phase executions and the exact payload update. Primitive HU yields an ACTUAL accepted complete POST-DISPATCH two-phase action with proper final links and current returns, across all enclosing branches. These modules add 20 theorems and one executable definition.

Full insertion correctness remains open: exact all-family frames through positive enclosing captures, earlier enclosing/source-containing families, current back-source saturation/entry closure, Some implies HU, preceding driver guards, complete verdict/probe/client behavior and FULL R1 still need proof. Final commit/type/count/physical backend/Python/cache/container/order/transaction and cost refinement also remain. All statuses and both incomplete paper flags are unchanged. Papers, programs, checkers, prior counterexample/correction artifacts and the unapplied correction draft are unchanged.

A new [retained-family anchor](LNF/Reducible/InsertionRetainedConvexity.lean) connects current captures to OLD enclosing families. Current HU domination forces a later capture header onto the ACTUAL old TREE path to an old member, because each old ordinary TREE edge survives and domination cannot propagate back to the earlier start. That old TREE suffix and the old member's actual return then prove that the capture head belongs to the OLD enclosing family. No unchanged DFS topology/intervals or accepted current static oracle is assumed.

The four theorems include callee results for ACTUAL repair and natural-seeded enclosing collector bodies, deriving their natural-member conditions from real outcomes. This is a needed anchor for retained-group preservation. The affected walk includes its first valid enclosing header and can retain higher enclosing links; the literal program is unchanged.

Whole overlay preservation and full insertion R1 remain open: prove old-origin bounds for retained overlay members, transport these anchors through actual clearing/repair, and establish all new enclosing-family frames and lower bounds. Some implies HU, preceding guards, complete driver/verdict/probe/client behavior, final types/counts, physical backend/Python/cache/container/order/transaction, all costs and source reconciliation also remain. All statuses and both incomplete paper flags are unchanged. Papers, programs, checkers, prior counterexample/correction artifacts and the unapplied correction draft are unchanged.

Three new modules prove the [old-return bound](LNF/Reducible/InsertionOldReturns.lean), [old origins and exact earlier-family prefix frames](LNF/Reducible/InsertionPrefixOldOrigin.lean), and [actual prefix capture anchors](LNF/Reducible/InsertionPrefixAnchors.lean). A real return in a current subtree excluding the inserted source uses only old ordinary edges. Old domination propagates along that walk and primitive old R1 derives old-family membership. No unchanged DFS topology, current HU, correct current map or accepted current static oracle is assumed for this old-origin result.

Actual validated captures preserve the old origins of EVERY earlier enclosing-family member, including inherited members of captured groups. Literal repairStages induction then proves that at EVERY header ranked at or before source, the actual prefix family is EXACTLY its computed clearing family. Both prefix/suffix runs are derived from actual whole repair execution. Under current HU, the retained old-path anchor now transports through actual clearing and this exact frame into the ACTUAL prefix overlay for every natural capture head at or before source rank. The ten declarations are nine theorems and one proved mathematical invariant, not replacements for executable collector outputs.

These are prefix results. Complete suffix/enclosing-family frames and lower bounds, full insertion R1, Some implies HU, preceding guards, full driver/verdict/probe/client behavior, final types/counts, physical backend/Python/cache/container/order/transaction, all costs and source reconciliation remain. Papers, programs, checkers, prior proof/counterexample/correction artifacts and the unapplied correction draft are unchanged. All statuses and both incomplete paper flags are unchanged.

Four new [first-suffix retention theorems](LNF/Reducible/InsertionFirstSuffixRetention.lean) use the proved actual prefix anchors to retain EVERY existing transitive family at the literal FIRST insertion suffix stage. The generic real capture/group-write proof handles inherited members, own-header retention and later-family exact frames. The literal singleton repairStages seed/no-seed and validation branches derive their actual body and overlay; no completed first-step forest is supplied.

Whole actual rehangStages and returned rehangRepair success derive the executed prefix/suffix, first singleton result, its next proper overlay and continued tail. The computed suffix order supplies the first header's rank. Primitive old R1, valid inputs, the reported subtree/TREE/single-edge insertion, and current HU discharge the enclosing anchors using the earlier proved OLD origins and exact prefix clearing frame. No accepted current static oracle or wanted intermediate map is assumed.

Subsequent suffix/enclosing-family frames, entry closure, all newly generated enclosing-family lower bounds and full insertion R1 remain open. Some implies HU, preceding guards, complete driver/verdict/probe/client behavior, final types/counts, physical backend/Python/cache/container/order/transaction, all costs and source reconciliation also remain. Papers, programs, checkers, prior proofs/evidence/corrections and the unapplied draft are unchanged. All statuses and both incomplete paper flags are unchanged.

Twelve new theorems prove [unchanged-edge boundaries at the actual first suffix stage](LNF/Reducible/InsertionFirstSuffixEntries.lean), [the full inserted-pair boundary at the actual prefix](LNF/Reducible/InsertionSourceLoopEntries.lean), [WHOLE repair family completeness](LNF/Reducible/InsertionSourceLoopCompleteness.lean), and [exact families through BOTH actual post-dispatch forest phases](LNF/Reducible/InsertionSourceLoopForest.lean). The whole reconstruction results apply to the SOURCE-LOOP insertion case: the updated source's CURRENT natural loop contains the adopted target.

Under primitive current HU, any actual prefix family containing target also contains source: domination across the adopted real TREE edge supplies the rank bound, and the already proved actual prefix anchors supply source membership. The inserted pair's entry boundary is therefore closed in the ACTUAL prefix. The unmodified ENTIRE suffix preserves all current entries and inherited families. Computed candidate partition, real prefix/suffix executions, and omitted-candidate old R1/back-classification frames cover EVERY current back source. Real entry closure then proves every current natural member; actual whole insertion returns exclude extras. At EVERY header, including earlier enclosing headers, the committed whole repair family is EXACTLY its current natural family in this case.

The actual enclosing phase is derived to skip in this source-loop case, preserving the whole repair payload. BOTH actual post-dispatch forest phases and their HU-derived accepted result have EVERY exact current natural family. No successful callee, completed map, back saturation or accepted current static oracle is an external premise of the total HU theorem. The generic first-stage boundary result also derives the literal first singleton/tail run from whole success, using enclosing anchors rather than subtree source exclusion.

The OTHER insertion case, its enclosing-family lower bounds, complete R1/ForestExact, Some implies HU without an HU premise, preceding guards, full driver/verdict/probe/client behavior, final types/counts, physical backend/Python/cache/container/order/transaction, all costs and source reconciliation remain. Papers, programs, checkers, prior proofs/evidence/corrections and the unapplied draft are unchanged. All statuses and both incomplete paper flags are unchanged.

Five new [full source-loop insertion invariant theorems](LNF/Reducible/InsertionSourceLoopInvariant.lean) turn the preceding exact-family result into FULL R1/R2/R3 for the ACTUAL two-phase post-dispatch insertion commit. The source-loop case means the updated source's CURRENT natural loop contains the adopted target; the unchanged vertex registry is explicit.

Current HU DERIVES an actual accepted current collapse. Exact natural families and actual strict header geometry determine EVERY canonical immediate header through functional header-family extensionality. The existing complete insertion type proof gives EVERY committed type against that derived current collapse. This proves ForestExact at the actual repair commit. The existing actual commit counter proof, from the old maintained invariant, completes MaintainedInvariant. No accepted current oracle/run, correct repaired state, completed prefix/suffix or wanted map is an external premise of the full-state theorem.

The literal composed forest-phase Option program equals the actual whole repair in this case: the enclosing no-op and payload identity are derived, including the rejection branch. Both actual forest phases preserve the full maintained invariant. The total HU theorem derives actual two-phase acceptance and its REAL commit with full R1, augmented dominance, proper interval nesting, exact counters and current vertex-type/body classification; the current oracle/header witness is an output.

This closes the abstract post-dispatch state obligations FOR THE SOURCE-LOOP CASE. The OTHER insertion case, Some implies HU without an HU premise, preceding guards, full driver/verdict/probe/client behavior, physical backend/Python/cache/container/order/transaction, all costs and source reconciliation remain. Papers, programs, checkers, prior proofs/evidence/corrections and the unapplied draft are unchanged. All claim statuses and both incomplete paper flags are unchanged.

Fourteen new [erased-return](LNF/Reducible/InsertionErasedReturns.lean), [old/current source-family](LNF/Reducible/InsertionNoSourceLoopReturns.lean) and [actual no-source-loop prefix](LNF/Reducible/InsertionNoSourceLoopPrefix.lean) theorems advance the OTHER insertion case, where the adopted target is not a current natural member of source.

Actual inside returns ending at source or starting at target avoid the updated pair by first/last traversal decomposition. Source's entire natural family and target's membership in every natural family are therefore unchanged by erasing that pair in the SAME current jungle. The erased graph need not satisfy D1/HU and no erased oracle is supplied. Old source-subtree vertices and old natural returns survive actual subtree adoption. In the no-source-loop case, every current return to source is outside the moved subtree; old ordinary return edges and D2 rigidity recover old ancestry at every returning vertex. Source's entire current natural family equals its old family.

Source is proved absent from the ACTUAL affected set. An affected-chain occurrence would supply an old source-family member in the moved subtree, whose surviving natural return contradicts the case hypothesis. The actual clearing family is consequently already source's complete current natural family. The exact earlier-family prefix frame transports that completeness to the literal executed prefix. The whole actual rehangStages result and returned rehangRepair payload derive both component executions, the complete source family, every complete later family, the unchanged-pair nonback boundary and the global natural upper bound. No current HU, accepted current oracle, wanted intermediate map or successful component run is an input of these new prefix theorems.

This supplies the source-family premise for the remaining earlier suffix captures. Their complete lower bounds and restoration of every updated-pair boundary, and hence full final R1/R2/R3 for THIS case, remain unproved. The source-loop case's full abstract post-dispatch R1/R2/R3 result is retained. Full driver/verdict/probe/client behavior, Some implies HU, physical backend/Python/cache/container/order/transaction, costs and source reconciliation also remain. Papers, programs, checkers, prior proofs/evidence/corrections and the unapplied draft are unchanged. All claim statuses and both incomplete paper flags are unchanged.

Eleven new [complete-family no-op](LNF/Reducible/InsertionCompleteFamilyNoOp.lean), [literal adopted-subtree walk](LNF/Reducible/InsertionAdoptedWalk.lean), [whole recomputation/source-stage](LNF/Reducible/InsertionNoSourceLoopRecompute.lean) and [final source/later-family frame](LNF/Reducible/InsertionNoSourceLoopSourceFrame.lean) theorems advance the no-source-loop insertion case through the ACTUAL final repair payload.

At a complete natural family, every raw back source is already inherited. The real header climb reaches a key already headed by this header, so the actual lifted repair seed guard excludes it. The unmodified repairStages program skips the header, preserving the entire overlay, records/types and following Option program. For the exact adopted target subtree, the computed outside-parent registry is literally [source], and its actual shared walk starts at source followed by fresh real parents. Every tail vertex is strictly earlier than source.

In this case source is proved absent from the actual recomputation candidates, and every remaining recomputation candidate is strictly earlier. Actual whole repair success derives the ENTIRE recomputation result and real shared-walk run. Source and all later families stay complete through recomputation. Consequently the actual first reattachment stage at source is a literal no-op; its successful parent-tail execution is derived from whole success. Exact later-family frames then preserve the complete source and every later natural family at the ACTUAL final stage result and returned repair payload. No current HU, accepted current oracle, supplied prepared map, component run or assumed source-first order occurs in these new completeness premises. The two literal phases and their source-first reset are respected.

Full earlier/enclosing-family lower bounds and updated-pair boundaries, the actual enclosing extension and final R1/R2/R3 for this case remain unproved. The source-loop case's full abstract post-dispatch invariant is retained. Some implies HU, preceding guards, full driver/verdict/probe/client behavior, physical backend/Python/cache/container/order/transaction, costs and source reconciliation remain. Papers, programs, checkers, prior proofs/evidence/corrections and the unapplied draft are unchanged. All claim statuses and both incomplete paper flags are unchanged.

Twelve new [enclosing inserted-pair](LNF/Reducible/InsertionEnclosingPairEntries.lean), [accepted-validation](LNF/Reducible/InsertionEnclosingValidation.lean) and [actual composed insertion](LNF/Reducible/InsertionAdoptingPairEntries.lean) theorems close the UPDATED-PAIR predecessor boundary at EVERY effective family after BOTH real forest phases.

The actual enclosing phase preserves the target's direct header: if target is captured, it is written to the same read header. The literal negative guards resolve through the frozen source group; the positive singleton seed and successful validation capture that entire group. Source therefore lies in the target-read family or is its header. Literal last-parent header paths propagate the inserted-pair entry condition to every output family containing target. Whole action success derives both phase runs, the exact payload update and the frozen target-header provenance. No current HU/oracle, wanted boundary, supplied component success or desired map is an input of these actual-action boundary results.

Passed ACTUAL validation also gives a stronger current-return proof: natural seeds plus the validator's real raw-read checks make every collected body key current-natural without a HU premise. The repair's actual target read, adopted TREE geometry and real ordinary insertion derive the enclosing source's seed return without HU. Both accepting forest phases therefore retain proper current links and current returns from their actual success alone. Every final inherited family member is current-natural without current HU. A primitive-HU total theorem derives a real accepted action with these validated links and every inserted-pair boundary.

This proves the updated-pair boundary and the whole natural UPPER bound at the actual effective output. Unchanged-edge boundary preservation, global back saturation and the full earlier/enclosing natural-family LOWER bounds remain. Commit transfer for these new results, full no-source-loop R1/R2/R3, Some implies HU, preceding guards, full driver/verdict/probe/client behavior, physical backend/Python/cache/container/order/transaction, costs and source reconciliation remain. All earlier proofs are retained. Papers, programs, checkers, prior evidence/corrections and the unapplied draft are unchanged. All claim statuses and both incomplete paper flags are unchanged.

Seven new [actual commit-contract](LNF/Reducible/InsertionEnclosingCommit.lean) and [committed insertion forest](LNF/Reducible/InsertionCommittedForest.lean) theorems connect BOTH real insertion forest phases to the ENTIRE actual committed header map.

The actual accepting enclosing execution preserves prepared lift reads, exact last-headed writes and every earlier record. Whole composed success derives both component executions and the complete commit contract from computed clearing: every initial override is recorded, every lift read exists, every final effective value agrees with its last body write and every clearing record survives. The actual ordered commit therefore realizes EVERY final effective header, including explicit root writes and later-overwritten lift reads. No current HU/oracle, wanted committed map or assumed component run/log contract is supplied.

The stored target header equals the actual first repair's effective target read. At EVERY committed output family, the updated-pair boundary holds. Actual successful primitive adopted TREE insertion also derives strict stored header ranks and CURRENT natural returns for EVERY maintained family member without a current HU premise. A primitive-HU theorem derives a real accepted two-phase action and these actual committed shape and entry results.

The prior commit HEADER-transfer obligation for the inserted-pair boundary and full natural UPPER bound is discharged. Exact natural-family LOWER bounds for earlier/enclosing families, unchanged-edge entry preservation and global back saturation remain. Full no-source-loop exact R1/R2/R3, final type classification/composed counters, Some implies HU, preceding guards, full driver/verdict/probe/client behavior, physical backend/Python/cache/container/order/transaction, costs and source reconciliation remain. Earlier proofs, papers, programs, checkers, prior evidence/corrections and the unapplied draft are unchanged. All claim statuses and both incomplete paper flags are unchanged.

Eight new [arbitrary-seed collection frames](LNF/Reducible/InsertionCollectionFrames.lean), [literal enclosing family frame](LNF/Reducible/InsertionEnclosingFamilyFrame.lean) and [complete committed source/later families](LNF/Reducible/InsertionNoSourceLoopCommittedFamilies.lean) theorems extend no-source-loop family COMPLETENESS through BOTH real insertion forest phases and the actual ordered commit.

The actual accepted closure of frozen-query-fixed seeds contains only fixed keys, because each expansion key is the actual lifted raw read and query idempotence closes the least-closure induction. Actual successful validation plus the nonself seed guard derives proper writes. Fixed keys preserve every parent target in every later header subtree; proper old/new links then preserve each entire later family. These general theorems cover the real enclosing singleton seed, whose fixedness comes from its literal computed source query and whose head exclusion comes from the actual positive guard. The absent-target and negative-guard branches preserve the whole overlay.

Whole composed success derives both component runs and the exact payload update. In the no-source-loop case, the real first repair target read, actual current returns and inserted edge derive that every enclosing read header is strictly before source; equality would give the forbidden current source-family return of target. The actual enclosing phase therefore preserves the COMPLETE CURRENT-natural source family and EVERY later family from the actual first repair. They are now exact after BOTH forest phases and at the actual committed headers, without current HU, an assumed component run, accepted current oracle or desired final map. Primitive HU also derives a real accepted action with these exact committed families.

This discharges the source/later no-source-loop completeness extension beyond first repair. Full earlier/enclosing-family LOWER bounds, unchanged-edge entry preservation and global back saturation remain, as do full no-source-loop exact R1/R2/R3, final type classification/composed counters, Some implies HU, preceding guards, full driver/verdict/probe/client behavior, physical backend/Python/cache/container/order/transaction, costs and source reconciliation. All prior proofs are retained. Papers, programs, checkers, prior evidence/corrections and the unapplied draft are unchanged. All claim statuses and both incomplete paper flags are unchanged.

Four new [complete-current-family preservation](LNF/Reducible/InsertionCompleteFamilyFrames.lean) theorems remove rank/order restrictions on preserving any family once it is proved exactly CURRENT-natural.

The actual accepted natural fixed-seed capture derives its body returns, proper write and frozen fixed keys. Earlier-ranked captures use the later-subtree frame; later-ranked captures use current natural TREE ancestry and return composition to derive wholly inside/outside writes; equal headers use the exact already-inherited own-body frame. Every complete CURRENT family therefore survives the actual accepted capture at any relative rank, without current HU.

The ENTIRE actual accepting repairStages sequence preserves any initially complete CURRENT-natural family for ARBITRARY candidate order and repetitions, even if the sequence visits that family's header. The literal accepting enclosing singleton phase preserves any such family as well. Actual validation, computed lifts, guards and target-entry geometry derive every capture/continuation premise. These are BEFORE-state inductive invariants; the missing global family lower bounds still need proof.

This addresses preservation across interleaved recomputation/reattachment stages and later enclosing captures once current completeness has been established. Earlier/enclosing-family LOWER bounds, unchanged-edge entry preservation, global back saturation, full no-source-loop exact R1/R2/R3, final type classification/composed counters, Some implies HU, preceding guards, full driver/verdict/probe/client behavior, physical backend/Python/cache/container/order/transaction, costs and source reconciliation remain. All earlier proofs are retained, including actual committed no-source-loop source/later completeness. Papers, programs, checkers, prior evidence/corrections and the unapplied draft are unchanged. All statuses and both incomplete paper flags are unchanged.

Seven new [fixed-query backward provenance and descending anchors](LNF/Reducible/InsertionFixedQueryOrigins.lean) and [entire actual recomputation entries/back sources](LNF/Reducible/InsertionRecomputeEntries.lean) declarations extend the entry/retention proof beyond the first remaining suffix step to the ENTIRE actual recomputation.

A key still fixed for an earlier prospective query was not overwritten by a higher-ranked capture. Its stopped parent lies at or before that query, so strict ranks and actual pointwise writes recover its old fixedness and every containing-family membership. This derives the frozen natural anchors for EVERY strictly earlier future header after each actual capture. The whole actual decreasing repairStages sequence therefore preserves every unchanged-edge nonback boundary and inherited family and retains every processed current back source. Every per-stage anchor and continuation is derived; no desired after map or supplied component boundary is assumed.

Whole actual rehangStages success plus primitive old R1/D1, current D1/D2/TREE/single insertion and current HU derives both the computed prefix and the ENTIRE recomputation execution. The real prefix's anchor/boundary theorems supply the before-state invariant; actual reverse preorder/dropWhile supplies the order/bound; literal prefix/remainder partition supplies full recomputation success. Every inherited CLEARING family and unchanged-edge entry survive that phase, and every current back source at EVERY recomputation candidate is retained. The literal returned repair payload derives the same actual prepared state and real shared-walk continuation.

The shared walk RESTARTS at source, so it is a separate phase and is not treated as a continuation of the decreasing list. Full shared-walk unchanged-entry preservation, global back saturation and earlier/enclosing-family LOWER bounds remain, along with full no-source-loop exact R1/R2/R3, final type classification/composed counters, Some implies HU, preceding guards, full driver/verdict/probe/client behavior, physical backend/Python/cache/container/order/transaction, costs and source reconciliation. All earlier proofs are retained. Papers, programs, checkers, prior evidence/corrections and the unapplied draft are unchanged. All claim statuses and both incomplete paper flags are unchanged.

Four new [actual composed insertion counter proofs](LNF/Reducible/InsertionComposedCounts.lean) discharge exact counter recounting after BOTH actual forest phases.

The real repair demotion filter supplies old RED types and absence of promotion records. Actual affected-target certification derives that no effective header lookup points to a demoted header. The literal enclosing phase can promote only its frozen target header, so it cannot introduce a promotion record for any demotion. Every accepting target-read/guard/collection branch is covered.

Whole actual adoptingInsertionForestStages success derives both component executions and the unchanged demotion payload. Together with derived demotion uniqueness, the unchanged registry and initially exact counters, it supplies every ordered-commit accounting premise. The actual composed commit therefore satisfies CountsExact for its actual stored types. This theorem needs no current HU, current type oracle, desired map or supplied intermediate success. Primitive current HU and single adopted insertion additionally derive an actual accepted action with exact committed counters.

Counter recounting is now proved for both phases. Current loop-type classification and semantic R3/TypesCountsExact remain open. Shared-walk unchanged-entry preservation, full global back saturation, earlier/enclosing natural-family lower bounds, complete no-source-loop R1/R2/R3, Some implies HU, preceding guards, full driver/verdict/probe/client behavior, physical Python/DFS/cache/container/order/transaction refinement, costs and source reconciliation also remain. All earlier proofs are retained. Papers, programs, checkers, prior evidence/corrections and the unapplied draft are unchanged. All claim statuses and both incomplete paper flags are unchanged.

Five new [enclosing type and counter preservation proofs](LNF/Reducible/InsertionEnclosingTypes.lean) show that the ACTUAL enclosing phase preserves EVERY committed type and BOTH exact counters relative to the first repair commit. They also carry the CURRENT live-edge type classification for EVERY computed affected header through BOTH phases.

Computed clearing and actual candidate processing certify incoming links to affected headers and old non-RED headers. The frozen enclosing target header is not demoted. If already old RED, it remains RED in the first commit; otherwise the stronger certificate supplies its actual promotion record. Thus every positive enclosing write repeats an already RED promotion. All other recorded-header flags and the demotion payload are unchanged, so the entire committed type function is preserved. The two exact-counter theorems then derive equality of both counters under the unchanged registry and initially exact counts.

Whole actual two-phase success derives the first repair run and every intermediate certificate. No current HU, completed current oracle, desired after map or supplied component success is needed for type preservation or final affected-header classification. Every affected header's final type is RED exactly when a current live non-self back edge exists; without one, it is exactly SELF or NONE according to the current self edge.

Composed counter recounting, all enclosing type/counter preservation and final affected-header semantic classification are proved. Complete current classification at the remaining headers/full semantic R3 still needs proof. Shared-walk unchanged-entry preservation, full global back saturation, earlier/enclosing natural-family lower bounds, full no-source-loop R1/R2/R3, Some implies HU, preceding guards, full driver/verdict/probe/client behavior, physical Python/DFS/cache/container/order/transaction refinement, costs and source reconciliation also remain. All earlier proofs are retained. Papers, programs, checkers, prior evidence/corrections and the unapplied draft are unchanged. All claim statuses and both incomplete paper flags are unchanged.

Six new [global composed type and semantic R2/R3 proofs](LNF/Reducible/InsertionComposedTypes.lean) discharge EVERY final committed header's current live-edge classification and conditional R2/R3 after BOTH actual forest phases, with no source-loop case restriction.

The real repair proof now covers all four cases without a current oracle or current HU: affected headers, unaffected old RED headers with retained natural members, old non-RED candidates, and noncandidates with framed live back incidences. The moved updated target rules out an unprocessed new incidence, and non-self insertion keeps the self-edge diagonal. Actual whole composed success derives the first repair run and the complete enclosing type frame, carrying this classification to EVERY final committed header.

Primitive current HU derives the actual current collapse witness. Every final actual type equals its current static type, and exact composed counters give full TypesCountsExact. Actual validated natural returns give parent ancestry and strict intervals; HU gives dominance, proving DominanceNested for the final committed header map. A total primitive-HU theorem derives an ACTUAL accepted two-phase action and ALL these R2/R3 facts from the old maintained invariant and actual TREE/new-subtree D2/single insertion/unchanged registry. Non-self geometry and moved-target membership are derived. No current oracle, desired map, supplied component success, complete current family or source-loop case condition is assumed.

Global type classification and conditional post-dispatch R2/R3 are now proved even in the no-source-loop case. Full current R1/header/family equality remains open: shared-walk unchanged-entry preservation, full global back saturation and earlier/enclosing natural-family lower bounds still need proof. Some implies HU, preceding guards, complete driver/verdict/probe/client/rollback behavior, physical Python/DFS/cache/container/order/transaction refinement, costs and source reconciliation also remain. These R2/R3 theorems do not prove full MaintainedInvariant or R1. All earlier proofs, source-loop full invariants and no-source-loop committed source/later completeness are retained. Papers, programs, checkers, prior evidence/corrections and the unapplied draft are unchanged. All claim statuses and both incomplete paper flags are unchanged.

Seven new [enclosing closure proofs](LNF/Reducible/InsertionEnclosingClosure.lean) and [conditional complete insertion composition](LNF/Reducible/InsertionCertifiedComposition.lean) reduce the ACTUAL adopting insertion's remaining full forest proof to two EXPLICIT certificates at the first repair boundary: NonbackEntriesExcept and SaturatedBackMembers.

The enclosing proof derives every earlier capture anchor from target completeness and the literal target-header read. Its actual arbitrary-seed collection captures every required nonback predecessor group. Its actual singleton seed is fixed by the frozen source climb, and PASSED raw validation gives every returned body's naturalness without current HU. Every inherited family and every back member is retained. Combined with the actual updated-pair entry proof, this establishes ALL current nonback entries and GLOBAL back saturation after the enclosing phase. All output families are exactly current natural families. Closed families and actual parent ancestry derive current back-source dominance, accepted current collapse and HU; current reducibility, oracle, wanted output, supplied capture anchors and substitute inner runs are not assumptions.

The whole composition theorem decodes BOTH real phases from ACTUAL whole success and derives target-entry, proper/current-return links and non-self geometry from actual TREE/new-subtree D2/single insertion. With the EXPLICIT first-repair entry/back boundary certificates, it derives current HU, EVERY exact final family, the accepted current oracle, EVERY canonical committed header/type and BOTH exact counters. It proves FULL MaintainedInvariant conditionally in EVERY adopting TREE case, including no-source-loop.

The enclosing lower bound and complete conditional assembly are now proved. The whole shared repair walk still has to establish BOTH first-repair certificates; neither is a proved global postcondition. Unconditional full current R1, Some implies HU and the full maintained invariant therefore remain open. Recompute-prefix entry/retention/back coverage and all previous source/later/type/R2/R3 proofs are preserved. Preceding guards, full driver/verdict/probe/client/rollback behavior, physical Python/DFS/cache/container/order/transaction refinement, costs and source reconciliation remain. No paper-level status is promoted. Papers, programs, checkers, prior evidence/corrections and the unapplied draft are unchanged. All claim statuses and both incomplete paper flags remain unchanged.

Eleven new [actual shared-walk and candidate back-source proofs](LNF/Reducible/InsertionWalkBackSources.lean) and [global first-repair saturation proofs](LNF/Reducible/InsertionGlobalBackSources.lean) DISCHARGE EVERY current back source after BOTH ACTUAL first-repair phases, in EVERY adopting TREE case, without current HU, entry/back certificates or wanted outputs.

The literal fresh parent walk and the actual adopted-subtree walk are strictly decreasing. Its exact membership is source ancestry. Recomputation and the source-restarting shared walk have SEPARATE derived orders; their concatenation is not assumed ordered. Each actual decreasing run retains every processed back source by later-family framing alone, including skipped empty seeds and actual passed collections. Actual collections also preserve every family whose header does not enclose the query, at every rank; proper before ancestry and PASSED validation derive outside captured keys. This frames all non-walk recomputation families through the actual walk. Whole accepted repair internally derives both component runs, so ALL computed K candidates are back-saturated after BOTH phases with no HU or entry premise.

Every omitted K family is already exactly CURRENT-natural at actual clearing. K exclusion derives a current subtree disjoint from moved and excluding source. Current returns use old ordinary edges and unchanged outside ancestry, so old R1 and literal clearing exactness capture all of them. Clearing return transport gives the reverse bound. Actual complete-family frames preserve this equality through the WHOLE repair at every rank/order/repetition. Every omitted candidate's current back source is captured too. Combined with computed K coverage, this proves GLOBAL SaturatedBackMembers for the actual whole first repair, with no current HU, entry boundary, supplied component run or source-loop case restriction.

The complete adopting insertion theorem now DERIVES that global back certificate from the actual first repair and needs just ONE explicit repair-boundary certificate: NonbackEntriesExcept. With it, actual whole success derives current HU, the current collapse oracle, EVERY exact final family and canonical committed header/type, BOTH counters and FULL MaintainedInvariant. Global back saturation is now proved; unchanged-edge ENTRY closure through the whole shared walk still needs proof. Unconditional full R1, Some implies HU and the complete maintained invariant therefore remain open. Previous prefix/source/later/type/R2/R3/enclosing results are retained. Preceding guards, full driver/verdict/probe/client/rollback behavior, physical Python/DFS/cache/container/order/transaction refinement, costs and source reconciliation remain. No paper-level status is promoted. Papers, programs, checkers, prior evidence/corrections and the unapplied draft are unchanged. All claim statuses and both incomplete paper flags remain unchanged.

Eleven new [local source and nonancestor entry proofs](LNF/Reducible/InsertionSourceAndNonancestorEntries.lean) and [actual insertion family proofs](LNF/Reducible/InsertionSourceAndNonancestorFamilies.lean) establish FULL current nonback entry closure and EXACT current natural families at the source's OWN header and EVERY header that is not an ancestor of source, after the ACTUAL whole adopting TREE insertion and FINAL COMMIT. This covers ALL source-loop cases without current HU, a current oracle, wanted outputs or supplied entry/back/component certificates.

The restricted boundary includes ALL current edges. Literal initial clearing derives it from old R1, actual return transport and the adopted parent. Local tree anchors use only the selected outer family's entry boundary. Passed actual collection validation excludes source ancestry for every body key when repairing source or a nonancestor. That gives member retention and entry closure without requiring unrelated families' entries. A repair at a strict ancestor of source instead frames every source/nonancestor family completely. Consequently arbitrary actual stage orders and repetitions, including both real recomputation and source-restarting walk phases and all actual seed/validation branches, preserve this full restricted boundary. Previously proved GLOBAL back-source saturation and local reach propagation then give the exact current natural families; actual current return validation gives the upper bound. Whole success supplies both real forest runs and the target entry internally, and actual enclosing complete-family frames preserve all these equalities into final commit.

The source's OWN natural family is now exact in every case. Its immediate containing header VALUE is a different remaining obligation involving strict ancestors' families. The remaining unconditional forest/entry boundary is confined to STRICT ANCESTORS OF SOURCE. Exact ancestor families, global R1, the source's containing-header value, Some implies HU and the full maintained invariant remain open. Driver/verdict/probe/client/rollback, physical implementation refinement, costs and source reconciliation also remain. No paper status is promoted; both complete job ledgers remain honest. Papers, programs, checkers, prior proof/evidence/correction artifacts and the unapplied draft are unchanged.

Four new [local query completeness theorems](LNF/Reducible/InsertionLocalQueryCompleteness.lean) and [actual ancestor-walk base theorems](LNF/Reducible/InsertionAncestorWalkBase.lean) prepare the remaining strict-ancestor induction WITHOUT current HU or a current oracle.

A real accepted capture needs only the query's OWN before entry boundary and entry closure at its later captured inner families. Passed validation supplies their strict rank, and real raw representative closure handles gained roots while local inner entries handle inherited groups. This removes the former HU premise from local capture closure. The actual singleton query, including empty seeds and real validation branches, derives exact current natural members from those local boundaries, exact later families and actual current-return links. These before boundaries remain explicit induction hypotheses.

Whole actual first-repair success internally decodes the literal recomputation and source-restarting walk. Actual outside-chain frames rewind the already proved final nonancestor families AND full current entries to the REAL recomputation output before that restart. The actual adopted parent and fresh walk give its source-first shape; accepted whole success derives the real source singleton and strict-ancestor continuation. The proved decreasing order frames the source family through this continuation, while outside-chain frames preserve all nonancestor families. Therefore, immediately AFTER the actual source singleton and BEFORE strict ancestors run, the source's OWN family and EVERY nonancestor family already have FULL current entries and EXACT current natural members in ALL source-loop cases. No intermediate map, supplied component run, wanted family, current HU, oracle or entry/back certificate is assumed. This gives a proved actual induction base.

The remaining step is to derive each STRICT ANCESTOR'S local before entry boundary when the actual walk reaches it. Retention and the updated edge still need analysis there. Exact ancestor families, global R1, source's containing-header value, Some implies HU and the full invariant remain open; the local before boundaries have not been silently treated as established. Driver/verdict/probe/client/rollback, physical refinement, costs and source reconciliation remain. All prior results are retained, all claim statuses and both incomplete paper flags remain unchanged, and no paper-level completion is asserted.

Two new [local unchanged-edge entry theorems](LNF/Reducible/InsertionLocalErasedEntries.lean) prove ACTUAL capture and singleton preservation with exactly the inserted ordinary pair OMITTED from the entry certificate, WITHOUT current HU or a current oracle. The actual collector, graph, back classification, lifted seeds and raw validation remain CURRENT and unmodified; no erased-input validity is used. Real raw-edge transport closes captured roots, local later-key entries close inherited groups, passed body validation supplies strict rank, and only the queried family's own before boundary is needed for old members. Empty seeds and all actual validation branches are covered. Exact later natural families and a global entry certificate are not premises.

This refines the ancestor-induction obligation: the WHOLE FIRST repair must derive strict ancestors' UNCHANGED-EDGE entries, including own-before arrival boundaries and retention through preceding queries. It need not have full updated-pair entry closure at every arriving ancestor. The preceding full-current local completeness theorem remains CONDITIONAL on its stated full local before boundaries; those boundaries are not asserted to hold at every actual first-repair query. The already proved enclosing closure handles the updated pair separately from actual target entry and GLOBAL back saturation after the unchanged-edge boundary is discharged. The actual recompute/source/continuation induction bases, exact source/nonancestor families and their full current entries remain proved in all cases without HU.

Deriving the whole strict-ancestor unchanged-edge arrival/retention boundary remains open. Exact final ancestor families, global R1, source's containing-header value, Some implies HU, full driver and physical refinement, costs and source reconciliation remain open. This entry-scope correction supersedes any earlier suggestion that full inserted-pair entry closure at every arriving ancestor was a required or established induction premise. All prior proofs are retained; all claim statuses and both incomplete paper flags are unchanged.

Four new [local old-family anchor theorems](LNF/Reducible/InsertionLocalOldAnchors.lean) remove current HU/current domination from the OLD-family capture anchor in the source-chain case, while keeping its precise local entry requirements explicit.

A current unchanged-edge tree anchor now only needs its endpoint outside the omitted target subtree. It applies even when the query is a strict source ancestor, so an already captured outside-M header group can anchor a later query. For an OLD tree path from outside M into a CURRENT queried family, local queried post entries propagate ordinary nonback steps, moved-target back coverage handles current back steps, and the inserted-pair case stops at the unchanged source ancestry. D2 transports outside endpoints. This forces OLD query ancestry without current HU and without assuming unchanged topology inside M. The literal old tree return is then transported into the current query subtree, and OLD domination derived from old R1 propagates along those OLD ordinary edges to capture the query in its OLD outer family.

The ACTUAL passed collector theorem derives the needed queried post boundary, current-return upper bounds, moved back coverage and captured-root membership from local own/later BEFORE unchanged-edge entries, real validation, moved-family lower bounds and actual later-family frames. No current oracle, current reducibility, wanted body, global current entry certificate or supplied final map is used. This discharges the HU-dependent OLD anchor step under the explicit local hypotheses.

The full arriving strict-ancestor unchanged-entry/provenance/retention induction remains open. Old outer anchors must still be transported into the literal current before family, with previously captured groups tracked. The new endpoint-outside lemma supplies that group's path geometry, but does not silently assume the whole provenance or boundary. Exact final ancestor families, global R1, source's containing-header value, Some implies HU and the complete invariant remain open; enclosing closure handles the updated pair once the unchanged-edge boundary is established. Driver/client/physical refinement, costs and source reconciliation remain. All prior results, all claim statuses and both incomplete paper flags remain unchanged; original sources and the unapplied draft remain unchanged.

Eight new [actual clearing entry case proofs](LNF/Reducible/InsertionClearingEntryCases.lean) and [complete actual clearing-case invariants](LNF/Reducible/InsertionClearingCaseInvariants.lean) DISCHARGE FULL committed R1/R2/R3 and DERIVE current HU for actual adopting TREE insertion when computed clearing leaves target unheaded OR source was already an OLD tree ancestor of target. This covers ALL source-loop cases with no current HU, current oracle, supplied repair boundary, desired output map or component run. A primitive OLD real-root target is automatically a proved unheaded-clearing subcase.

A target actually unheaded at clearing belongs to no transitive family, so the inserted-pair entry is vacuous and clearing has FULL current nonback entries. For OLD source ancestry, current target membership plus the real adopted parent puts the containing outer above source. Source is outside moved by parent-rank geometry; D2 gives OLD outside source ancestry. The literal OLD tree source-to-target return and old R1 capture source in that old outer family, and exact clearing retains it because the outer is unaffected. Every inserted-pair entry is therefore ALREADY satisfied at actual clearing. Old parent NONE independently forces old header NONE by old R1 ancestry/strictness, and the literal clear/lift pass preserves it through both scan-selection branches.

Whole literal first-repair success internally supplies the real candidate run and payload overlay. FULL initial entries and EVERY inherited clearing member survive arbitrary candidate orders, repetitions and actual validation branches. The complete case theorems derive these initial and final repair boundaries internally, together with previously proved GLOBAL back saturation. Actual enclosing closure derives current HU and the current oracle, and the real two-phase commit then has EVERY exact natural family and canonical header/type, BOTH exact counters and FULL MaintainedInvariant. The combined theorem covers actual clearing target NONE OR OLD source-to-target ancestry.

The remaining GENERAL forest case is explicitly a target still HEADED after actual clearing with source NOT an OLD ancestor of target. Its whole strict-ancestor unchanged-edge arrival/provenance/retention boundary and current outer-anchor transport remain open. General whole R1/Some-implies-HU/full invariant are not claimed complete. Driver/verdict/probe/client/rollback, physical refinement, costs and source reconciliation remain open. Papers, programs, checkers, earlier proofs/evidence/corrections and the unapplied draft are unchanged. Both complete paper ledgers retain all claim statuses and incomplete flags; no paper-level promotion is made.

Five further kernel-checked theorems in InsertionSourceRestartDisjoint and InsertionSourceRestartEntries DERIVE and handle the source-restart exclusion in the precise remaining accepting TREE case: the ACTUAL computed clearing target has a header and source is NOT an OLD tree ancestor of target. Literal whole first-repair success supplies its computed recomputation output, actual source singleton and actual strict-ancestor continuation. The already proved after-source restricted invariant gives FULL current entries at source and exact current natural families at source and every nonancestor. Actual clearing current-return links and the two literal repair runs derive current-natural upper bounds at that actual middle state. Every moved header is strictly later than source, hence a nonancestor, and its exact middle family supplies all current back sources. A surviving computed target header gives an OLD outer-to-target tree path via exact clearing and old R1, and its current proper link plus the actual adopted parent put its outer above source and outside M. If target were current-natural at source, the actual source family would contain it; the local unchanged-edge source boundary and moved back coverage would force OLD source-to-target ancestry along that OLD path, contradicting the primitive case condition. Hence target is NOT a current natural source member. Full actual source entries propagate any hypothetical moved source-family member along the current target subtree back to target. Therefore the ENTIRE current natural source family is DISJOINT from M. This is DERIVED from actual success, not a supplied no-source-loop or no-moved-member premise. Actual successful source collections write NO moved key, for arbitrary proper arriving maps, by real body naturalness.

The source restart now has its own proved unchanged-edge entry and ALL arriving-member preservation theorem WITHOUT current HU, current oracle, supplied capture anchors or a global descending order. A generic singleton theorem derives every earlier enclosing capture anchor from the arriving NonbackEntriesExcept and the fact that its natural keys avoid the omitted target subtree. The accepted complementary case DERIVES that endpoint exclusion at source as above, covering seeded/skip/reject branches of the actual singleton and allowing a source loop entirely outside M. The BEFORE unchanged-edge entry boundary remains EXPLICIT. This does NOT assert that the general recomputation output already has that boundary, or that strict-ancestor arrival/provenance/retention and transport to current anchors are finished. Recompute followed by a source restart is NOT asserted globally decreasing. The previous eight complete computed-unheaded/old-root/OLD-source-ancestor committed-invariant case results remain intact. Next finish the decreasing recomputation suffix's global unchanged-edge entry/member-retention induction using local OLD anchors plus old-origin/prior-query provenance, apply the now proved source-restart rule, then finish the actual decreasing strict-ancestor continuation and bind the resulting first-repair boundary to enclosing closure and actual ordered commit. Driver guards and verdict/client interfaces, physical DFS/Python/backend/cache/container/order refinement, source reconciliation and all required cost/evidence obligations remain unfinished. All paper/program/checker and prior correction/proof artifact hashes and claim statuses are unchanged; both full-paper flags stay FALSE.

Two further kernel-checked theorems in InsertionProvenanceAnchors prove the local initial-or-processed-origin capture step needed for the decreasing recomputation and strict-ancestor induction, WITHOUT current HU or a current collapse oracle. A processed outside-target query carrying an inherited key supplies an enclosing anchor for the next query: actual current tree ancestry comparability and the strict preorder comparison put the processed query below the next one; arriving NonbackEntriesExcept then propagates its retained membership along that current outside-target tree path. In the old-initial case, exact computed-clearing membership identifies an unaffected outer and its OLD member. The actual passed local capture, arriving own/later unchanged-edge entries, actual current return links and moved-family lower coverage derive the OLD outer-to-query anchor. Exact clearing places the query back in its computed initial outer family, and initial-member retention transports that anchor into the arriving map. These internally derived capture anchors give ALL unchanged-edge entry preservation and ALL arriving-member retention for the real body write.

The BEFORE entry/return invariants, moved-family lower bound, computed-initial-member retention and initial-or-processed-query provenance are EXPLICIT hypotheses of this local rule. This is NOT a claim that those invariants have already been established for the complete general run. The previous source-restart proof derives source-family disjointness from M in the accepted computed-headed/OLD-nonancestor case, and handles the source singleton separately; a source loop outside M is allowed, and the combined recomputation/restarting walk is NOT assumed globally decreasing. Next bind the actual early-prefix old-origin frame to these invariants, preserve old-initial versus processed-query ancestry provenance and initial retention through the real decreasing recomputation suffix, apply the proved source-restart rule, then preserve them through the actual strict-ancestor continuation. Enclosing closure and actual ordered commit can use the resulting whole first-repair entry boundary. Preceding drivers/guards/verdict/client interfaces, physical DFS/Python/backend/cache/container/order refinement, source reconciliation and cost/evidence obligations remain open. No claim status or full-paper flag is promoted; all prior paper/program/checker/correction/proof hashes remain unchanged.

Eight further kernel-checked theorems and one provenance definition in InsertionFamilyOrigins, InsertionDescendingOrigins and InsertionRecomputeWithoutHU DISCHARGE the ENTIRE actual recomputation's unchanged-edge entry boundary and ALL computed-clearing-member retention WITHOUT current HU, a current collapse oracle, supplied intermediate/component/output certificates or any source-loop restriction. This holds in ALL accepting adopting TREE cases, not only the previously completed clearing subclasses. The simultaneous decreasing-sequence induction tracks actual initial-versus-processed-query origins, current returns, all unchanged-edge entries, all arriving-member retention and moved-family lower coverage. A real body write preserves ancestry provenance through genuine natural captured keys and inherited current-return groups; carried processed-query links use the retention derived by the simultaneous entry step. Every bounded query is outside M by adopted-parent ranks. Source-chain captures derive actual enclosing anchors from OLD initial members or later processed outside-M queries; queries outside source's ancestor chain derive natural-key endpoint exclusion from current tree comparability. Seeded, skipped and rejected branches of literal singleton and whole-sequence execution are handled. The generic sequence's initial entry/return/moved-lower/initial-retention/provenance invariants remain explicit, but the ACTUAL whole-repair theorem DERIVES every one from primitive old R1/current D1/D2/TREE/single insertion and real runs.

The actual early-prefix old-origin theorem was re-read and used: every earlier family at the literal prefix output is EXACTLY its computed clearing family, and its member has an unaffected OLD origin. Actual prefix success already derives entry closure and ALL initial retention. Every future recomputation-suffix/shared-walk query is at or before source; every M header is strictly after source. Literal later-family frames therefore rewind the previously proved exact final protected M families to DERIVE complete M lower coverage at the real prefix boundary. Current clearing returns and the actual prefix run derive the arriving current-return links. Strict decreasing recomputation suffix order and these derived bases then give actual recomputation output entries/retention/provenance/current returns and EXACT moved families. Independent real decreasing-run back saturation supplies EVERY recomputation candidate's current back sources. The real shared-walk continuation is also output, not assumed correct.

For the complementary accepting case where computed clearing target is headed and source is NOT an OLD target ancestor, the ACTUAL source-restart theorem now DERIVES its before entry boundary from that NoHU recomputation result. Actual whole success supplies literal recompute/source/strict-ancestor-rest runs; previously proved source natural-family disjointness from M supplies source's endpoint anchors. FULL unchanged-edge entries and ALL computed-clearing-member retention are therefore proved immediately AFTER the actual source singleton, with NO before/output certificate or no-source-loop premise. A source loop outside M remains allowed.

The remaining general first-repair boundary is NOW the ACTUAL strict-ancestor rest AFTER this source restart. Recompute plus restarted walk is NOT globally decreasing: recomputation origins can have ranks EARLIER than a prospective walk query, so the new later-processed-origin rule must not be applied to all of them without justification. Next handle repeat recomputation headers using actual back-source saturation/seed exclusion or complete-family frames, and derive suitable anchors/provenance for remaining walk-only queries before composing enclosing closure and real ordered commit. The previously proved complete computed-unheaded/old-root/OLD-source-ancestor committed-invariant cases remain unchanged. Preceding driver/guard/verdict/client interfaces, physical DFS/Python/backend/cache/container/order refinement, source reconciliation and all cost/evidence obligations remain open. No claim status or full-paper flag is promoted; all prior paper/program/checker/correction/proof artifacts remain unchanged.

Ten further kernel-checked theorems in InsertionRepeatedBackNoOp, InsertionRepeatedWalkBoundary and InsertionOldCycleRanks advance the ACTUAL strict-ancestor walk without assuming current HU. Own back-source saturation, rather than full natural-family completeness, excludes EVERY lifted repair seed using the literal climb and not-already-headed guard. Such a query leaves the ENTIRE overlay, records/types, Option verdict and arbitrary following run unchanged. ANY list of already back-saturated queries is therefore a literal no-op, for arbitrary order and repetitions. The actual post-source theorem DERIVES retention of ALL prepared members and hence EVERY recomputation back source from the actual recomputation and source singleton; no supplied back/entry/output certificate or source-no-loop premise is used. The WHOLE initial repeated-query prefix of the actual strict-ancestor rest returns EXACTLY that same post-source overlay, and the real residual run, global unchanged-edge entries and ALL computed-clearing retention are DERIVED at its boundary.

A new witness theorem proves that the complementary accepting computed-headed/OLD-source-nonancestor case's residual is NECESSARILY nonempty: its surviving computed target header is a STRICT current source ancestor outside recomputation. Exact clearing excludes that header from A; parent ranks exclude M; the already proved current source-target natural exclusion prevents the header from being source. Actual ancestry-walk membership puts it in the residual after all initial repeats. Thus treating the ENTIRE walk as repeated recomputation queries would be invalid. Later interleaved repeats are not automatically asserted no-op after arbitrary unproved new captures.

Four DFS-cycle/back-source theorems provide the next stronger walk-query rule. The minimum-rank vertex on an ordinary return is a real tree ancestor of its endpoint. A region excluding every proper such ancestor forces the endpoint rank to bound the returning start; applying this to each suffix localizes a whole ordinary cycle in the endpoint's real tree subtree, without HU or monotone ordinary-edge order. If a current source-chain header was an OLD target ancestor, a current back source in M is an OLD natural member at that header. The OLD head-to-target tree walk and CURRENT target-to-raw tree walk plus raw back edge form an OLD ordinary cycle. Current internal moved-tree edges are OLD ordinary edges because their sources lie in M and hence differ from the inserted source. D2 excludes every OLD moved ancestor of the outside header; the new minimum-cycle rank rule localizes that OLD cycle. Outside raw vertices instead transport their ancestry directly through D2. Consequently, an unaffected OLD target ancestor already has EVERY current back source in its ACTUAL computed clearing family: old R1 captures these old natural members and exact clearing retains them. This primitive initial saturation theorem does NOT assume successful repair, current HU, a desired family or a back certificate.

Next use this proved initial saturation, actual initial/prepared-member retention and literal seed exclusion to skip rest queries that were recomputed OR are OLD target ancestors. For remaining headers that are NOT OLD target ancestors, derive that any ACTUAL passed body has no moved key: use arriving global unchanged-edge entries to derive post-query local erased entries; propagate an assumed captured moved key to target along the current target subtree (whose tree sources cannot be the inserted source); use the surviving clearing header's OLD target path, real current returns and moved back coverage with old_tree_member_query_ancestor to contradict OLD nonancestry. If completed, these endpoint exclusions derive all capture anchors and simultaneous entry/member retention for that remaining class, allowing the literal decreasing rest induction without misusing earlier recomputation origins or a global concatenated ordering. This remaining capture rule and complete walk/composition are NOT asserted proved here. General drivers/guards/verdict/client interfaces, physical DFS/Python/backend/cache/container/order refinement, source reconciliation and every cost/evidence obligation remain open. No claim status or paper-completion flag is promoted; all prior papers/programs/checkers and correction/proof artifacts remain unchanged.

Eight further kernel-checked theorems in InsertionWalkCaptureExclusion, InsertionClassifiedWalk and InsertionFullEntriesWithoutHU CLOSE the previously open GENERAL ACTUAL first-repair unchanged-edge entry obligation, and derive the ENTIRE abstract accepting adopting-insertion forest invariant WITHOUT assuming current HU or supplying an entry/back/output certificate.

A local erased tree anchor propagates membership up a real tree path when its anchor is outside the omitted edge source's ancestor chain; only the queried family's entries are needed, with no erased-input validity premise. At a CURRENT source ancestor which was NOT an OLD target ancestor, EVERY key in the literal accepted capture body is outside M. This is DERIVED from the ACTUAL computed clearing target header, own post-query erased entries, current return links and moved back coverage. A hypothetical moved captured key would anchor target in the post-query family, and the independently proved old-tree local-query argument would force OLD target ancestry, contradicting the query class. No current HU, selected body or desired output is assumed. This exclusion DERIVES every enclosing tree anchor, hence preservation of EVERY arriving member and EVERY unchanged-edge entry.

The classified literal singleton and ENTIRE source-ancestor sequence handle ANY order and repetitions. Recomputed queries reuse baseline own-back saturation retained through prior captures; unaffected OLD target ancestors reuse own-back saturation in ACTUAL computed clearing; other accepted captures derive the moved-key exclusion above. Real before entry/return/moved-lower and baseline-retention invariants remain explicit in these generic compositional lemmas. No global order across the source restart, processed-origin rank condition, natural-family oracle or current HU is supplied.

The complementary computed-headed/OLD-source-nonancestor theorem BINDS those generic starting invariants to ACTUAL recompute/source/rest runs derived from WHOLE first-repair success. Actual current return links follow literal stages; moved lower families rewind the independently proved protected-family invariant through real later-family frames, avoiding circular whole-walk correctness. It derives GLOBAL unchanged-edge entries and retains EVERY computed-clearing member at the ACTUAL first-repair output. The GENERAL theorem decides computed target NONE/SOME and OLD source ancestry internally, combining this proof with the already verified full-clearing cases. Thus the formerly open general strict-ancestor/restart/first-repair entry obligation is discharged for ALL abstract accepting adopting-insertion cases, including source loops.

adoptingInsertionForestStages_invariant_without_hu then derives CURRENT HU AND FULL ORDERED COMMITTED R1/R2/R3, TYPES AND BOTH COUNTERS from the PRIMITIVE old maintained invariant, old/current validity, D2, same registry, the single inserted ordinary edge, actual current adopted tree edge/subtree and literal whole forest-stage success. BOTH actual first-repair entry and back certificates are DERIVED internally. No current HU, source-no-loop, target-root/header/old-ancestry restriction, wanted map or per-stage/capture certificate is input.

This milestone closes the GENERAL ABSTRACT FOREST COMPOSITION boundary. It does not verify preliminary driver/guard ordering, every report/reject/rollback/client interface, concrete DFS/Python/backend/cache/container/order refinement, cost/evidence claims or source-statement reconciliation. Those remain open; original refuted claims and correction artifacts remain in review and unapplied. No paper claim status or completion flag is promoted. Both full job ledgers are rendered; all prior papers/programs/checkers and correction/proof artifacts remain unchanged.

Seventeen further kernel-checked theorems and six executable/contract/client definitions in InsertionNonTreeDriver, InsertionTreeDriver and InsertionReportedDriver complete the GENERAL ABSTRACT INSERTION DRIVER, VERDICT AND PUBLICATION INTERFACE at the primitive D1--D3 boundary. They build on the now-complete general adopting forest composition; no current HU, wanted output forest, accepted repair, per-capture/entry/back certificate or selected successful branch is supplied.

The COMPLETE fixed-jungle non-TREE dispatcher computes self/forward/back/cross cases. SELF updates its actual semantic type/counter; FORWARD runs the existing actual second-entry guard; BACK runs the real singleton collector or headed early return; CROSS computes the loop-free target fast return or the real guarded enclosing collector/commit. Its impossible TREE case is excluded only by the primitive backend parent relation. Kernel proofs derive NONE EXACTLY IFF the updated input is not HU-reducible and full current R1--R3/counters for EVERY actual SOME result. No updated collapse output is an input premise.

The TREE action performs the ACTUAL two forest phases followed by the SAME ordered overlay/demotion commit. The general invariant derives current HU for every actual accepted final forest, while primitive HU derives actual acceptance of both phases; therefore the WHOLE TREE ACTION's NONE is EXACTLY non-HU, with full R1--R3 on every actual SOME. Primitive adopted parent geometry also derives source inequality, TREE classification and excludes every earlier enum branch. Two added guard-correspondence theorems go further: the ACTUAL raw source parent/timestamp forward, cross and back flags plus nonparent cross-extension flag are ALL false on an adopted TREE edge, independently of recorded target headers. For non-self pairs, enum forward/back cases are EXACTLY the source parent-and-interval tests, and enum cross is EXACTLY the source disjoint-interval-gap test. This closes preceding abstract guard correspondence rather than assuming a passed guard or chosen outcome.

InsertionReportContract specifies stable registry, exactly one ordinary edge insertion, fixed complete jungle/timestamps on NONE/non-TREE, and the ACTUAL CURRENT target subtree plus unchanged outside parents on SOME/TREE. Old/current ValidInput supply D1. The input contract supplies no current loop arrays, desired forest, success or rejection. insertionReport_nonTree_current_eq transports the ENTIRE current input to the fixed-jungle update. executeSourceInsertionReported COMPUTES all reported branches, actual guards, collector/repair failures and ordered commits. Kernel proofs establish WHOLE reported NONE IFF not-HU, derive actual full accepting execution from HU, and derive FULL maintained R1/R2/R3, dominance/nesting, current collapse-oracle equality, semantic types and both counters from EVERY actual accepting result in ALL classes and TREE geometries.

The abstract insertReportedClient publishes current graph/jungle/loop arrays together on actual acceptance, whose Boolean is EXACTLY current HU. ANY rejection returns the literal COMPLETE old snapshot, including graph, jungle/timestamps, headers, types and both counters. A formal read-only publication probe has the SAME whole-action Boolean verdict in ALL branches and ALWAYS retains the exact full old snapshot. This probe uses the same PURE action to determine its flag and never publishes its computed state; physical Python skip-commit/DFS restoration/effect correspondence is NOT claimed by that publication wrapper.

The previously open GENERAL ABSTRACT INSERTION driver/reject/verdict/client boundary is now discharged at the primitive D1--D3 mathematical interface. Remaining work includes physical DFS/CFG/Python/cache/container/order/transaction refinement, source-statement reconciliation (including original refuted deletion/repair claims and unapplied corrections), and every cost/evidence obligation. The actual backend implementation must still be shown to satisfy the report contract. Neither paper is fully verified; no claim status, original claim or checker is weakened/promoted. Both complete job ledgers are rendered, with all prior authoritative papers/programs/checkers and correction/proof artifacts preserved.

Seven further kernel-checked theorems and four source-probe/client definitions in InsertionSourceProbe close the ABSTRACT SOURCE SKIP-COMMIT PROBE boundary in ALL insertion classes and report cases. The new executable does NOT call the whole apply action to determine its verdict and does NOT evaluate ordered commit. SELF returns true BEFORE any semantic type/counter update. FORWARD uses the actual existing guard probe; BACK uses the actual singleton/early-headed collector probe; CROSS computes its loop-free return or actual guard/collector probe. The primitive non-TREE parent relation excludes the impossible TREE classifier case. The TREE probe runs the ACTUAL repair, target overlay read, climb, enclosing guard and collector phases and tests that forest result directly, with no commitOverlay/promotion/demotion/count update call.

The NON-TREE and TREE probe/apply agreement proofs are PURE guard/collector computation facts. They require no current HU, desired forest, accepted repair, passed closure, updated oracle or output correctness certificate. The whole probeSourceInsertionReported derives the correct NONE/SOME report dispatch from the same primitive InsertionReportContract and computes its own actual source probes; its Boolean equals the ENTIRE executeSourceInsertionReported action's isSome in every case. Kernel proofs explicitly resolve dependent classifier/header matches and impossible TREE cases, rather than substituting the apply action or assuming selected outcomes.

probeSourceReportedClient uses this GENUINE skip-commit executable and retains the literal COMPLETE old snapshot. It equals the previous publication-only probe as a WHOLE OperationResult, agrees exactly with apply's Boolean, and has the same full old graph/jungle/timestamps/headers/semantic types/both counters on either acceptance or rejection. Primitive old maintained invariant and D1--D3 derive its Boolean EXACTLY IFF current HU. The updated input's reducibility is a conclusion of the verdict theorem, not a success certificate supplied to the executable.

This discharges the previous distinction between a pure publication probe whose flag used apply and a faithful SOURCE EXECUTABLE that omits commit evaluation. General abstract insertion forest/driver/verdict/client and skip-commit probe boundaries are now complete at the D1--D3 mathematical interface. Remaining work includes proving actual DFS/CFG/Python/cache/container/order/transaction implementations meet those interfaces, physical probe effect/DFS restoration refinement, cost/evidence claims and source-statement reconciliation, including original refuted claims and unapplied corrections. No claim status, original statement, completion flag or checker is weakened/promoted. Both complete job ledgers are rendered; all 17 immutable inputs and 89 prior proof/correction artifacts remain unchanged.

Nine kernel-checked theorems in AcyclicForest discharge the GENERAL DAG EMPTY-LNF clause of red:inline:acyclic_empty using the ACTUAL total static collapse, not a desired empty output or supplied accepted oracle. The existing standard Acyclic relation excludes every ordinary self edge. An ordinary back edge plus its valid real tree path would be a directed cycle; thus ALL ordinary back sources are absent. EVERY lifted/raw static seed is therefore absent for ANY arriving owner/state, without a correct-family/owner certificate.

The actual static step from initialState computes its seedless branch and NONHEADER mark and is EXACTLY an identity. The ENTIRE collapseStages run returns initialState for ANY finite candidate list, ANY order and repetitions. Binding this result to the ACTUAL reversePreorder scan proves collapse I = some initialState on EVERY valid jungle of a DAG, without assuming HU, successful collapse, complete/unique registry, empty body or header map. The derived output has EVERY header NONE, EVERY body empty, identity owners and EVERY type NONHEADER. Two valid acyclic inputs, even with different edge sets/jungles/scan orders, have the SAME entire empty collapse result. The standard augmented-HU criterion also follows internally from absent ordinary back edges, with no current acceptance certificate.

red:inline:acyclic_empty moves from OPEN to PARTIAL because its universal DAG empty-forest clause is now kernel-proved. The ORIGINAL paired clause requiring concrete graphs with equal forests but DIFFERENT DOMINATOR TREES is STILL OPEN; red:inline:idom_counterexample remains OPEN. The next mathematical target is the exact manuscript four-real-vertex witness r->a->v, r->b, then add b->v: prove old idom(v)=a and new idom(v)=r, both graph/jungle configurations valid and acyclic, and both ACTUAL static forests identical/empty. Immediate-dominator semantics and all witness clauses must be proved rather than supplied as assumptions. No original statement, source, checker, complete-status flag or witness requirement is weakened.

The earlier abstract full insertion forest/driver/client/true skip-commit probe boundaries remain discharged. Physical DFS/CFG/Python/cache/container/order/transaction refinement, cost/evidence obligations, other mathematical claims, source-statement reconciliation and the original refuted/unapplied correction artifacts remain outstanding. Both complete job ledgers are rendered. All 17 immutable inputs and all 90 prior correction/proof artifacts remain unchanged. Neither paper is fully verified; reducible remains first.

The EXACT manuscript DAG/dominator witness is now fully kernel-checked in DominatorWitnessData and DominatorWitness, with 39 audited data/program/proof declarations in two modules. This completes BOTH red:inline:acyclic_empty (generic DAG empty-forest theorem plus concrete different-dominator-tree example) and red:inline:idom_counterexample. Both move to VERIFIED with exact statement review; no original clause, source hash or checker is weakened.

The four real vertices are r,a,v,b. OLD ordinary edges are exactly r->a, a->v, r->b; CURRENT adds exactly b->v and retains the entire jungle and timestamps. Both actual input configurations are constructed from finite arithmetic IntervalTreeData, and their ValidInput proofs follow internally from real tree edges and actual interval edge classes. Both directed graphs are standard Acyclic, derived from a decreasing finite edge rank; both reach EVERY real vertex from the REAL entry r. The ACTUAL sorted static collapses are DERIVED to return the SAME complete initialState, with every header NONE, by the already verified general AcyclicForest theorem. Accepted output, desired forest and backend/collapse outcomes are not correctness inputs.

Actual path-dominance, not a supplied dominator table or merely an arbitrary equation solution, is used. The independently proved dominates_nonroot_recurrence and dominates_at_root_iff derive the complete predecessor-based dominator facts. a and b each have only predecessor r; OLD v has only predecessor a, whereas CURRENT v has both a and b. Thus OLD Dom(v) is EXACTLY {v,a,r}, and CURRENT Dom(v) is EXACTLY {v,r}. Both ENTIRE DominatorParents records are verified, including every strict-parent and nearest-parent clause for ALL real vertices. The already proved dominator_parent_unique theorem then identifies the ACTUAL canonicalDominatorParents parent functions with those verified constructions. In particular the unique canonical OLD idom(v)=a and CURRENT idom(v)=r, and the two complete canonical parent functions are proved unequal.

dominatorCounterexample bundles ALL original witness obligations as conclusions: both valid configurations, both DAGs, both real-root flows, exact single b->v insertion, unchanged jungle, both actual empty static runs, all NONE headers, canonical old/new v parents and different entire dominator trees. No idom table, correct desired output, reachability, acyclicity or accepted run is supplied as an input premise. The universal DAG empty-LNF half remains covered by all retained AcyclicForest roots. This proves equal forests cannot determine the dominator tree and empty loop-membership changes do not localize idom changes in the stated example.

The external loop-collapse/DAG/expansion dominance reduction, empirical 8,634-operation experiment provenance/arithmetic, physical backend/DFS/Python/cache/container/order/transaction refinement, costs/evidence and other original mathematical/source-reconciliation obligations remain tracked separately and OPEN/PARTIAL/REVIEW as before. All original paper/program/checker hashes and 91 prior proof/correction artifacts remain unchanged. Both complete job ledgers are rendered; neither whole paper is fully verified and reducible remains first.

This dominator checkpoint also begins tracking 29 EXISTING shared dependency sources through the imported DominatorTree/FlatSEM proof chain. They were not authored or edited by this work. The full unchanged checker now audits 277 reachable sources and 2391 declaration roots; all newly consumed dependency hashes are pinned in the checkpoint alongside the two new local proof modules.

Multi-source jungle dependence now has two internally constructed SAME-ordinary-graph witnesses and a diagnostic of the manuscript's stronger example. JungleWitnessData and JungleWitness contribute 73 new audited declarations (45 theorems and 28 definitions) in two modules. The original red:inline:jungle_dependence row moves from OPEN/PENDING to PARTIAL/PARTIAL. It is not marked VERIFIED: the complete source paragraph contains a more specific compound configuration and an arrival-order assertion that these finite witnesses do not discharge.

The fixed named real entry r is isolated. All three jungles are arithmetic IntervalTreeData.toJungle constructions: real tree edges, exact interval edge classes, complete registration and uniqueness derive all SIX actual ValidInput configurations internally. Ordinary graph-path induction proves every other real vertex unreachable from r; no absence of reachability is assumed. The first ordinary graph has only a->b and b->a, with u also isolated. Rooting the cycle at a versus b gives two valid, accepted configurations with different ACTUAL sorted static results. Their entire immediate-header functions, direct body functions and type functions are computed and kernel-checked: at a, header(b)=a, body(a)=[b] and a is REDUCIBLE; at b, header(a)=b, body(b)=[a] and b is REDUCIBLE. The real back edges are opposite. The two entire header functions and actual static outputs are proved unequal.

The second ordinary graph has exactly u->a, a->b and b->a. A jungle with tree u->a->b accepts, with header(b)=a. A jungle rooted at b with b->a and u as a separate virtual-root child rejects. Both retain ALL real edges and the same named isolated r. Both actual collapse runs, the opposite JReducible verdicts, and the opposite standard augmented-HU verdicts are derived as conclusions from the verified program and static correctness theorems. No desired output, accepted run, reducibility assumption, header table or correctness certificate is supplied as an input premise.

All actual reversePreorder lists are identified from the library's proved mergeSort permutation and sortedness theorems plus injective timestamps. The exact equality with collapseStagesFuel then permits ordinary kernel decide on the finite collector. The well-founded sorting/collector implementations are not replaced or weakened. noGraphOnlyForest and noGraphOnlyReducibility prove that NO graph-only header oracle or reducibility predicate can agree with EVERY accepted/valid multi-source graph-jungle configuration, respectively.

The paragraph's stronger wording requires separate source reconciliation. Its condition mentioning external predecessors of BOTH cycle vertices does not by itself guarantee that either direct cycle-root choice is reducible: the diagnostic graph with exactly u->a, u->b, a->b and b->a has a real external predecessor u of both members, with u,a,b all unreachable from r; BOTH internally verified jungles rooted at a or b reject, and both augmented graphs are proved non-HU. bothEntriesPreventAcceptance proves this insufficiency. It does not establish nonexistence of a differently specified larger graph/policy. The precise compound example with external predecessors of both members plus the third entry component, and the claimed realization by physical backend edge-arrival order, remain explicitly unfinished. The two generic mathematical dependence clauses are complete; the full original row is honestly partial.

Both original manuscripts, programs, ledger/checker tools, all 17 immutable input hashes and all 122 prior proof/correction/dependency artifacts remain unchanged. All existing proof roots and statuses outside this scoped row are retained. Both complete job ledgers are rendered, neither paper is fully verified, and reducible remains first.

The original complexity scope now has a structural depth development and a kernel-checked counterexample to TWO exact numerical claims. ParentDepth, DepthCosts, SeedScanCostWitnessData and SeedScanCostWitness add 93 audited declarations (68 theorems and 25 definitions) in four modules. No original mathematical claim is promoted to VERIFIED. red:inline:cost_model and red:prop:work move from OPEN/PENDING to PARTIAL/PARTIAL; red:inline:cost_multiplicity and red:cor:worst move from OPEN/PENDING to REVIEW/PENDING because the original |K|<=n and sum_K indegree<=m clauses are FALSE for the stated candidate SEQUENCE.

ParentDepth is the actual real parent-chain length from the virtual root, with each real/virtual parent arc increasing it exactly by one. Timestamps justify termination only and are not cost parameters. All-and-only real ancestors occur in the chain and it is duplicate-free. The maximum over the complete finite registry is the structural jungle depth; positivity for an existing vertex and d<=n are derived internally. DepthCosts uses the EXISTING operational ClimbRun to bound real header traversals plus the final stop inspection by actual source depth. Actual proper frozen-overlay and actual static-stage links supply the ancestry hypotheses; no wanted depth bound or result table is assumed. Actual freshAncestors length, shared root-walk lengths, and both actual computed candidate phases are bounded. Old header walks and current overlay/root walks must use their corresponding jungles; the original full old/current depth/cost interpretation and prototype operation accounting remain unfinished.

Crucially, phase-local uniqueness does not imply uniqueness of the entire concatenated sequence. The verified actual repairCandidates bound is <=2n in general. The original Algorithm rehangRepair and its unchanged Python _rehang_repair restart phase b with seen_heads empty. The original repair-proof paragraph explicitly defines K as the sequence processed by phase a followed by phase b. A header already scanned in phase a can therefore cause a SECOND genuine predecessor seed scan in phase b, even when that second collector is seedless.

The EXACT five-real-vertex witness has entry u and OLD tree u->a->c with children b and z of c. OLD ordinary edges are u->a,a->c,c->b,c->z,z->b,b->c. All vertices are reachable from the real entry u and the actual old static collapse accepts: c heads the loop with members b,z. Delete exactly the OLD TREE edge c->b. CURRENT tree parents reattach only b below z; all outside parents are unchanged and moved=[b] is proved exactly the OLD subtree. All current ordinary edges are retained except c->b. Arithmetic IntervalTreeData constructs BOTH valid DFS configurations; both real-entry reachabilities, both ACTUAL accepted static runs, old/current header/type facts and both standard augmented-HU facts are proved internally. The complete primitive DeletionReportContract (D1--D3 boundary together with the two ValidInput proofs) is a conclusion.

The ACTUAL affected-set computation is A=[c]. Its sorted recompute phase is [b,c], and its fresh shared reattachment root phase is [z,c,a,u]. Thus the actual K is [b,c,z,c,a,u], with c appearing twice. The kernel proves |K|=6>n=5. The CURRENT graph has m=5 REAL edges, with incoming degrees b=1,c=2,z=1,a=1,u=0. The kernel proves actual seed-degree work 1+2+1+2+1+0=7>m=5. Both first exact numerical bounds of red:cor:worst and the same inline obligation are refuted under the original SEQUENCE definition. No candidate list, affected set, degree total, successful output or reducibility certificate is a correctness premise. coarseCostCounterexample bundles validity, exact deletion report, accepted runs and both failed inequalities.

The preserved finite source replay at evidence/seed_scan_cost_replay.py extracts and runs only the UNCHANGED DFS interval/back-edge functions and original _make_overlay/_rehang_repair/_commit_overlay functions, with original source coordinates and hashes. It records genuine _rehang_repair predecessor reads separately from closure reads. It independently obtains the EXACT same K and degrees, accepts, commits, and retains the correct header/type/count state. evidence/seed_scan_cost_replay.json pins the precise inputs, read trace, source hashes and Lean source hashes. This corroborates ONE finite original-source execution; it does not replace the kernel counterexample or establish whole Python/backend refinement.

These counterexamples do NOT refute the final headline asymptotic bound by themselves: constant-factor corrected counts may preserve it, but that corrected full proof is still required. Reconcile sequence multiplicity and prove corrected constants; complete per-body multiplicity, weighted degree totals, pair-test bounds, arithmetic, adjacency/query/dictionary/set/snapshot/cache costs and the backend Delta scope. Do not silently deduplicate K while treating seed scans as once per header, or promote the original coarse corollary using a different statement. Both manuscripts, all original program/checker sources, all 17 immutable inputs and all 124 prior proof/correction/dependency artifacts remain unchanged. Both complete ledgers are rendered and reducible remains first.

Corrected GENERAL cost multiplicities now have 51 further audited declarations (45 theorems, 6 definitions) in CostSums, SeedWorkBounds, BodyIncidence and RepairBodyWork. All existing statuses are preserved. The original false |K|<=n and sum_K indegree<=m clauses remain REVIEW/PENDING in red:cor:worst and red:inline:cost_multiplicity; the complete operation/time account remains PARTIAL in red:inline:cost_model and red:prop:work. No original full statement is promoted to VERIFIED.

CostSums proves finite natural-weight permutation invariance, Nodup-subset monotonicity, multiplicity-preserving Sublist monotonicity, additive/multiplicative sum laws, filtered registry masks and finite double counting. SeedWorkBounds applies these to the ACTUAL recomputeCandidates and reattachmentCandidates, deriving each phase's weighted indegree sum<=m from its already proved true phase-local Nodup property and the current complete real-vertex registry. Their actual repairCandidates concatenation therefore has degreeWork<=2m. The full maintained rehang candidate producer instantiates that theorem using old R1 to derive old strict headers; graph weights are CURRENT. Any chronological subsequence inherits the bound with repetitions retained. No accepted output, current HU premise, wished cost certificate or deduplicated replacement K is supplied.

The preserved five-vertex counterexample is strengthened: the kernel now explicitly proves OLD edgeCount=6 and seed-degree total7>6, closing the old/current m interpretation boundary. Earlier CURRENT m=5 and 7>5 remain intact. Its actual K length6>n5 remains intact. Both original exact coarse numerical clauses remain false; all original source hashes and both preserved finite replay artifacts remain unchanged.

BodyIncidence retains every real-headed record occurrence and ignores pointer-only NONE clearing records for closure costs. At a particular vertex, the list of headings of records containing it is a chronological sublist of all record headings. Every such heading is an actual tree ancestor when body validation establishes subtree containment. In EACH genuine Nodup phase, a filtered ancestral-heading list fits inside the already verified actual parentChain, giving at most parentDepth entries. For a two-phase schedule the incidence is therefore at most2*parentDepth, with inter-phase repeats counted. Finite registry-mask double counting bounds the weighted sum of body lists by sum_v weight(v)*incidence(v), and hence by2*sum_v weight(v)*jungleDepth. No global candidate uniqueness is inferred from phase-local uniqueness.

RepairBodyWork ties EVERY structural premise to the ACTUAL successful program. repairStages_real_heads_sublist is proved directly through literal rejected, seeded/collected and seedless branches, so every completed real-headed write sits at its precise candidate position. Starting with actual lift-only clearing, existing repairStages_provenance supplies completed validations in actual earlier proper overlays. The ACTUAL collectValidate single-pop and allowed-key theorems derive body.Nodup and subtree containment internally. Thus both the chronological schedule and all body properties are conclusions of the actual run. The actual full rehangStages/rehangRepair caller derives phase uniqueness, old strict headers, computed A/K, clearing properness, and lift-only records from primitive old R1/registry/D2 inputs; no correct current family/body table, HU verdict or bound is assumed.

For EVERY actual successful rehangStages and rehangRepair execution, the total REAL predecessor-degree work of all captured body records is kernel-proved <=2*m*d, where m is the current real-edge count and d is the CURRENT registered structural parent depth. A graph-valid proper descendant has a real current tree predecessor and hence indegree>=1. Actual repair seeds exclude the queried header, so the validator's completed body keys are proper descendants; the kernel derives body.length<=degreeWork(body). Consequently all recorded body-key pops and writes are also covered by the SAME2*m*d real-adjacency budget, without inventing a separate body-size cost bound.

Scope remains precise. These are GENERAL structural seed-scan bounds and successful captured-record body/pop bounds. Full rejected-collector partial-prefix work, actual physical/Python operation charging, pair-test B, all old/current depth/LCA/clearing/sort/snapshot/cache/container terms, backend Delta and the final asymptotic arithmetic remain unfinished. The original stronger global d body-incidence clause is not discharged by this conservative two-phase2d proof: investigate actual own-back saturation and preservation to derive global capture uniqueness, or reconcile that clause explicitly. The original numerical counterexamples do not alone disprove the final headline Big-O, and corrected constants are not silently substituted for the original false source statement.

Both manuscripts and all original program/ledger/checker inputs remain unchanged. All17 immutable inputs and130 prior proof/correction/dependency/replay artifacts are preserved. Both complete job ledgers are rendered; neither paper is fully verified and reducible remains first.

Rejected collector partial work now has an ACTUAL operational accounting trace and GENERAL accepted-or-rejected bounds. WorklistTrace, CollectAttemptTrace, RepairAttemptTrace and RepairAttemptWork add 31 audited declarations (27 theorems, 4 definitions). The same four original cost rows keep their existing statuses and statement review. No complete original mathematical claim is promoted to VERIFIED.

checkedWorklistTrace follows the existing literal finite checkedWorklist branches. Its first projection retains EVERY popped key, including the first key whose predecessor check fails; its second projection is proved equal to the existing checkedWorklist result. Its popped list is a chronological Sublist of the corresponding unchecked worklist, and the existing worklist specification derives Nodup and original-registry inclusion. On success the traced pops equal the returned body. A general property invariant uses only successful earlier checks to justify expansions, so the failing pop's own membership was valid before it was enqueued; invalid lifted predecessors of that pop are NOT asserted allowed.

collectAttemptTrace checks the existing initial seed validation before any pop, so a failed initial validation has an empty popped trace. Its result projection equals the unchanged actual collectValidate. All attempt pops, including the last failing pop, are derived allowed; if the actual seed predicate excludes the queried head, all attempt pops also exclude it. This closes the abstract collector partial-prefix safety gap without assuming a successful body, a desired cost bound or a complete output certificate.

repairAttemptTrace follows the literal seeded/rejected, seeded/collected and seedless repairStages branches and updates the same proper overlay only after completed collection. Its result projection equals ACTUAL repairStages. Its queried list stops on rejection and is a multiplicity-preserving chronological Sublist of the candidate sequence, including seedless visits. Real headings of all accounting attempts are a Sublist of that actual queried list. Each actual accounting body, including the last rejected prefix, is internally derived Nodup and lies in the queried header's PROPER tree subtree. On success the initial overlay records followed by these accounting bodies are proved exactly equal to the committed result records. On failure the last accounting body is only a partial attempt, not a committed overlay write.

For ANY actual repairAttemptTrace over two genuinely Nodup candidate phases, accepted or rejected, traced seed degree work is <=2m; every vertex's attempt-body incidence is <=2*parentDepth; and all attempt-body degree work is <=2md. No successful-run or current HU premise is used. Current graph validity gives a real tree predecessor for every proper descendant, deriving indegree>=1 and total attempted body-key pops<=the same2md. rehangAttemptTrace instantiates the actual old maintained R1, registry, D2 region/outside-parent, affected-set, clearing and two-phase candidate caller; its result is proved equal to ACTUAL rehangStages. True phase-local Nodup is derived from the actual candidate producers. Its seed-degree, body-degree and pop bounds therefore include ANY final failed collector prefix. Total traced seed plus body predecessor-degree charge is <=2m(d+1), with CURRENT real m and CURRENT structural depth d. Initial clearing has separate cost and is not hidden in these attempted-body records.

These bounds concern the existing literal abstract finite execution and structural real-adjacency/pop charges. Whole physical/Python refinement, arbitrary physical set-pop/order trace binding, partial adjacency scan charging, pair-test B, clearing/root-path/LCA/sort/snapshot/cache/container/transaction costs, old/current depth interpretation, backend Delta, and complete corrected asymptotic arithmetic remain unfinished. The original stronger GLOBAL d body-incidence/capture uniqueness claim remains unresolved; the conservative2d bound is not a proof of that clause. The preserved original K length and seed-degree numerical counterexamples remain refutations, and no source corrections are applied.

Both complete job ledgers are rendered. All17 immutable manuscript/program/checker inputs and134 prior proof/correction/dependency/replay artifacts remain unchanged. Neither whole paper is verified; reducible remains first.

The deletion shortcut pair-test term now has EXACT short-circuit operational traces and structural depth bounds. AllAnyTrace, DeletionPairTrace, DeletionPairWork and SourceDeletionPairWork add29 audited declarations (24 theorems,4 definitions and1 inductive operational relation). The four original cost rows keep their statuses and statement review. The numerical B_tests<=n^2*d subclause is proved for the literal abstract source ascent and actual initialized continuation callers; neither the whole original coarse corollary nor the complete physical runtime is promoted.

Source inspection resolves the next proof target: the paper's B_tests<=sum over deletion levels of |worklist_l|*|wl_l| concerns the outward deletion dispatch, independently of repeated rehang capture bodies. It is not a sum of pairs in the rehang bodies. The original Python while loop uses all(any(dfs.do_isAncestor(...))) over a pending singleton that only shrinks during inner sweeps; every later seed queue is generated from current real back predecessors. Actual do_isAncestor uses stored intervals. Physical Python/container/order/cost refinement is still required; no source correction is applied.

AllAnyTrace follows the literal nested all/any short-circuit branches. Each retained pair is one reached predicate call, preserving list ordering and multiplicity; successful any rows stop at the first true predicate, and the first unsuccessful row stops all. The returned Bool is proved equal to the existing nested List.all/List.any expression. The exact pair list is a chronological Sublist of the full rectangular list grid, whose length is |pending|*|seeds|. Thus reached calls, including failed short-circuit prefixes, are bounded by the product without counting unexecuted comparisons as actual work.

DeletionPairTrace instantiates the EXACT interval predicate of existing deletionAscentShortcut and proves identical Bool output. DeletionAscentPairRun has the SAME shortcut, finish-none, finish-pending-empty and ascend branches as the already verified literal source relation, retaining the actual state at every tested level and the exact predicate-call pairs. Every traced run forgets to the existing source relation; conversely EVERY existing actual ascent run and legal inner pop order produces such a trace as an OUTPUT conclusion. Its state-visit count equals the actual iteration count. Its actual test count is bounded by the EXACT itemized sum of remaining.length*queue.length across those visits.

DeletionPairWork proves actual deletionSweepSeeds length<=n from the source's filtered/mapped/filtered registry, including any representative repetitions before physical set coalescing. Actual initialization and EVERY later reseed inherit that bound. Actual sweeps only filter pending entries, so their initial multiplicity-preserving pending bound cannot grow. Header properness and actual enclosing ancestry alone prove EVERY source ascent run uses at most STRUCTURAL parentDepth(initial level) tested levels; timestamps are not cost parameters. This weaker shape does not assume correct surviving families, current HU, pending desired output or a wished iteration bound. The current complete registry supplies parentDepth<=d. Hence actual tested pairs<=initial pending length*n*d, and genuine pending-set Nodup derives the EXACT manuscript n^2*d bound. The actual singleton initializer derives the stronger n*d count without any size premise.

SourceDeletionPairWork attaches these proofs to the COMPLETE existing direct-headed executeSourceDeletionNormal and actual firstAncestorHeader-selected executeSourceDeletionBackCrossNormal callers, retaining their computed frozen queries, real surviving-back seed producers, actual ascent results and the actual FINAL release returned by each call. Their exact pair traces and release runs are conclusions, not supplied cost/output certificates. The direct-headed pending set gets n^2*d; the actual back-cross singleton gets n*d and therefore n^2*d. Both have at most current structural d tested levels. Algebraic multiplication by d establishes the corresponding n^2*d^2 linear-depth charge used by the paper's O(d)-per-test account; it is not asserted to be an independently verified whole Python runtime.

The mathematical pair-count gap is closed for these literal abstract executions and source continuation interfaces. Full physical Python/DFS/cache/container/set ordering and call-trace binding, all other operation costs, clearing/root-path/LCA/sort/snapshot/transaction terms, old/current depth interpretation, backend Delta and the complete corrected asymptotic remain unfinished. The original stronger GLOBAL d rehang-body incidence/capture uniqueness still needs proof or explicit source reconciliation; this deletion pair term does not depend on it. The preserved original coarse |K|<=n and seed-degree<=m counterexamples remain refutations, and all prior accepted/rejected seed/body/pop traces and bounds remain intact.

Both complete job ledgers are rendered. All17 immutable manuscript/program/checker inputs and138 prior proof/correction/dependency/replay artifacts remain unchanged. Neither whole paper is verified; reducible remains first.

Actual affected/clearing header-walk costs now have OLD structural-depth proofs and an actual complete clearing-pass trace. HeaderWalkCosts, ClearPassWork and RehangPreparationWork add29 audited declarations (25 theorems,3 definitions and1 inductive operational relation) in3 modules. The same four original cost rows retain their existing statuses and statement review. No complete original claim is promoted to VERIFIED.

HeaderWalkCosts reuses the EXISTING literal ClearRun and AffectedRun source relations. Old committed header nesting gives strict OLD parentDepth decrease at every followed pointer, including the final NONE link. An actual ClearRun's skipped.length plus the OLD depth of its result is bounded by the OLD depth of its starting header. The final while-guard inspection is retained as skipped.length+1, and beginning at the source's old committed header pays that final stop from the source's extra real parent-depth unit. Unheaded sources are covered too. Actual clearLift internally generates such a bounded run; an accepted result, desired bound or new HU certificate is not an input.

An inclusive AffectedRun has at most the OLD depth of its starting header many real visited entries, including the first valid NEW ancestor; NONE is not an affected vertex. The actual affectedChain generates that run. Its visited.length+1 origin/terminal overhead budget is bounded by the OLD source depth. The source's optional own-header addition plus every inclusive old-header addition is also bounded by OLD source depth before affected-set coalescing. All stopping tests are CURRENT interval tests, while followed pointers and the cost measure are OLD. Timestamp distances are not cost parameters.

ClearPassWork retains each literal clearPass source position, its actual frozen old clearLift run and its actual writeLift continuation. EVERY actual clearPass execution produces its own ClearPassWorkRun as an OUTPUT conclusion; every such trace returns exactly the existing clearPass result. Trace keys equal the supplied selected sequence, with order and repetitions preserved. Each visit contributes at least one inspection, and actual total skipped-header-plus-final-stop inspections are bounded by the sum of OLD parent depths of selected sources and then selected.length*d_old. No desired family, bound or whole-run output certificate is supplied.

Source clearingVertices visits moved first, then performs the actual non-moved registry scan only when computed A is nonempty. A genuine moved-set enumeration and genuine registry Nodup derive full selected Nodup; complete registration derives selected.length<=n_A, where n_A=|M| for A empty and n_A=n_old otherwise. No cardinality bound is assumed. The ACTUAL clearingOverlay changed NONE lift-record count is bounded by selected.length and hence n_A. Its complete actual walk trace has inspection work<=n_A*d_old. Source inspection also confirms original graph.Tree.subTree returns a SET; physical enumeration/prototype binding remains separately required.

RehangPreparationWork retains the actual moved-origin affectedChain traces with all repeated visits. Each trace entry satisfies the existing AffectedRun, and trace keys equal moved. Their OLD-depth inspection budget is <=|M|*d_old. The actual maintained rehang caller derives old nesting and strict headers from primitive old R1 and registry facts, computes the literal affectedSet and clearingOverlay, and produces the complete clearing trace with no current HU or repair-success assumption. Combined affected-plus-clearing header walk budget is <=(|M|+n_A)*d_old, with changed lift records<=n_A. Current complete registration, moved-set/old-registry Nodup and old jungleDepth<=n_old derive the stronger coarse preparation budget<=2*n_current^2, independently of any old/current depth ratio; old depth is not silently assumed <=current depth.

For the SAME actual prepared overlay, old R1 and primitive D2 region/outside-parent facts derive ProperEffective in the CURRENT jungle. Its actual subsequent frozen findLoopHeadOverlay query produces an existing ClimbRun whose traversals plus final stop inspection are <=d_current. Thus OLD preparation and CURRENT overlay-query depth are explicitly separated. Original interpretation/reconciliation of the manuscript's single d remains unfinished; these proofs do not silently substitute a different parameter into the original statement.

These are general structural primitive walk/visit/write budgets for the literal abstract source preparation, including stops and real source branch selection. Full Python/DFS/cache/dictionary/set/container/ordering/hash/union/filter and per-operation charging remains unfinished; the functional registry filter presenting affected-set union is not silently claimed to have the physical prototype hash-set cost. Actual root paths, LCA, sorting, snapshots, transaction costs, backend Delta and complete corrected asymptotic arithmetic remain unfinished. The sharper original GLOBAL d rehang-body incidence/capture uniqueness still needs proof or explicit correction. All prior accepted/rejected seed/body/pop bounds and exact deletion n^2*d pair-count traces are retained. Original K length/seed-degree and TREE-deletion-selector counterexamples/correction artifacts remain unchanged; no original source correction is applied.

Both complete job ledgers are rendered. All17 immutable manuscript/program/checker inputs and142 prior proof/correction/dependency/replay artifacts remain unchanged. Neither whole paper is verified; reducible remains first.

Actual global capture uniqueness and d/md body-work progress: CaptureOnce, UniqueBodyWork, DeletionCaptureWork and InsertionCompatibleCaptureWork add23 audited declarations (22 theorems,1 definition) in4 modules. All four original cost rows retain their statuses; no whole original claim is promoted to VERIFIED.

The existing real NonbackEntries invariant is stronger than the proposed tree-convexity route. Existing RepairEntries already derives it for deletion clearing and preserves EVERY existing family across EVERY actual successful capture, with no current HU, current oracle or globally distinct candidate order. CaptureOnce reuses those exact source branches. RecordedBackMembers expresses own-current-back coverage at committed real record headings. Initial clearing's NONE-only records derive this vacuously. A completed actual collector preserves previous recorded headings' back coverage and derives its own coverage. Literal nonempty repair seeds therefore force a fresh heading. Structural induction on repairAttemptTrace proves that prior committed headings plus ALL actual attempt headings are jointly Nodup, including the final rejected partial collector. Arbitrary candidate order and repetitions remain allowed. This is a derived execution fact; a desired whole-run family, output, saturation or cost certificate is not a caller premise.

UniqueBodyWork double-counts chronological record OCCURRENCES, without replacing the candidate sequence by a set. Distinct actual headings containing a node lie on its actual parent chain, so their incidence is <=current structural depth, globally d rather than2d. Actual popped bodies are Nodup proper subtrees even on failure. Attempt-body predecessor degree and pop charges are <=m_current*d_current. The successful literal repairStages result is bound to the SAME attempt records; initial NONE clearing records contribute zero. No previously captured body is silently charged again from a per-header map at a later query occurrence.

DeletionCaptureWork internally derives full initial NonbackEntries from primitive old maintained R1, valid old/current inputs, complete registration, old registry Nodup, D2 region/outside-parent facts and edge inclusion. The literal clearing and literal combined candidate sequence yield distinct actual attempt headings, global d incidence and md body/pop budgets, with no acceptance or current HU premise. Seedless candidate queries still scan seeds: their earlier two-phase2m bound is retained, giving traced seed+body predecessor work <=m_current*(d_current+2). The SAME successful actual rehangStages output has md real-record charge.

InsertionCompatibleCaptureWork derives the needed full initial boundary in BOTH adopting TREE-insertion cases: primitive OLD source-to-target ancestry, or the ACTUAL computed target being unheaded after clearing. Primitive adopted tree edge, subtree, outside-parent and single-inserted-edge facts are supplied; no full current family is assumed. Both branches yield the same actual rejected-or-accepted uniqueness/d/md bounds and combined m_current*(d_current+2). A primitive old real-root target already derives the computed-unheaded branch via existing proofs. The complementary computed-HEADED target with OLD source NONancestor still has only NonbackEntriesExcept for the inserted pair. Its actual prefix capture retention/uniqueness remains unfinished; these new results do not silently generalize to it or verify the whole original global d claim.

Original K<=n and seedDegree<=m remain kernel-refuted and their numerical witnesses/source replays remain unchanged. The original sum-over-body(h) notation must be reconciled with actual attempt OCCURRENCES rather than blindly reusing a body at repeated raw K positions. The prior general two-phase2d/2md budgets remain available for the uncovered insertion case. Original single d interpretation, physical Python/DFS/cache/hash/set/container/order/union/filter/partial-adjacency/operation refinement, actual root paths/LCA/sorting/snapshots/transactions, backend Delta and full corrected asymptotic remain unfinished. All17 immutable manuscript/program/checker inputs and145 prior proof/correction/dependency/replay artifacts are preserved; no source correction or checker weakening is applied. Both complete ledgers are rendered and neither whole paper is verified; reducible remains first.

Actual accepting TREE insertion now has global capture uniqueness and d/md bounds in ALL computed-target-header and OLD-source-ancestry cases. AttemptComposition, ClassifiedCaptureOnce, InsertionCaptureOnce and InsertionCaptureWork add20 audited theorems in4 modules. All four original cost rows retain their statuses; no whole original claim is promoted to VERIFIED.

AttemptComposition binds instrumentation to the literal repairStages phase boundary. If the first phase actually returns SOME middle, the combined chronological attempt records are EXACTLY its records followed by the second phase trace at that SAME middle, even if that suffix fails. If the first phase actually returns NONE, no second-phase queries occur and its failed-prefix accounting records are retained EXACTLY. Genuine phase-candidate Nodup derives attempted-heading Nodup, and actual successful NONE-only initial clearing binds output real headings to EXACTLY its attempt headings and a Sublist of its actual supplied candidates. No candidate sequence is replaced by a set.

ClassifiedCaptureOnce reuses the existing classified source-ancestor SINGLETON proof at EVERY completed literal collector. Its real BEFORE return links, unchanged-edge entries, moved lower families, baseline recomputation backs and baseline/initial retention remain explicit in the compositional theorem. Actual successful singleton membership retention preserves all previous recorded-heading own-back coverage; its own coverage is derived from its literal validated collector. Literal seeded queries are therefore fresh, and induction on repairAttemptTrace derives jointly Nodup before-record plus attempted headings, for ANY source-ancestor query order/repetitions and with a last FAILED prefix included. No successful whole-walk premise is needed in this generic trace theorem. These BEFORE facts must be DERIVED by a full caller; they are not silently assumed to hold for every rejected whole insertion.

InsertionCaptureOnce DERIVES all those BEFORE facts at the SAME actual recomputation output from primitive old maintained R1, old/current validity, registries, adopted ordinary tree edge, moved subtree, outside-parent agreement, single inserted edge and actual accepting first repair. Existing insertion_rehangRepair_recompute_entries_origins_without_hu supplies the actual recomputation run, NonbackEntriesExcept, ALL computed-clearing retention, every recomputation current back source, actual current return links and exact moved families. Phase Nodup and NONE-only initial records derive distinct prepared record headings and their actual recomputation provenance. The full classified walk, INCLUDING the source restart itself, then retains recorded own-back coverage through every capture. Exact trace composition derives global uniqueness across BOTH literal phases, without a full initial NonbackEntries premise. Current HU, wanted current forest/family, selected output map, whole-walk saturation or desired cost certificate is not supplied.

The accepting full caller decides the actual computed target header internally. The computed-NONE arm reuses the prior full-entry compatible proof; the computed-SOME arm uses the newly derived classified walk invariants, including OLD-source-NONancestor targets. Thus ALL accepting adopting TREE rehangs now have distinct actual attempt headings and distinct actual successful output record headings, with no target-root/header or OLD-ancestry restriction. The independent early-recompute rejection branch needs no old/current insertion-specific edge/ancestry facts or accepting whole repair: genuine recomputation candidate Nodup and actual NONE imply full combined trace uniqueness because the source walk is never entered. Unnecessary insertion hypotheses were removed from this stronger source-phase lemma.

InsertionCaptureWork double-counts the actual chronological attempted bodies at those derived distinct headings. ALL accepting adopting TREE rehangs now have global node incidence<=d_current, body predecessor degree and pop charges<=m_current*d_current, traced seed+body predecessor work<=m_current*(d_current+2), and SAME actual successful overlay real-record degree<=m_current*d_current. Initial NONE lift records contribute zero. Actual early recomputation rejection derives the same failed-prefix d/md/pop/combined bounds with no accepting-run premise. Genuine failed partial collector work is counted; previously captured bodies are not silently reused at repeated raw candidate positions.

Remaining: when computed target stays HEADED and the full repair REJECTS AFTER a successful recomputation, the generic classified uniqueness theorem still needs its real starting return/entry/moved-lower/baseline/initial facts derived from that accepted PREFIX alone. Existing accepted whole-repair recomputation proof rewinds protected final natural families and therefore cannot simply be instantiated for this rejected whole execution. Prove the actual prefix invariants (especially moved lower coverage) or an equally faithful direct accounting argument; do not add current HU, desired final/whole-walk saturation or correct output certificates as premises. Prior general two-phase2d/2md bounds and prior unconditional deletion/two-compatible-insertion-case d/md results remain intact.

Original raw K<=n and seedDegree<=m remain kernel-refuted and their witnesses/source replays/correction artifacts are unchanged. Original body(h) notation still needs reconciliation with ACTUAL attempt occurrences, including repeated seedless raw K positions and final failed partial bodies. Original single d meaning and full physical Python/DFS/cache/hash/set/container/order/union/filter/partial-adjacency/operation/call charges, actual root paths/LCA/sorting/snapshots/transactions, backend Delta and full corrected asymptotic remain unfinished. All17 immutable manuscript/program/checker inputs and149 prior proof/correction/dependency/replay artifacts are preserved; no source correction or checker weakening is applied. Both complete job ledgers are rendered; neither whole paper is verified and reducible remains first.

ALL actual adopting TREE insertion rehangs now derive global capture uniqueness and d/md body bounds, INCLUDING a rejected source walk after successful recomputation. InsertionRecomputeRun, InsertionCaptureAll and InsertionCaptureAllWork add10 audited theorems in3 modules. The four original cost rows retain their statuses; no whole original claim is promoted to VERIFIED.

The missing prefix invariant is now proved from actual successful recomputation ALONE. InsertionRecomputeRun first binds the EXISTING insertion_prefix_back_members_after_source and repairStages_entry_members_except to the SAME actual early source-rank prefix. The real omitted inserted TREE pair cannot occur on a later-ranked subtree path. The EXISTING ranked_entries_except_natural_lower then derives complete CURRENT moved natural lower families directly from this real prefix entry boundary and later back coverage. Primitive old R1/current validity/D2/TREE/single insertion and ACTUAL early prefix execution suffice. The proof does not use accepted whole repair, current HU, a desired final family, a whole-walk saturation/cost certificate, or protected final-family rewind.

Actual early-prefix return links and earlier OLD origins are derived by the existing literal stage proofs. Exact clearing equivalence converts those real origins into initial-family provenance. The ACTUAL successful recomputation run is split at its computed takeWhile/dropWhile boundary; genuine candidate order supplies the bounded decreasing suffix. Existing repairStages_descending_origins_without_hu now receives the internally DERIVED moved lower and entry/return/retention/origin invariants, and proves their preservation through that real suffix. The SAME actual recomputation output derives ProperEffective, GLOBAL NonbackEntriesExcept, ALL computed-clearing retention, every recomputation back source, CURRENT return links, actual processed-query provenance and EXACT moved natural families. The future source walk may reject; no whole first-repair acceptance is a premise.

InsertionCaptureAll decides the actual computed target header and actual recomputation result internally. Computed NONE reuses the prior unconditional full-entry case. Computed SOME plus recomputation NONE uses the exact failed-phase trace and genuine phase Nodup; no source walk is entered. Computed SOME plus recomputation SOME uses the newly derived prefix-only invariants, NONE-only clearing and actual recomputation provenance to supply the classified walk's real BEFORE facts and RecordedBackMembers. The existing generic classified trace induction then proves joint prior-record/actual-attempt heading Nodup for the ENTIRE literal source walk, INCLUDING the source restart and a final FAILED collector prefix. Exact trace composition binds both literal phases. Thus ALL adopting TREE insertion traces have globally distinct ACTUAL attempt headings, for both OLD source ancestry possibilities and every accepted/rejected execution outcome. Arbitrary raw candidate repetitions are retained; no alternative repair program or desired output map is supplied.

InsertionCaptureAllWork double-counts those chronological attempt body OCCURRENCES, including failed partial collectors. ALL adopting TREE insertion traces now have incidence<=d_current, predecessor-degree and pop charges<=m_current*d_current, actual seed+body predecessor work<=m_current*(d_current+2), and ACTUAL attempt count<=n_current. The attempt-count statement does NOT claim raw K<=n: repeated seedless queries still occur and retain their2m seed scan budget. The SAME successful literal rehangStages output has real-record degree<=m_current*d_current, because source NONE-only clearing contributes zero and completed attempt bodies equal actual committed body records. No rehangRepair payload acceptance premise is needed for this successful-STAGE record bridge.

The previous computed-HEADED-target/OLD-source-NONancestor rejected-AFTER-recomputation gap is CLOSED for actual capture uniqueness and d/md incidence/body/pop accounting. Prior unconditional edge-loss/deletion d/md proofs and all accepted/rejected generic2d/2md proofs are preserved. This completes the source-case split for TREE insertion first-rehang body multiplicities without current HU or output-family/cost certificates. The original mathematical body(h) summation still needs explicit occurrence/index reconciliation with the raw candidate sequence, seedless visits and a final failed partial collector; this progress does not silently interpret a static per-header reused body map as the executed sum.

Original raw K<=n and seedDegree<=m remain kernel-refuted (Klength6>n5, CURRENT seed7>5, OLD seed7>6), and their original source witnesses/replays/correction artifacts are unchanged. Original single d interpretation, all physical Python/DFS/cache/hash/set/container/order/union/filter/partial-adjacency/operation/call charges, actual root paths/LCA/sorting/snapshots/transactions, source probe/enclosing-stage charge binding, backend Delta and full corrected asymptotic remain unfinished. The structural source-degree/pop budgets are not complete physical Python runtime or registry-filter implementation costs. Both complete job ledgers are rendered. All17 immutable manuscript/program/checker inputs and153 prior proof/correction/dependency/replay artifacts remain unchanged; no original source correction or checker weakening is applied. Neither whole paper is verified; reducible remains first.

The original raw query/body summation now has an exact chronological Lean bridge. RepairQueryTrace, QueryBodyWork, QueryTraceEvaluation and QueryBodyWitness add32 audited declarations (26 theorems,6 definitions) in4 modules. The four original cost rows retain their partial/review statuses; neither whole paper is verified.

RepairQueryTrace emits ONE accounting body row per actual queried candidate. It preserves repeated seedless visits as empty rows and retains the final failed collector pop prefix before stopping. Successful rows are the SAME validated collector bodies, identified by the existing collected_body_exact theorem with canonicalPredClosure. Exact source branch equations prove that the resulting overlay is repairStages, realRecordHeads equals the chronological repairAttemptTrace queries, memberRecordHeads and arbitrary weighted body work equal the actual attempt records, row count equals query count, and queried heads form an EXACT prefix of the literal candidate sequence. These accounting rows are not overlay writes or a new repair program.

QueryBodyWork constructs the SAME strict OLD closure, actual affected set, repair candidates, clearing overlay and properness as rehangAttemptTrace. It transfers result, query headings, per-node occurrences, weighted work, row count and exact candidate-prefix identities. Every repeated seedless query retains its seed scan: actual query degree is at most2m_current. Existing fully derived ALL-outcome TREE insertion and deletion capture proofs transfer to query-row incidence<=d_current and predecessor-degree work<=m_current*d_current. No current HU, accepted whole repair, desired output family, wanted cost, or supplied whole-walk certificate is required.

QueryTraceEvaluation derives executable fuel equality for the SAME well-founded worklist pop trace, collector attempt trace and chronological repair query trace. Remaining registry size and actual rank bounds justify evaluation; this fuel is not a runtime/depth claim. No native_decide, source change or new axiom is used.

QueryBodyWitness checks the SAME five-vertex source fixture. The exact query rows are [(b,[]),(c,[b,z]),(z,[]),(c,[]),(a,[]),(u,[])]. Seed-degree work is7 and body-degree work is2. Header c occurs twice with DIFFERENT body rows, so no single per-header function can represent all these executed body rows exactly. This does not rule out a graph-defined structural upper envelope. A fresh finite AST replay of the unchanged Python _make_overlay/_rehang_repair and ORIGINAL DFS helpers observes the exact same rows, query order, charges and unchanged committed arrays before commit. This replay is single-fixture evidence, not universal physical-source refinement; its script and JSON are preserved separately.

The raw query/attempt occurrence reconciliation is now CLOSED at the formal accounting level, including seedless visits and last failed prefixes. The manuscript explicitly calls its parameters STRUCTURAL. Successful bodies have canonical closure equality; failed rows are partial observed accounting and DO NOT silently redefine the original structural body(h). An admissible graph-defined closure envelope or an explicit exact statement correction is still required to justify that parameter for rejection. Physical Python set-pop/pred order, partial adjacency scans and all operation costs still need universal refinement. Source probe/enclosing-stage and optional second-stage charge binding, actual root paths/LCA/sort/snapshots/cache/hash/container/transactions, backend Delta, original single d meaning and full corrected asymptotic remain open. Original K<=n and seedDegree<=m counterexamples remain preserved; actual ATTEMPT count<=n does not imply raw K<=n.

All17 immutable manuscript/program/checker inputs and156 prior proof/correction/dependency/replay artifacts remain unchanged. Four new proof files and the replay script/JSON bring preserved artifacts to162. Both complete ledgers are rendered. No original source correction or checker weakening is applied. Reducible remains first.

A graph-defined admissible body envelope now bounds each frozen collector query, INCLUDING rejection. CheckedStepTrace, StructuralCollection and StructuralRepairBody add30 audited declarations (25 theorems,5 definitions) in3 modules. All four original cost rows retain their partial/review statuses.

CheckedStepTrace proves that replacing expansion edges only after passed checks preserves the ENTIRE actual checked trace/result. It also strengthens the prior sublist result to an EXACT prefix of the unchecked closure enumeration. StructuralCollection defines admissible incoming expansion edges and allowed seeds from the FROZEN CollectInputs, and their least PredClosure BEFORE execution. structuralCollectBody is a finite enumeration of that graph closure; exact graph membership and legal unchecked pop-order independence are proved. This envelope is not defined as the observed pop trace or desired cost.

An actual passed check implies that every lifted expansion key is allowed, so filtering inadmissible expansion edges preserves the SAME checked execution. Initial seed validation makes filtered seeds equal the original seeds; initial seed failure performs zero pops. Consequently every accepted/rejected collectAttemptTrace pop sequence, including the FIRST failing pop, is an EXACT prefix of the admissible structural body enumeration. Actual pops and arbitrary nonnegative weighted work are bounded by the structural body. Every successful collectValidate body equals the ENTIRE structural body LIST. The structural closure is allowed, excludes the query header when seeds do, and is empty when seeds are empty. No accepted outcome, current HU, desired family/cost, whole-walk certificate or new axiom is supplied.

StructuralRepairBody binds that SAME construction to dynamicCollection with literal repairSeeds, effective header lifts and the frozen overlay. Every envelope member is a proper CURRENT jungle descendant of the query header. Both accepted/rejected attempt weighted work is bounded by this structural body. Under CURRENT ValidInput, a real tree incoming edge at every proper descendant also pays for pop operations by E(structuralBody), not only adjacency scans. Successful bodies agree exactly and every literal seedless query has an empty envelope, preserving the earlier repeated-query fixture.

The per-FROZEN-query admissible structural rejection envelope job is CLOSED. The original manuscript body(h) notation still needs an explicit chronological structural-envelope trace across SAME actual overlay transitions, with one row per query, repeated seedless empty rows, the last rejected envelope, actual work domination, and global d/md structural incidence bounds from the internally derived actual attempt-heading uniqueness. Successful rows already agree exactly; this does not silently promote observed failed accounting rows to the original structural parameter or claim that the manuscript explicitly defines rejection envelopes. Full physical Python arbitrary-pop/predecessor order and partial adjacency refinement, source probe/enclosing-stage/optional second-stage costs, root paths/LCA/sort/snapshots/cache/hash/container/transactions, backend Delta, original single d meaning and full corrected asymptotic remain open. Original false K<=n and seedDegree<=m clauses remain refuted and unchanged.

Both complete job ledgers are rendered. All17 immutable manuscript/program/checker inputs and162 prior proof/correction/dependency/replay artifacts are unchanged;3 new proof files bring preserved artifacts to165. No original source correction, checker weakening or whole-claim status promotion is applied. Neither whole paper is verified; reducible remains first.

The chronological first-rehang STRUCTURAL-envelope d/md job is now CLOSED. RepairStructuralTrace and StructuralQueryWork add32 audited declarations (30 theorems,2 definitions) in2 modules. Four original cost rows retain their partial/review statuses; neither whole paper is verified.

repairStructuralTrace emits one graph-defined admissible closure row at the SAME actual before-overlay for each literal query. Seedless repeated visits retain empty rows; rejected queries retain the FINAL structural envelope and stop before the remaining candidates. Only a successful ORIGINAL collector writes the SAME body/next overlay. Branch equations prove successful rows equal actual bodies, seedless continuations preserve the overlay, and rejection writes no body. The trace result equals repairStages, query headings and row count equal repairAttemptTrace's literal queries, and headings form an EXACT prefix of the original candidate sequence. Raw candidate repetitions are not removed.

Every structural row has graph-closure provenance at a proper before-overlay. Each body is Nodup and all its vertices are proper CURRENT jungle descendants of its heading. Actual chronological query/attempt work for ANY nonnegative weight is bounded by the structural-envelope sum, including the last failing pop. For every vertex, its chronological envelope heading list is a Sublist of the ACTUAL collector-attempt heading list. The initial seedless repeats therefore contribute no multiplicity while retaining their seed-scan charge. Global incidence is derived from distinct actual attempts, not from a false claim that raw query headings are Nodup.

rehangStructuralTrace constructs the SAME old strict header relation, affected set, raw repairCandidates, clearing overlay and derived properness as literal rehangStages/rehangAttemptTrace. Full TREE insertion callers internally derive global actual attempt uniqueness from primitive old/current validity, OLD R1, actual adopted TREE edge, moved subtree, outside-parent agreement and single-edge insertion. Full edge-loss/deletion callers derive it from OLD R1, validity, D2 and edge inclusion. Thus for ALL accepted/rejected outcomes, chronological STRUCTURAL envelope incidence<=d_current and E(envelopes)<=m_current*d_current. Actual pops are paid by that SAME structural degree sum using real incoming tree edges at proper descendants. Repeated query seed scans remain<=2m_current. Combined seed-degree plus structural body-degree<=m_current*(d_current+2) is proved for BOTH operation families. No accepted whole repair, current HU, desired output/cost, supplied moved family or whole-walk certificate is used.

This closes the previous chronological rejection-envelope interpretation/trace/first-rehang multiplicity proof gap. Successful rows are exact bodies; failed rows are graph-defined upper envelopes, not observed partial work. The original manuscript still needs explicit occurrence indexing and the rejection-envelope interpretation for body(h), and its K<=n/seedDegree<=m clauses remain FALSE with preserved witnesses. These exact-statement corrections are not silently applied or promoted. Optional probe/enclosing/second-stage caller charges, universal physical Python arbitrary-pop/pred-order/partial-adjacency/operation/cache/hash/container refinement, actual root paths/LCA/sort/snapshots/transactions, backend Delta, original single d meaning and full corrected asymptotic remain open.

All17 immutable manuscript/program/checker inputs and165 prior proof/correction/dependency/replay artifacts remain unchanged. Two new proof files bring preserved artifacts to167. Both complete ledgers are rendered. No original source correction, checker weakening, commit or whole-claim promotion is applied. Reducible remains first.

CheckedWorklistRun and IncomingScan add26 declarations (21 theorems,4 definitions,1 inductive) for arbitrary checked worklist pops and source-shaped sequential incoming scans. Both modules compile with Lean4.35.0-rc3 under the user's mandatory RAM ceiling. Registration does not promote any whole claim; the full new-toolchain audit is performed separately.

CheckedWorklistRun is generated by literal stop, reject and successful-pop rules. It retains the final failing pop. Every legal run completes to an unchecked legal worklist run, has distinct registered pops and a finite pop bound, and is sound for the original predecessor closure. Successful bodies have exact closure membership and all their checks pass. Every rejection includes an actually failing checked node. For a full registry, acceptance agrees with the canonical checked worklist for EVERY legal pop order. Passed-check edge replacement preserves the same run/result/pops, and equality of pending bits only on unvisited keys suffices. No wanted output, desired cost or supplied closure certificate is a premise.

IncomingScan follows predecessor-list order and validates each lifted raw candidate BEFORE the enqueue guards. Its trace retains examined adjacency slots, the last invalid slot and partial enqueue attempts made before failure. Examined slots form an exact prefix; enqueue attempts are bounded by examined slots, including rejected scans. Success scans every supplied slot and has the exact filtered enqueue list. Ordinary complete incoming-edge representation gives equality with checkAt and, on unseen keys, the reference pending update. An incoming-list Nodup and sound graph representation give actual scanned-slot and enqueue-attempt bounds by incoming degree for ALL outcomes. Incoming ordering is arbitrary. These representation facts concern the graph/set model; a full universal refinement of the Python collector loop, containers and physical operation costs still remains.

The user authorized migration from4.33.1 to4.35.0-rc3 and required never exceeding2 GB RAM. The old/new pin hashes and release commit are recorded explicitly. All16 other original inputs and167 prior preserved artifacts are unchanged. The shared enum_paper/formal/Paths.lean dependency changed outside this LNF turn; its before/after hashes and current-source snapshot are recorded, and current imports require full reaudit. Two proof modules and seven resource/dependency/migration artifacts bring the preserved manifest to176 (169 proof/prior artifacts plus7 resource/dependency artifacts). The sequential verification adapter runs the original admission, axiom and ledger constraints unchanged while compiling one local module at a time, avoiding Lake's additional resident process. Hard Windows quotas still apply before every child runs. Neither paper is fully verified; reducible remains first.

SourceSeedScan, SourceCollectRun and SourceRepairRun add38 declarations (31 theorems,5 definitions,2 inductives) for the whole frozen source-shaped collector and its SAME dynamic repair query. All three modules compile on Lean4.35.0-rc3 under mandatory process-tree RAM quotas. Whole-paper statuses are unchanged.

Initial seed validation retains the examined prefix, including the first invalid seed, performs no body pops on failure, and agrees with the reference seed gate under ordinary set representation. Its examined length is at most the physical seed enumeration length. SourceCollectLoopRun follows literal stop, pop-before-scan, reject and continuation rules for arbitrary legal pending-set pops and incoming-list orders. The popped node is removed before enqueue guards are tested. The trace retains one actual partial adjacency/enqueue row per pop, including the LAST failing pop. Passed checks still precede every enqueue guard. Frozen graph, lift and effective-header reads persist throughout the query.

Enqueue guards derive confinement to unvisited keys, including partial rejected scans. This invariant and decreasing remaining-registry length construct an execution for EVERY finite input; no wanted outcome or runtime certificate supplies existence. Conversion to CheckedWorklistRun preserves the SAME result and pop trace. Initial set/adjacency representations derive acceptance equality with collectValidate for every legal pop/incoming order. Pops are distinct, registered and finitely bounded. Every accepted/rejected pop belongs to the pre-execution admissible structural closure, and successful bodies have EXACT structural membership. All nonnegative weighted pop work is bounded by that SAME graph-defined body. Successful source body ordering therefore writes the SAME header function as the structural body, without assuming its enumeration order.

Actual partial incoming slots and enqueue attempts are measured from generated execution rows. Row headings equal actual pops. For ALL outcomes, incoming slots<=degree(actual pops), enqueue attempts<=incoming slots, and both are<=degree(structural body). Their sum<=2degree(structural body). Ordinary complete adjacency representation and incoming-list Nodup are representation premises, not supplied output/cost facts.

SourceRepairRun binds these facts to repairCollection, the SAME current graph/back tests, actual repairSeeds, frozen effective lifts and proper before-overlay. Actual lifted seeds are a set image of current incoming sources, so a physical Nodup seed enumeration and its validation prefix have size<=inDegree(head). Seed validation passes from derived repair_seed_allowed, without an accepted whole repair or current HU. Actual source pops, partial scans and enqueue attempts are each paid by E(repairStructuralBody); their combined elementary count<=3E(repairStructuralBody). Real incoming tree edges at proper CURRENT descendants pay for pops under CURRENT ValidInput. Actual successful source body writes preserve proper CURRENT header links directly from derived membership. No wanted forest/family, accepted whole outcome or cost certificate is supplied.

The whole local frozen collector control/partial-adjacency query job is CLOSED at the generated operational/set model. Still lift these actual source executions through WHOLE chronological repair callers, using source/canonical header and record-membership frames across successive queries, to obtain SAME all-outcome source first-rehang d/md totals. Bind actual header-climb and remaining operation charges, physical hash/dictionary/set/cache/container representation costs, optional probe/enclosing/second-stage callers, root paths/LCA/sort/snapshots/transactions, backend Delta, original single d meaning and full corrected asymptotic. This is not a complete Python interpreter or physical runtime proof. Original false raw K<=n and seedDegree<=m clauses and all counterexamples/correction drafts are unchanged. No original manuscript/program/checker edit, correction application or whole-claim promotion occurs. All17 current original inputs and176 prior preserved artifacts are unchanged;3 proof files bring preserved artifacts to179. Both complete job ledgers are rendered. Neither paper is fully verified; reducible remains first.

## Verification and status

Run python check.py for the current development. It verifies compilation,
the logical-assumption audit and source/ledger consistency and writes
verification_report.json. Both full-paper flags are currently false.

Run python check.py --require-complete reducible for the first gate and
python check.py --require-complete all for the final gate. These commands
must fail while required rows remain open, partial or under review.

Only update the active goal to complete after the all-paper gate passes and
the final source-alignment, dependency and evidence audit has no remaining
work. The goal remains active across development turns.
