# Decremental dominators: active closure plan

Updated 2026-10-04. Goal ACTIVE. Neither general-graph headline is proved.
This is the short decision plan. Evidence lives in [the proof map](DOM_PROOF_MAP.md),
chronology in [the research log](RESEARCH_LOG_dom.md), and proofs in
[the compact core](../lnf_paper/dynamicdominators_research_core.tex).
The earlier broad plan is preserved in DOM_RESEARCH_PLAN_ARCHIVE_20261003.md.

## Target and acceptance contract

Maintain exact dominators ONLINE under arbitrary deletions, including
reachability loss, on GENERAL directed flowgraphs. Target O(mn log n)
TOTAL time and O(m+n) TOTAL space; then seek O(mn). Here m,n are initial
counts and there are at most m deletions. Maintain an explicit parent map.

Count initialization, event discovery, original-slot inspections, source
birth/reset, support replacement, compression, reclamation and scratch.
No future word, flow oracle, snapshot/diff feed or checker answer may
enter a claimed efficient producer. Reference oracles must be marked SLOW
and fully counted; passing their correctness tests is not a time theorem.

Existing fully dynamic algorithms are preserved. A per-update bound is
not a decremental total bound. OMv is a conditional barrier under its
published update/query model, not proof this target exists or that its
logarithm will be easy to remove.
[Primary source, Theorem 7.1](https://arxiv.org/pdf/1704.08235).

## Primary task: shared causal production, not more consumer layers

### Current attack: compile path offers into one ordinary graph

There is a new, structurally different fixed-tree reduction, proved in the
compact core and detailed at the end of DOM_PROOF_MAP.md. A centroid path
circuit has O(m+n log n) state and TWO links per driver, not m log n links.
For a fixed LIVE primary tree it converts the complete overlap wave into
ordinary 0/1 single-source shortest paths. One decremental zero-cost SCC
structure plus an ES tight-predecessor consumer gives the restricted
O(mn log n) time bound. Dense graphs absorb n log n state into m; sparse
graphs can use linear-time static dominator recomputation. This result
allows arbitrary directed cycles but only deletions outside the primary
tree. It is NOT either general headline.

The executable dom_path_offer_circuit.py maintains the ES consumer and
counts its deliberately SLOW SCC reference feed; it does not rename that
feed as the published decremental primitive. Both source-shadow variants
pass without expanding fan in-lists. A four-vertex all-reachable guard
shows that reusing the old circuit after a primary-tree fault is wrong.

The primary-tree fault experiment is now completed, not a new open probe.
Known proper-dominator OUT-to-OUT returns are proved policy-neutral.
With current exact parents, zero SCCs on point vertices are exactly the
dominator families. Previous parents supply a legal same-parent membership
predicate. Genuine IN-point family migrations, weighted by initial degree,
have an O(mn) semantic bound; discovery remains unpaid.

The other result is a permanent guard: dom_primary_splice.py supplies
legal deletion words with arbitrarily many INTERNAL SCC returns while ALL
dominator and overlap labels stay flat. It survives the return normalization,
even with the natural anchor-first puncture. Thus top-level split-only or
bounded semantic migration does NOT justify reusing the decremental SCC
decomposition inside mutable circuits. Do not re-test that claim under a
new name or call this an omega(mn) problem lower bound.

A further proved invariant is useful for the actual build: OLD exact
point labels remain a feasible lower-bound potential on EVERY surviving
primary tree, including legal replacements and old-dominator returns.
Assigning each gate its minimum old input preserves feasibility.
Thus numerical initialization need not restart or read a current solve;
constructing and maintaining the new support relation is still unpaid.

**Next proof gate:** a native anchored-point support maintainer, starting
with the previous exact parent map. The legal reverse return is available;
it can be stored as the tree-independent virtual link IN(v)->OUT(p(v)),
without rebinding a return driver. It is a subset of the safe augmentation.
Discover and retain the forward support from p(v)^+ to v^- through a genuine
ES tree splice. Only current graph input and previously proved parents may
enter the producer. A fresh solve for the current parents is NOT a feed.
The transition must pay flat-label joins, broken supports, gate births,
rebinding and reclamation globally in O(mn log n), in linear total space.
It must also pass the returning-splice and source-shadow guards without
enumerating dormant head stars. This is the existing shared-production
obligation with an exact membership interface, not a newly closed consumer.

If recursive punctured SCC views are used, give their actual return account;
the fixed-tree O(MN) proof cannot be restarted for free. Prefer a support
representation that does not need those views. Integer buckets wait for this
general proof. Native SCC engineering for the protected-tree backend remains
separate from this open mathematics.

This is an alternative to the shared upstream-support route below.
The target, online model, space bound, and no-reducibility requirement
are unchanged. Integer buckets and Lean remain after the GENERAL proof.

The goal is ACTIVE. Stop treating a reference producer, an event count, or
a compact state encoding as the missing algorithm. The complete native
two-wave repair now has a legal all-parameter refutation of its INPUT bill,
against its UNCHANGED first-offer policy. Its correctness and linear state
stand, but the proposed time route is RETIRED. Do not spend further rounds
trying to prove that false bill. The next gate is shared upstream-support
production without whole-head star expansion; the existing shared-oracle
and persistent-wave routes contain this same obligation, not new layers.

### Global fixed-graph overlap normalization

The minimum common nonroot-vertex count of two root-to-v paths is EXACTLY
dominator depth L(v). Paths may coincide; distinct original last arcs are
not required. This objective is represented by one fixed 0/1-cost graph
of O(m+n) size, with two copies per original token and free/paid private
vertex arcs. Original deletions remove copies only. Every finite label is
monotone and at most n-1, irrespective of dominator-family migrations.

Given exact L and any live rooted spanning tree, a rollback depth array
reconstructs ALL parents in O(n), with no ancestor data structure. Every
usable original terminal arc extends to a minimum-overlap pair; unusable
arcs never reactivate. This does NOT prove no-return of support arcs or
optimal pairs, or cheap certificate replacement.

These results are proved in the compact core and checked by
dom_overlap_potential.py. The executable is explicitly SLOW: it solves
one actual 0/1 residual instance per target and counts every inspection.
On the two-hub dense word it performs Theta(nm^2) inspections despite
flat labels. Its role is an independent production/checking boundary,
not an efficient wave or a closure announcement.

The STATIC production gate is now implemented in dom_overlap_wave.py.
One genuine all-target Suurballe--Tarjan offer queue uses splay Euler
tours, cuts settled vertices, and enumerates only smaller components.
It constructs all overlap labels, parents and an at-most-2(n_r-1)-token
certificate in O((m+n) log n), O(m+n) space, with no live flow or diff
oracle. Each driver is exposed once; each endpoint incidence is inspected
only O(log n) times in that wave. This is initialization, NOT maintenance.
Rebuilding the partition after every deletion does not inherit a lifetime
smaller-half bound.

There is also a proved numerical simplification: every original driver's
exact path-minimum key is L(head)-1 (zero for the root). These keys have
O(mn) total rise and can be stored once per head. This does not price new
strict certificates: the five-vertex head-boundary admission keeps all
labels flat while its genuine separator changes from the head to root.

The native sparse controller is diagnostic, not a new closure claim.
Intact certificates suppress solves; on a hit it compiles C-delta plus
the complete incoming head-star in O(n log n). That candidate has EXACT
current reachability, even if its dominators are too strong. Unchanged
surviving labels certify it by path inclusion. Otherwise its full original
group scan is counted explicitly as beta. A legal ten-vertex word has a
full fallback with flat true labels. Thus beta is the already-known
positive-discovery bill, not a newly discharged or renamed lemma.

### Retired time route: one-batch frontier completion

dom_frontier_wave.py is a correct native algorithm, not a reference
publisher. On a real certificate hit a->b:

1. Compile P0 = C-a->b plus the complete live incoming star of b.
2. Compare its exact candidate parent IDs with the previous TRUE tree.
3. Add the complete incoming stars of ALL changed-parent heads.
4. Compile once more, retain only the new sparse certificate, and discard
   the packet. No further round or unconditional whole-bank fallback is
   used; the selected packet can nevertheless equal the full graph.

P0 already has exact current reachability. Path inclusion keeps every
unchanged candidate parent unchanged in P1. Its old parent property
persists; completed heads automatically satisfy it. The second tree is
therefore the EXACT new global tree, even with cycles and reachability
loss. This is proved in lem:reset-frontiercompletion. Initial passing
rows cannot be omitted: another completion can destroy a tail's
candidate dominance fact.

All live discovery is now ordinary native input: sparse packets and
incoming-star group reads. The algorithm has O(m+n) TOTAL state.
Its proved total bill is O((mn+m+n+S_unrealized) log n):
seed stars and candidate comparisons cost O(mn); stars of heads whose
true final parent changes cost at most mn; every other star test belongs
to S_unrealized, now REFUTED as an O(mn) quantity. The checker classifies this bill only after
the producer fixes its own exact final tree. A zero oracle counter is
not a proof that S_unrealized is small.

The old two-tier full-H and grading whole-sibling refuters are now
disarmed ALL-PARAMETER: their nonsink core is a tree, all deletions enter
sinks, and completing the deleted head is exact in one wave.
S_unrealized=0 there; no unrelated loaded siblings are reconstructed.
The new flat cyclic-core/fan adversary produces NONZERO unrealized work
with zero true parent changes, so charging all stars to actual
dominator gains is already invalid. Its delivered positional words
are replayed online with no adversarial lookahead in the producer.

**This gate has a negative resolution.** dom_firstoffer_shadow.py constructs
a fixed graph and t^2-deletion word. Every deleted token is in the ACTUAL
current certificate. All true parents and primary-tree distances are
unchanged, yet all H fan heads load t+1 LIVE entering groups each time:

    S_unrealized = H(t+1)t^2 + (t^4-t^2)/2 + 5t^3 + 3t.

At H=t, n=5t+5 and m=2t^2+11t+6, this is Theta(mn^2). The unchanged
producer is replayed, and the complete selected certificate is checked
before and after EVERY event against the phase induction. No arbitrary
extraction prefix or oracle selects it. Removing dead-group scans cannot
help: no fan group is ever deleted.

The graded variant replaces the direct key entries by ONE shared ladder,
with keys every third vertex. It has n=6t+H+3, m=t^2+Ht+14t+H+2 and the
SAME exact mass. Moreover its current certificate preserves even the
minimum total path length among minimum-overlap pairs at EVERY state.
The fixed A/B branch geometry proves this fact; independent B-avoiding
BFS checks it. Thus pair optimality alone does not rescue the bill.

Do NOT seek a certificate-choice-uniform bound. The new legal DFS/star
counterfamily proves it false: with n=2t+3, m=2t^2+t+3 and
(t-1)(t-2)/2 genuine support losses, all true parents stay ROOT yet
S_unrealized=5t^2(t-1)(t-2)/6. The modified policy is native and fixed;
no oracle or arbitrary extraction prefix chooses its certificates.
The unchanged strict-first-offer policy has ZERO unrealized input on those
OLDER tested words (t=4,8,12,16,24), but the new source-shadow word refutes
its general bound. Immutable first-minimum selection is therefore also
insufficient for full-star completion. Both original-token families and
their exact recurrences remain locked, not rewritten into a success.

**Next acceptance gate: one shared upstream repair, before rider exposure.**
From the real deleted token and retained certificate dependency state,
produce a live replacement into a struck support component, or certify
its actual rank/label loss. Shared descendants must keep references:
repairing the source-shadow hub must NOT load each fan head's incoming
star. The implementation must accept GENERAL graphs, not identify this
family, and must pay every original-slot search, partition rejoin and
equal-value support change. Required budget: O((m+n+mn) log n) total,
O(m+n) total live state. If the first implementation needs another
unimplemented inverse query, that is its open primitive, not a closure.
First-tree strikes require path-stabbing closure; gamma-driver strikes
require dependency-forest cuts. State both structures explicitly rather
than calling both a shared subtree operation.

Keep two proof obligations separate: exact graph-native discovery and
global inspection volume. Semantic report counts, sparse state, valid
optimum pairs and static smaller-half movement do not prove either.
All three guards must run unchanged: head-boundary activation, rotating
flat failure banks, and the source-shadow pump (both variants).
Do not revive the full-star bill, freeze a supplied extraction order,
or claim that this counter refutes weighted conj:opaquecut or the target
bound. It refutes this explicit constructor, not the problem.

Only after the new producer and its bill are proved should we convert a static primitive to
linear time. The current packet compiler is logarithmic. A known
linear-time dominator/certificate primitive is a separate implementation
and proof choice; its different certificate choices need a compatible
mass proof. Integer buckets alone do not discharge this input bill.

Persistent global zero-cost/first-separation maintenance remains an
alternative if this attempt fails. It must retain explicit component,
certificate and inverse wake-up fields and pay every rejoining/rewiring
inspection. The one-wave halving bound cannot be restarted for free.

The old unit-cost preserver cannot simply be cited: in this 0/1 model a
tight zero-cost incoming arc can be a loop (the three-vertex backedge
guard). The shared zero-cost plateau mechanism is an actual proof task.
Integer buckets alone do not solve it. If completed, the scalar producer
replaces the weighted optimum-mate interface, not an additional layer on
top of its snapshots. Parent reconstruction is already paid even for the
O(mn) target; removing a producer's logarithm is NOT yet proved routine.

### Preserved rank-only failure-child consumer

For an ORIGINAL incoming tail u of a live head x, and a known TRUE proper
dominator h of x, return LOOP if G-x cannot reach u; otherwise return
Q_x(h,u), the first proper child after h in D(G-x).
A surviving original h->x arc answers immediately. There is no artificial
distinct-terminal rule, minimum pair length, or optimum-matroid role.

**Consumer closed:** dom_failure_cursor.py keeps one logical anchor list,
one mate and one forward cursor over distinct physical tail groups.
Semantic loops are absorbing; surviving parallel classes merge but do
not split. Partial deaths advance the known-member cursor. If the cursor
exhausts, its one class names a new TRUE dominator of x; only this advances
the source and resets the head. At most n such source epochs exist per
head over the WHOLE word. Total named queries and other consumer work
are O(mn); state is O(m+n). The core proves this reduction.

This does not revive the archived flat-optimum cursor. An optimum label
rise can reactivate optimum-matroid loops, but cannot restore reachability
in G-x. Unknown members remain ahead of the cursor even when all known
members of its anchor die.

**Oracle OPEN:** the reference retains ONE static G-x tree at a time.
Every solve and inspection is LIVE producer work. Its two-hub dense word
locks Theta(nm^2) inspections while main D stays flat. The new native
surviving-proof gate eliminates ALL live solves on that family, but is
not a general closure. One shared bank refreshed from each real fallback
still costs Omega(m^2) on a legal flat-D, flat-distance rotation family.
An implemented causal guard removes its shallow version, but the deeper
version (n=8H+2, m=H^2+11H) defeats the GUARDED implementation too.
All full failure trees are flat there, not just main D.
Its proof is in the compact core; both constructors and their complete
fallback counters are in dom_cached_failure.py. The initial-certificate
guard is genuinely struck in both refuters. No free refresh is assumed.
Correct per-head last-arc choices do NOT automatically form a global
sparse certificate (the old seven-vertex selector guard remains relevant).

Required theorem: a SHARED graph-native oracle with O(m+n) TOTAL state,
O(mn log n) TOTAL maintenance and O(log n) amortized named queries.
That would close the logarithmic bound via the proved consumer.
Constant-amortized queries PLUS O(mn) maintenance would yield the linear
bound; neither follows automatically from integer buckets.

The implementation contract for the next attempt is concrete: one fixed
original/auxiliary incidence bank; a genuine global ES first-unit tree;
one scalar label and retained establishing driver per split vertex; and
persistent zero-cost/first-separation state. Reuse the native static
queue, not a per-target solver. Charge ACTUAL incident tests across tree
rewires, flat repairs and component rejoining. The static halving argument
and the O(mn) numerical key volume are both established, but neither
alone pays this lifetime bill. Do not claim a last remaining inequality
has closed merely because a renamed counter is zero.

## Preserved rank-only route: shared replacement-proof discovery

Use genuine deleted-token causal descriptors and on-demand marks.
The existing incoming-tail compressed failure trees have linear semantic
state and O(mn) net-edit volume, but their native change discovery is OPEN.
The new consumer need not eagerly update every latent skeleton: demand
only its two representatives per head and budgeted forward admissions.

A legitimate nonloop answer q is also a CURRENT global child of h.
This is proved from the source premise; the unknown current global tree
must NOT be read to choose q. The new gate instead reads exact PREVIOUS
global D and a persistent failure-dominance fact, then independently
proves rank and nonloop status with original paths. Forward path checks
are now implemented and paid. Their failed checks do NOT announce a
semantic change: the rotation word repeats them with unchanged answers.

Next acceptance gate: graph-native SHARED replacement-proof discovery
across head exclusions, or a globally charged current-certificate repair
that safely suppresses these demands. Do not add another consumer or
one-last-bank cache. Reuse the already-known static dual-fault geometry
and native deleted-head seed; neither static encoding nor Cartesian seed
expansion is a new solution. State the actual maintained fields and
their inverse change-discovery bill BEFORE claiming an efficient producer.

Reject immediately:

- A full G-x rebuild or adjacency scan hidden inside a named query.
- Expansion of the opposite-bank Cartesian seed (the three-rail guard
  has Theta(mn^2) candidates and zero skeleton-topology changes).
- Replicated source graphs, full witness paths or historical pair matrices.
- Charging discovery to its answer count, a witness name, or a source event
  separately for every rider.
- Charging a shared proof-bank replacement to a changed class or ES label;
  the native flat rotation family disproves this.
- Assuming a sparse representation implements its own change feed.

Every implementation must fix its answer before the independent checker
runs. Test actual original-token deletions, not a supplied change stream.
No new architecture pivot without identifying which interface it replaces.

## Banked alternative: sparse-certificate repair

Preserve the NativeRankRepair route and its scoped results:

- Actual global ES tree, exact D, original incidence and C=B union R.
  A hit can be repaired by any genuine disjoint old-idom-to-head pair;
  optimum length is unnecessary.
- Native original-token compiler: O((N+M) log N) on a supplied token
  vector, linear workspace, with exact relative-dominator path minima.
  All positive O(n)-arc union compilations total O(mn log n).
- NEW: faithful old-sibling auxiliary basis lifts to C-delta plus at most
  2n real tokens. ALL final negative compression is now also paid.
- NEW: reachability-loss full-H candidates have at most n terminal-head
  baselines plus n globally fresh head-star retries, so they are paid.
- Surviving-head candidate INPUT is NOT paid. Whole-family rebuilding
  is refuted by a DAG: n=3E+H+1, m=3E+H+2EH and
  B=EH+(E(E+1)-1)H(H+1)/2 baseline H inspections. E=H=t gives
  Omega(mn^2), with EH true parent changes and ZERO full positive searches.
- Full negative-query discovery scans already have an O(mn) true-cut
  charge. Positive row publication/side-cache bill beta remains OPEN.
  Fresh source, fixed optimum and fresh winning-path admission are invalid
  standalone charges; the native nine-vertex all-old-H winner is locked.

Thus improving positive search alone does not close this alternative:
surviving-head candidate discovery is a separate bill. Do not put
compression back on the open list or turn a true cut into an exact parent
without proving it. Detailed row gates, cache comparisons and source-bank
specializations remain in the proof map, core and their modules.

The historical weighted legal-envelope/opaque-cut approach is preserved,
not declared implemented by either rank-only reduction.

## Verification and file discipline

Canonical new suites:

    python lnf/dom_overlap_potential.py --certify
    python lnf/dom_overlap_wave.py --random-words 100 --controller --exhaustive-four --output lnf/dom_overlap_wave_results.json
    python lnf/dom_overlap_wave.py --random-words 500 --max-n 20 --seed 20261052 --controller --output lnf/dom_overlap_wave_stress.json
    python lnf/dom_frontier_wave.py --random-words 100 --exhaustive-four --output lnf/dom_frontier_wave_results.json
    python lnf/dom_frontier_wave.py --random-words 500 --max-n 20 --seed 20261062 --output lnf/dom_frontier_wave_stress.json
    python lnf/dom_frontier_attack.py --output lnf/dom_frontier_attack_results.json
    python lnf/dom_frontier_policy_attack.py --output lnf/dom_frontier_policy_attack_results.json
    python lnf/dom_firstoffer_shadow.py
    python lnf/dom_overlap_potential.py --random-words 500 --seed 20261042 --output lnf/dom_overlap_potential_stress.json
    python lnf/dom_negative_family.py --exhaustive-four --output lnf/dom_negative_family_results.json
    python lnf/dom_failure_cursor.py --exhaustive-four --output lnf/dom_failure_cursor_results.json
    python lnf/dom_failure_cursor.py --random-words 500 --seed 20261029 --output lnf/dom_failure_cursor_stress.json
    python lnf/dom_cached_failure.py --exhaustive-four
    python lnf/dom_cached_failure.py --random-words 500 --seed 20261101 --refresh-bank --exhaustive-four --output lnf/dom_cached_failure_refresh_results.json
    python lnf/dom_cached_failure.py --random-words 500 --seed 20261101 --causal-guard --exhaustive-four --output lnf/dom_cached_failure_guard_results.json
    python lnf/dom_cached_failure.py --check-artifacts

The negative suite checks 100 words and 24,576 four-vertex transitions in
EACH active/forced mode, plus exact diagonal/asymmetric grading laws.
The cursor suite checks 100 words / 1,625 deletions, all 24,576 four-vertex
transitions, genuine partial-anchor death/promotion, class merges, nested
cuts, parallel tokens, mixed identifiers and a nonzero root. Its second
seed checks 500 words / 7,890 deletions. Oracle work remains visibly nonzero.
The native gate adds 600 words / 9,348 deletions and two exhaustive suites.
It checks fixed/shared-refreshed banks, path-index searches and explicit
live fallback counters. The rotation refuter keeps all main parents and
ES distances flat; its Omega(m^2) proof is independent of finite ratios.
The causal filter has a proved linear total maintenance bill; it does NOT
discover arbitrary deeper three-path witnesses. Its suite adds 500 words /
7,787 deletions and 24,576 small transitions. No further fixed-radius
guard is a closure target; solve shared discovery.

Preservation suite:

    python lnf/dom_static_certificate.py --exhaustive-four --output lnf/dom_static_certificate_results.json
    python lnf/dom_positive_admission.py --max-payload 10 --seeds 4 --output lnf/dom_positive_admission_results.json

Passing a probe certifies its assertions, never an asymptotic conjecture.
All-parameter obstructions reject their specified constructor, not the
problem. A failed approach is documented once, not reintroduced with a
new name.

The overlap suite checks 100 deletion words (1,696 deletions), all 24,576
four-vertex single-deletion transitions, and independent simple-path
enumeration on all 4,096 four-vertex graphs. It checks 9,216 reachable
target minima and 13,824 usable prescribed terminals by enumeration.
The parent decoder is fixed before LT checks it; all producer solves and
full original-input scans remain visibly nonzero and fully paid.
The second kernel seed adds 500 words / 8,754 deletions. A seven-vertex
legal deletion keeps every overlap label flat but refutes transplanting
the old unit-wave speculative depth tie-break. That supplied prefix is
NOT claimed to be a legal ST wave. The new native static wave supplies
the actual offered order; its deletion-dynamic reuse remains open.

Proved material goes in the compact core; measurements and retractions
go in Markdown. Preserve the historical manuscript until an actual
general solution selects the final dependency closure. Defer Lean.
Do not touch LNF/formal, LNF-only/shared files, the benchmark, other papers,
user work, commits, ignore rules, PDFs or released artifacts.
