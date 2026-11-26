# Causal input charge: the first cycle is paid

2026-10-05. This is a proved counting/charging lemma, NOT a proof of the
general dominator bound. No producer or discovery interface changes.

## Definitions

Fix one legal word of the native HeadTargetPacketWave constructor. There
are n original vertices and G initial ordered-pair groups. For each tested
group g, H_g has one edge for every DISTINCT genuine deletion causing a
residual U inspection at g. The edge has that deleted arc's original
endpoints; opposite directions remain distinct undirected edges. Nonlast
parallel-token deletion does no star work. Each distinct edge accounts for
at most four phases by the existing four-scan lemma.

Let V(H_g) contain only incident vertices. For a connected component C set

    b(C) = max(0, |E(C)| - |V(C)|),
    B = sum_g sum_C b(C).

B counts excess beyond a pseudoforest, NOT ordinary cycle rank. A component
with exactly one independent cycle has b(C)=0.

## Counting lemma and explicit independent credits

For a tree component E=V-1; for a cyclic component E=V+b(C). Thus, writing
F_g for the number of tree components,

    |E(H_g)| = |V(H_g)| - F_g + sum_C b(C).

Since |V(H_g)|<=n,

    U <= 4 sum_g |E(H_g)| <= 4Gn + 4B.

The 4Gn credits are present initially: (original tested group, original
vertex, one of four phase slots). They are not minted by a failed repair,
a re-key, an installation or a new certificate. The construction below
assigns all non-spilled edges injectively to their vertex credits.

Process a history's distinct edges in any order, retaining a pseudoforest.
Keep an edge unless it closes a second cycle inside a retained component,
or joins two already-cyclic retained components. Otherwise merge the
components, recording whether the new component has one cycle.

This greedy subset has MAXIMUM cardinality. A full-history tree component
loses no edges. In a full-history cyclic component, every final retained
component must be cyclic: a retained tree component would have accepted
every crossing edge when that edge was processed, and hence could not
remain separate; if it were the full component, its first cycle would have
been accepted. Each retained component therefore has as many edges as
vertices. The full cyclic component keeps V edges, the greatest possible
for any pseudoforest subset. Exactly E-V=b(C) edges are spilled.

A retained tree assigns each edge to its child after choosing a root. A
retained unicyclic component assigns cycle edges consecutively to distinct
cycle vertices, and off-cycle edges to their children away from the cycle.
Loops and two opposite directed edges forming a two-edge cycle obey the
same rule. Thus every retained edge has a distinct incident vertex. Its
at-most-four phase reads use that vertex's four slots. Spilled reads number
at most 4B. This is a constructive, non-circular global charging map.

The histories and assignments are SLOW post-answer proof analysis. They
are not maintained producer state, and do not supply affected sets or
replacement records to an update. Hence no superlinear live-state claim
is smuggled into the constructor's space bound.

## Why first cycles do not require semantic-change credits

The legal fixed-TREE seed with three watcher leaves is locked by
unchanged_failure_row_guard() in dom_pseudoforest_charge.py. A watcher w has
only 1->w entering and w->6 leaving, while 0->1 stays live. In EVERY G-6 its
failure-tree ancestors are {0,1,w} and its descendants are {w}; both rows
are unchanged throughout the word.

Nevertheless the tested record w->6 is inspected on the three genuine
deletions 8->10, 8->3, 3->10, producing a causal triangle. No new ancestor
OR descendant fact of this tested tail pays that first cycle. The vertex
credits above pay it outright: three edges, three vertices, B=0. This
refutes a direct first-cycle-to-own-failure-row injection, not the global
upper bound or all cross-record semantic accounts.

## The actual remaining theorem

The separately paid native work and the new count give

    T = O((m+n+mn+B) log(n+1)),    producer space = O(m+n).

The universal graph-native claim B=O(Gn) is OPEN. The stronger claim that
all H_g are pseudoforests (B=0) is now REFUTED by the legal witness below.
Its bounded positive excess does NOT refute B=O(Gn) or decremental O(mn)
dominators. Earlier finite B=0 manifests remain true within their scope.

The next structural proof must fund ONLY genuine excess incidences, including
primary splices and returning certificates. Stop trying to pay first cycles
by semantic changes they need not cause. Do not multiply a selected-driver
loss budget by all tested head records without a global product bound.
Finite B=0 runs are evidence only; no unconditional headline follows.

At a FIRST spilled edge, the retained past plus that edge contains a
connected two-cycle witness: either an edge added inside a unicyclic
component, or an edge joining two unicyclic components. Prune tree leaves
and suppress degree-two vertices. Its core has E=V+1 and
sum(degree-2)=2, so it is a figure-eight (one degree-four vertex), a theta
(two degree-three vertices joined three ways), or a dumbbell (two cycles
joined by a path). These are causal-history cores, not arbitrary graphs
supplied to an update. The next proof/attack should explain those three
legal first-excess motifs, including actual native certificate choices.

## A legal figure-eight: the zero-excess shortcut is false

dom_causal_bicycle.py fixes an initial 23-vertex, 57-arc graph and sixteen
actual deletions. It supplies no extraction prefix, changed set, answer,
certificate or artificial reset to the producer. For the tested record
13->6, the actual residual inspections occur at steps 2,4,6,11,13,15:

    8->10, 8->3, 3->10, 19->10, 19->15, 15->10.

These are two triangles sharing original vertex 10: six distinct edges,
five vertices, one component. Therefore its excess is exactly one. The
unit-endpoint Hall obstruction has six edges inside those five vertices.
Across all records the native run has U=99 and B=1. The separately scoped
PersistentRootPacketWave has the same result, so suppressing gratuitous
solver-tie forgetting does not restore the pseudoforest claim.

Both triangles occur during flat tested-head labels and ES levels. BETWEEN
them, deletion 3->6 at step 7 raises Gamma(IN(6)) from 0 to 1; deletion
1->6 at step 8 raises its ES level from 2 to 3. The shared carrier's
driver is genuinely selected by the native algorithm; it is not supplied
by the adversary. Independent post-answer dominator, certificate,
offer-path, ES and catalog checks validate the whole legal word.

Nested-source and watcher-width extensions are executable finite attacks,
not all-parameter asymptotic laws. In particular, they change some native
ties as their size changes. Their positive excess is recorded rather than
discarded or mislabeled as a general lower bound.

A balanced 25-vertex variant is a concrete QUIET-splice attack. The real
deletion 23->6 changes the primary parent of 6 from 23 to 13 at ES level 3.
With entrance 3->14 and the alternative 6->14, its head label stays zero
for the entire word. The first causal triangle survives, but the second
lacks 19->10. This is not inferred just from B=0: before that deletion the
kept tokens plus its genuine head-10 seed contain the zero-label OFFER
proof

    ROOT-OUT -> 8 -> 12 -> 5 -> 11 -> 4 -> 3 -> 14
             -> 19 -> 21 -> 16 -> 15 -> 10 -> 6.

These are offer-witness points, NOT a path of original input arcs. The
corresponding Original drivers are respectively 7->8, 8->12, 12->5,
5->11, 11->4, 4->3, 3->14, 18->19, 19->21, 21->16, 16->15, 15->10,
10->6. Each witness is on its driver's actual current TREE path and has
label zero. All drivers are kept old tokens except 15->10, which belongs
to the paid incoming seed at the actual deleted head 10. The deleted
19->10 is not a tree token, so these support paths are unchanged.

Old feasibility lower-bounds every point by its old value. The rooted
tight proof attains old value zero at head 10; deletion locality therefore
certifies the entire old dominator answer. This proves THIS absorption
without a current-answer oracle. The native run performs no ordinary star
scan at that deletion. It is not a general excess-to-learning theorem.

In the otherwise balanced entrance-9 variant, the ES level is still flat
but the head label rises once and B=1 survives. Hence an ES rise is not
required for positive excess. Both policies are checked in both variants.

## Quiet-reset guard: a uniform precondition and a scoped absorption

dom_causal_quiet_reset.py adds a backup carrier and sink followers to the
balanced entrance-3 fixture. Its permanent original paths to head 6 are

    red:  0,1,13,6
    blue: 0,2,24,7,8,12,5,11,4,3,14,18,19,22,17,21,16,15,25,10,6.

They are simple and internally vertex-disjoint. No prescribed deletion
removes an edge of either path, regardless of deletion order. Hence no
nonroot vertex can dominate head 6: Gamma(IN(6))=0 at EVERY prefix. The
red path has length 3, and neither initial root neighbor enters head 6.
Thus its ES level is exactly 3 at every prefix. Adding any number of the
specified sink followers preserves this argument. This is a uniform proof
of the ATTACK PRECONDITION, not of its input-work bound.

On the default 30-vertex, 69-arc, nineteen-deletion word, both native
policies perform U=121, B=0. The focused 13->6 stream is

    8->10, 8->3, 3->10, 19->10, 19->10, 15->10, 15->10.

The second pair of repetitions is phase work, not new causal edges. The
missing middle deletion 19->15 has no ordinary star input. Immediately
before it, the kept original drivers, plus 16->15 from its GENUINE head-15
seed, support this zero-label offer-point chain:

    ROOT-OUT,8,12,5,11,4,3,14,19,22,17,21,16,15.

The corresponding drivers are 7->8, 8->12, 12->5, 5->11, 11->4, 4->3,
3->14, 18->19, 19->22, 22->17, 17->21, 21->16, 16->15. The guard verifies
each witness on the actual current TREE path. Deleting 19->15 is not a
TREE fault; all these paths and old labels survive. Old feasibility and
this rooted tight proof attain the old head-15 value. Deletion locality
then certifies the full old answer. This explains THIS absorption without
an answer oracle. It does not bound how often similar support is lost.

The separate dom_causal_protected_adversary.py removes the fixed-death-list
restriction: every initial arc outside the two permanent paths may die.
It also allows preparatory non-certificate deletions and legal initial
incidence-order changes. Only the adversary knows the protected paths;
the unchanged producer receives ordinary graph input and actual deletions.
All clone-chosen words are independently replayed and checked. A positive
excess or head-travel violation is retained, not rejected by an assertion.
No finite zero establishes the lifetime transfer below.

## Independent head-travel credits: mass proved, transfer still open

Let L_b(t) be the finite IN-label increase of a live original head b from
initialization to t, and E_b(t) its unit ES-distance increase. Retain the
last finite values after loss of reachability. Deletion preserves all old
dominators of a vertex that stays reachable, so its dominator depth, and
hence its IN label, cannot decrease. Both depth and finite distance are
bounded by n-1. Thus, with initial group indegree deg_G(b),

    sum_b deg_G(b) L_b <= Gn,
    sum_b deg_G(b) E_b <= Gn.

These units are independent of failures, stores, installations and B.
Each group entering b has its own label/level increment coupons. They are
paid once over the ENTIRE deletion word, not restarted at each source or
label era. Initial vertex coupons are likewise never restarted.

One sufficient candidate is the PREFIX transfer

    b_g(t) <= C (L_head(g)(t) + E_head(g)(t))

for one absolute constant C, where b_g(t) is the full-history pseudoforest
excess for g up to t. This transfer is UNPROVED. Even the tested C=1,
label-only specialization is evidence, not a lemma. A global transfer
could suffice without this stronger per-group statement.

IF such a transfer is proved for the executed native policy, summing gives
B<=2CGn, U<=4(1+2C)Gn, and the linear-space O(mn log(n+1)) target follows
from the already priced work. Prefix dominance also gives an explicit
greedy injection of spilled incidences into previously created increment
coupons. The counting consequence is proved; the geometric premise is not.

The figure-eight supplies a nonvacuous test: its single spill can take the
single intervening label-rise coupon of group 13->6. It does not explain
why every future spill must have an unused coupon. That implication,
including quiet primary splices and legal changes of selected proofs,
must be proved or attacked directly. Simply restarting a pseudoforest in
each era would cost up to Gn^2 and would NOT close the target.

The alternative in DOM_GLOBAL_CREDIT.md borrows credits across records:
(g,d) may use an initial endpoint credit in row g OR row d. Its exact Hall
premise is open, but need not imply the stronger own-head transfer above.
The counting consequence is proved without a new producer/feed interface.
