# A genuinely cross-record credit route

2026-10-05. Conditional counting proof; the legal-wave premise is OPEN.
This does not replace an unresolved theorem with a data-structure oracle.
The unchanged native producer already discovers its input. We are pricing
its ACTUAL residual input, including failed root/interior/retry/packet work.

The baseline constant-capacity route below is preserved. The newer
policy-preserving query gate in DOM_FAMILY_QUERY_GATE.md has a weaker
first-headline target: packet residual P_other needs O(mn), whereas
ordinary search Q_other may total O(mn log(n+1)). Its complete bill is
O((m+n+mn+P_other)log(n+1)+Q_other), with linear TOTAL space.
The gate changes no decisions or actual inputs, only failed-query cost.
Consequently the new sufficient weighted Hall inequality gives weight
L=ceil(log2(n+1)) to a packet-bearing pair and one to a search-only pair,
with CL initial tickets per shared credit. The note proves the exact
matching implication; the universal LEGAL-wave inequality remains OPEN.
Unbounded LIGHT capacity alone no longer refutes the first target unless
it grows past its logarithmic allowance. No packet logarithm is dropped.

## Initial credits and the counting consequence

Let G be the initial ordered-pair groups and V the original n vertices.
Put C independent credits at every (a,v) in G x V, for an absolute C.
They exist initially and are never minted by a repair or installation.

For an actual residual incidence, let g=(u,b) be the tested group and
d=(x,y) the genuinely deleted group. Collapse the at-most-four phases
of this same (g,d) incidence. Its allowable credits are

    (g,x), (g,y), (d,u), (d,b).

The first two are the old local endpoint account. The latter two permit
borrowing across records: a heavily tested record need not pay every
cycle from its own row. All four use the SAME initially funded G x V
universe, not a new pool per deletion. A group may appear on both sides;
its credits are shared, not duplicated. Loops/duplicate choices collapse.

IF all actual distinct incidences can be matched to these credits with
load at most C, their number is at most CGn. The four-scan lemma then gives

    U <= 4CGn,
    T = O((m+n+mn) log(n+1)),    total producer space = O(m+n).

This implication is proved. Such a matching may be used only in the proof:
the slow observer may take superlinear research memory. No update needs
to store the credits, histories, matching or a discovered affected set.
The actual linear-space producer is unchanged. The constant-capacity
matching premise is NOT proved and no headline follows yet.

## Exact Hall obligation

For any credit subset Q, let S_a={v:(a,v) is in Q}. Let I(Q) be the actual
distinct incidences (g=(u,b),d=(x,y)) satisfying

    x,y in S_g  AND  u,b in S_d.

The precise sufficient and necessary capacity-C condition is

    |I(Q)| <= C sum_a |S_a|    for EVERY Q.

Necessity: each internal incidence must use a credit in Q. Sufficiency:
for any incidence subset A take Q to be all of its allowable credits;
A is contained in I(Q), so Hall's condition follows. Replace each credit
by C copies and apply the ordinary capacitated matching argument.
This is one aggregate lifetime inequality, not a per-head specialization.

## Independently paid endpoint classes narrow the obligation

The separate decremental-only SemanticLoopPacketWave preserves the old
producer and physical ES/catalog state. It retires a discovery group u->b
only when the PREVIOUS exact dominator tree says b dominates u, or an
endpoint is already unreachable. This is a proved rule, not a current
answer feed: every root-to-u prefix contains b, so a simple root path
cannot later use u->b without repeating b. Such arcs occur on NO simple
root path to ANY vertex. Deletions cannot revive that usefulness. Every
rooted spanning tree avoids them, and removing them from a static repair
subgraph preserves its reachability and all dominators. In particular the
grounded-packet proof is unchanged. Source/forest/TREE head-boundary
records that are not genuine domination loops are NOT retired.

The implementation has a separate discovery linked list, so physical
deletions of a retired group are still handled normally. An O(n) Euler
index of the pre-update dominator tree supplies each test in O(1).
Initialization costs O(G+n); each group unlinks once; all later checks
either yield a real surviving input or retire a group permanently. The
new metadata costs O(G+mn+actual surviving inputs), with O(G+n) state and
scratch. No bank-wide post-update scan or per-head failure tree is used.
This rule is not valid under insertions; the fully dynamic code is untouched.

Let U' be the actual residual input of this variant after the original
four paid head classes. Independently pay the following further subsets:

- Current PRIMARY groups: at most one per head in each of the four passes,
  hence at most 4nm inputs over the entire physical deletion word.
- A tested group newly becoming a genuine loop or losing its tail: at
  most four inputs at that transition. On every later update the previous
  answer already knows it is useless, so it is retired before yielding.
  These transitions contribute at most 4G, not a failure-funded mass.

Two more disjoint classes use the tested group's TAIL, not its head.
For g=u->b, an increase of the true IN label at u pays at most four
inputs of g on that update. For every initially reachable tail, that
label is its number of proper dominators minus one. Path-set inclusion
makes this integer monotone while u remains reachable, and its total
increase is at most n. Summing by INITIAL outgoing groups gives <=4Gn.
Tail ES-level increases have the same <=4Gn bound. Terminal tails are
already handled before these classes; root-tail values are constant.
No mutable membership or installation budget is used in either sum.

Call the residual after PRIMARY/new-terminal R0, as in the frozen policy
probe. Let R be EVERY input left after also paying tail-label and tail-ES
rises, including failed/dormant/head-boundary records. Then
U'<=4nm+4G+8Gn+R. Together with the independent retirement/index account,
the complete variant bill is

    O((m+n+mn+R) log(n+1)) time, O(m+n) total space.

Thus a constant-capacity Hall theorem on the distinct R incidences alone
would suffice. The stronger all-U premise above is still sufficient but
unnecessary. R=O(Gn) is OPEN; no output-sensitive reporter is assumed.
The choice of a group being current PRIMARY is used only in the proof,
not to permanently discard records that can change role after a splice.
Tail classifications likewise use only fixed post-answer maps. They do
not supply a changed set or select a producer operation. The separate
dom_residual_endpoint_charge.py audit checks the exact disjoint account.

## A quiet PRIMARY fault still produces real R input

One genuinely general part of R is now closed in DOM_PRIMARY_CREDIT.md:
if the genuine cause was PRIMARY and its head INITIALLY dominates the
tested tail, distinct incidences use (tested group, causing tail) only
once. Two comparable initial dominator heads cannot both ever be tree
children of that tail. Thus R_init<=4Gn without any fixed-D assumption.
Let R_other=R-R_init. Its complete bill is O((m+n+mn+R_other)log(n+1)),
linear TOTAL space; the global Hall obligation may now target R_other.
This does NOT price new-dominator or external/non-PRIMARY cause returns.
No native producer or previously frozen observer was modified.

The parent-rotor construction there has exact R=s(TH+2) at s same-level
PRIMARY rotations, all labels flat, with s(TH+1) paid by this lemma.
Its nested-target amplifier has R=K(TH+2), not E times that amount: a
future target's zero proof is already in the genuine deleted-head seed.
For E>1 all of the final dense mass is R_other. These are scoped proofs,
not the missing general crossing-shield or constant-capacity theorem.

The eight-vertex guard has arcs, IN THIS order,

    0->1,0->5,1->3,5->6,6->2,6->7,3->4,
    3->2,2->3,2->4,4->2,7->4.

Delete the actual tree token 6->2. Head 2 reparents from 6 to 3 at level
3. All distances and dominators remain unchanged: the only nonroot proper
dominator parents are 5 for vertex 6, and 6 for vertex 7. For example the
two internally disjoint paths to 2 are 0,1,3,2 and 0,5,6,7,4,2; analogous
paths to 3 and 4 certify that their sole proper dominator is 0. A valid
level map attained by both trees is 0:0;1,5:1;3,6:2;2,4,7:3.

Initially drivers 3->2,2->3,2->4 all use ROOT-OUT as witness. After the
splice these free paths lie wholly in the 1-subtree, so that witness
disappears despite each token remaining live and semantically non-loop.
The previous certificate consists of the first ten tokens. Its survivors
plus the new tree and the GENUINE head-2 seed add 4->2, but not 7->4.
In that subgraph 1 dominates 3 and 3 dominates both 2 and 4. Consequently
the sparse prepass cannot certify the old answer: it is not an oracle.
The real foreign-head star at 4 discovers 7->4 and restores the answer.

Both baseline and intact-root persistence have U=5,paid=4. The semantic
filter removes nothing in this core. Two U inputs are current PRIMARY;
the other three remain R. This refutes an attempted TREE-fault/flat-label
shortcut, not the Hall bound or the problem. Adding x leaves with 4->x
and x->4 proves a uniform cloud of useless discovery records: the latter
are genuine domination loops, while the core's changing-role records
remain. The filter costs one retirement per leaf, not a free group reset.

## A proof must use legal native geometry

The bare endpoint/deletion-order version is FALSE. Take all G=n(n-1)
ordered nonloop groups and an arbitrary total death order. Declare every
earlier-deleted d to cause an incidence at every still-live later g.
This relation is temporally acyclic and respects group lifetime, but has
G(G-1)/2 incidences. Its universe has only Gn credits. Any capacity is at
least (G-1)/(2n), which grows with n. This is a SYNTHETIC relation, NOT a
legal dominator run or a lower bound for the problem.

Consequently endpoint containment, temporal acyclicity, rank feasibility,
or a sparse certificate alone cannot prove the Hall obligation. The
SOURCE-grounding/target-stop/sparse-seed policy must enter its proof. A
legal failed Hall cut supplies the exact repeated-use witness to attack;
do not promote a few matched families to the universal statement.

### Scheduling is necessary even on legal graphs

There is an all-parameter POLICY obstruction, not just a synthetic
relation. The sorted-interior live-catalog source comb of
prop:reset-flatcomb in the technical core has

    n=k+H+4, G=m=k^2+2k+Hk+H+4,
    Z_fan=H sum_{j=1..floor((k-1)/2)} (k-2j)(k-j+1).

Its primary tree is protected; all true labels/levels are flat. At each
heavy genuine red-to-red deletion, the policy scans every fan's live
incoming groups before repairing its retained red ancestors. These fan
inputs are in old U: their head is not the deleted head, their selected
tail survives and is not a domination loop, and neither endpoint's true
label/ES level rises. Paying the PRIMARY b->fan input leaves k-j rather
than k-j+1 red inputs per heavy scan, so the weaker final R count is

    Z_fan_R=H sum_{j=1..floor((k-1)/2)} (k-2j)(k-j).

Each directed causal group dies once, so all these fan (g,d) incidences
are distinct, not repeated phases. At H=k and even k,

    Z_fan=k^2(k-2)(5k+4)/24,
    Z_fan_R=k^2(k-2)(5k-2)/24,
    Z_fan_R/(Gn) ~ 5k/96.

Any matching into the SAME G x V credit universe therefore needs capacity
Omega(k) on this legal old policy, irrespective of its four-choice map.
The full graph, ordered word and era induction are banked in that
proposition; this is not extrapolation from the ablation measurements.

The current policy's decreasing VALID selected-subtree mass tries a red
ancestor before its fan descendants and suppresses these fan inputs on
the whole family (prop:reset-subtreecomb). A mere claim of exact answers,
protected TREE, genuine deletions or sparse state cannot imply the Hall
premise. The current scheduling/grounding invariant must appear in its
proof. Finite SortedTarget ablations also fail capacity one, but no
all-parameter law is asserted for that different policy. Neither result
is a lower bound for dominators or a refutation of the current R target.

### Precisely where unchanged-label offer births come from

For the retained global-overlap offers (fixed costs zero/one), let phi and
phi' be the exact point potentials before/after a deletion, and T,T' the
legal primary trees. For every point surviving reachability,
phi' >= phi. Old-potential feasibility also holds on ALL new offers in T'.
If a current tight offer q->v of cost c enters a flat point v, then

    phi(q)+c >= phi(v) = phi'(v) = phi'(q)+c >= phi(q)+c.

Every inequality is therefore equality: q is flat too, and that offer is
numerically tight under the OLD potential. If its live Original token
and q-on-path incidence also existed in T, it was an OLD tight offer.
Deletions introduce no new physical token. Private/root offers are fixed.
Consequently every genuinely NEW tight offer into a flat point is due
to a NEW PRIMARY-path incidence, not a label rise elsewhere. With fixed
T the tight incoming offers of flat points can only disappear; no
changed-label point can supply a new tight predecessor to a flat point.

This is a proved structural restriction, not an efficient reporter or a
bound on all implicit q/record incidences. True-label-rising HEAD inputs
are already independently paid by initial degree and integer travel.
Numerically flat path births and loss/reuse of SOURCE proofs remain the
hard cases. An unchanged Gamma vector does NOT imply a fixed offer graph;
the quiet PRIMARY guard and returning-splice families prohibit that step.

The separate ImmediateTargetPacketWave checks at most two actual target
paths after each grounding event. One extra proper-point candidate comes
from ONE paid genuine-head scan, never from an oracle. Its correctness,
O(mn log(n+1)) additional work and O(n) additional state are proved in
DOM_TARGET_RECHECK.md. Its residual must be counted afresh and is still
OPEN. The decoy guard there refutes completeness of a one-candidate cache;
the baseline fallback pays those misses. Do not infer a new universal
pseudoforest law from the reduced fixtures, or reset the initial credits.

The newer TargetUnionPacketWave completes only the FIXED-target entry
operation: one common-endpoint path union, built in O(n) extra space per
deletion, exposes ANY old-tight entry on its first grounding callback.
DOM_TARGET_RECHECK.md gives the proof and independent O(mn log(n+1)) added
bill. This eliminates the decoy miss without an index per head or a
callback star. It does not discover the other grounding components or
price their lifetime R. Apply the Hall target to its actual input stream;
neither callback completeness nor the earlier finite matchings prove it.

The existing local pseudoforest proof and B=O(Gn) route remain valid and
open respectively. This account can succeed even when one record has
many excess edges and no own-head travel: it may use unused deleted-group
credits. It therefore does not REQUIRE the stronger excess-to-own-head
transfer. If this account fails, a larger universal constant or another
aggregate injection may still suffice; capacity one is only the first test.

## Executable boundary

### A quadratic flat repair that cannot pump its ordered suffix

This is a scoped all-parameter result for the NEW target-union producer,
not the general Hall theorem. Put k=n-3>=5 and model vertices 3,...,n-1;
gate=3,w=n-2,z=n-1. In THIS order take 0->1,0->2, blue arcs 2->model,
1->gate,1->z, then all ordered nonloop model arcs. Thus m=G=k^2+4.
Protect the blue tree and red path

    0,1,z,w,gate,4,5,...,n-3.

First delete z->v for every model v except z,w, then delete 1->gate.
There are k-1 genuine deletions. Every model retains independent blue
and red root paths; every dominator is root and every ES level is fixed
(models have level two). This holds for EVERY subsequent deletion word
avoiding the protected paths. Nothing is supplied to the producer.

The exact residual account at the last prefix deletion is

    R=(k-2)^2+1, PRIMARY=k-2, total star input=k^2-k+1.

Proof of the producer state, not just a fitted counter: in the initial
legal static wave, 1->gate and 1->z are offered at ROOT-OUT. All model IN
points have equal primary hop depth, and gate has smallest identifier.
It settles first, offering every other model IN point via gate. The z
entry was already offered, so equal candidates do not replace 1->z.
All private OUT points have potential one and settle after IN potential
zero. Thus the old zero forest is a star at gate, plus independent z.
Preparatory z-arc deletions miss that certificate and preserve this state.

At the gate loss the sparse prepass lacks z->w: it is neither an old
selected driver nor in the genuine gate seed. No zero offer enters the
remaining model component in that subgraph. All other model IN points
retain valid parent gate; the gate descriptor alone is broken. The mass
order tries gate, then equally sized model IN leaves by identifier.
Consequently k-3 early leaves precede w. Each has k-1 live incoming
groups: one blue PRIMARY and k-2 dormant red groups, with no proper
grounded zero point. At w all k groups are read; its last red tail z
supplies the entry. The target union immediately uses live w->gate.
The early leaves contribute (k-3)(k-2) residuals and w contributes k-1,
giving the display. Gate root/interior input is separately own-head paid.
No tail/head label or ES travel and no semantic death pays these residuals.

Thus even COMPLETE fixed-target entry does not imply O(n) remaining work
per flat deletion. The general proof needs its INITIAL global credits.
This family does not refute them: every residual is at the same genuine
deletion 1->gate, once per tested group, so (g,1) is a UNIT-capacity
matching of the whole displayed mass.

The stronger suffix statement is also proved for the ORDERED red path:
after the prefix, EVERY legal suffix has ZERO additional R. The core
drivers 1->z,z->w,w->gate are protected and first-establish their points.
All early points have a selected parent at the core or at a smaller early
identifier. This invariant holds initially. On a selected-driver deletion
into early b, its protected predecessor b-1 (gate for b=4) is outside b's
old proof subtree. The genuine head seed includes that live replacement;
old C minus the deletion plus the seed already proves ALL old potentials.
A certificate miss needs no replacement. The full sparse wave therefore
returns without ANY foreign star. Its core settles before early points;
old earlier-parent arcs, with the replacement at b, make early points
available in identifier order. A larger early tail cannot establish an
already settled smaller head. Thus the earlier-parent invariant returns,
completing induction for arbitrary legal suffixes, not just sampled words.

Do NOT extend that invariant to an arbitrary reference-tree order. On the
same n=12 physical arena with non-monotone protected early spines, the
locked greedy words have total R=60,55,71 instead of the prefix's 50.
They remain flat and legal; extra suffix input is real. Their mixed
capacity is one, measured only. The general theorem still has to price
these non-monotone returns. This is not a per-update or a problem lower
bound. The exact replay/attack is dom_union_credit_attack.py.

These blue-star arenas also have a direct problem-level simplification,
independent of this producer. With protected 0->1,0->2 and 2->every model
vertex, run the existing UnitES on G-2. A model v reachable there has
idom(v)=0: its avoiding path and 0,2,v are internally disjoint. Otherwise
every root path uses 2, and its direct 2->v edge excludes any additional
proper dominator, so idom(v)=2. The two branch vertices have idom 0.
One such ES state plus O(n) explicit output per deletion has O(mn) total
time and O(m+n) space; blue TREE plus its avoiding tree is a full sparse
certificate. This is a RESTRICTED graph class, not our general theorem.
It proves why these policy refutations are not problem lower bounds.
Do not spend another round treating more one-blue-star words as a complete
general gauntlet. General PRIMARY branches/splices and shared non-monotone
SOURCE proofs remain necessary proof cases.

dom_global_causal_credit.py records actual native yields, fixes each answer,
then runs independent answer/certificate checks and the slow matching.
It collapses phases, retains capacity-one refutations and their Hall cuts,
and tests the synthetic dense DAG separately. It never changes the live
producer. No source/feed/oracle or logarithm-removal claim is made.

The next mathematical task is the WEIGHTED Hall inequality in the
query-gate note on legal mixed-incidence cuts, including repeated flat
packet repairs. The unweighted inequality here stays sufficient, but is
stronger than required for the first target. Do not rerun
only the nested-source template, require each row to be a pseudoforest,
or reset credits after a label rise. O(mn) separately needs the static
compiler and forest-operation logarithms removed, not only a bucket queue.

The frozen manifest covers sixteen scaled native fixtures, including the
legal positive-B figure-eight and its nested/watcher extensions, shadow,
comb, reverse-chain and quiet-reset words. Each has mixed capacity one.
This is nonvacuous, but finite. For example reverse-chain(16,16) has U=779,
distinct incidences=779 and mixed capacity one; its largest SINGLE-deletion
endpoint capacity is ten. Thus a simple low-density-per-deletion account
is not what these matchings establish.

The separate 100-word random corpus (seed 20261108,n<=16,loops/parallel
tokens) has 6,071 deletions,U=128,87 distinct incidences; eleven words have
U>0 and maximum mixed capacity is one. The synthetic dense temporal DAGs
at n=4,6,8 require capacities 2,3,4. No synthetic word is represented as
legal dominator input. The manifest records 23 named DOM source hashes
and the hash of its frozen input manifest; this is not a claim of formal
proof certification or a hash of every transitive Python import.
