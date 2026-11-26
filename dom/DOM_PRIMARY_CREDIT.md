# Primary causes: one closed initial-chain charge and its boundary

2026-10-05. These are written proofs, with independent executable checks,
not mechanical certification. The GENERAL linear-space headlines remain
OPEN. The producer is unchanged; all classifications are post-answer.

## Initial-chain primary-cause lemma (general, proved)

Let D0 be the initial dominator tree on the initially reachable vertices.
Fix a tested initial group g=(u,b) and a vertex x. Among ALL initial arcs
x->y whose heads y dominate u in D0, at most one distinct head can EVER
have x as its parent in a rooted original spanning tree of a later graph.
This holds for arbitrary deletions, not just a flat word or an ES tree.

Proof. Such heads lie on one D0 ancestor chain. Suppose two distinct
heads y1,y2 exist and y1 properly dominates y2. The initial arc x->y2
forces y1 to dominate x initially: a root-to-x path avoiding y1 followed
by that arc would reach y2 avoiding y1. If x=y1, x->y1 is a self-loop and
cannot be a rooted tree edge. Otherwise this domination persists under
deletion while x survives. A rooted tree with parent x at y1 has a
root-to-x prefix avoiding y1, a contradiction. Therefore only the deepest
such initially reachable outgoing head of x could ever be a tree child.
No current-label, cursor-reset or installation credit enters the proof.

Consequently collapse the at-most-four passes of a residual incidence
(g,d=(x,y)). If the actually deleted token was PRIMARY immediately before
the update and y dominates u INITIALLY, charge it to the initial (g,x).
Distinct deleted groups cannot use that credit twice. Nonlast parallel
deletions exchange representatives at identical endpoints in the live
catalog: the logical TREE and selected offers stay unchanged and sparse K
contains the old full logical certificate, so they produce no residual.
Thus all actual input in this class, R_init, satisfies

    R_init <= 4Gn.

The initial-chain condition is essential. It is NOT enough that y
dominates u only after an earlier update. Nor does a non-PRIMARY token
have the rooted-tree prefix used above. This is a new disjoint proof-only
class after the existing endpoint charges; let R_other=R-R_init. The
unchanged producer now has the equally complete, stronger accounting

    T=O((m+n+mn+R_other) log(n+1)), total space O(m+n).

R_other=O(mn) is OPEN. A capacity-C Hall proof for R_other, combined with
the displayed injection, gives capacity at most C+1 for the whole residual
using the SAME G x V universe. No credits are renewed after true changes.

## Exact flat parent-rotor law (scoped, proved)

Parameters s,T,H>=1. Vertices: root 0; branches 1,2; cores
A0,...,A_{s+1}; H fan heads F; target X; T tails Z; backups B0,...,B_s.
The enumeration is 0,1,2,A0,F,A1,...,A_{s+1},X,Z,B. Arcs, in order:

1. 0->1,0->2; 1->all cores and fan heads.
2. Ai->X, in increasing i; X->all Z; Ai->Bi.
3. Z0->all cores; every Z->every F.
4. 2->A0; Bi->A_{i+1}.

Delete Ai->X for i=0,...,s-1, in that order. Sizes are

    n=2s+7+T+H, m=G=5s+11+T+H+TH.

All cores, X and fan heads have idom 0; each Z has idom X, each Bi idom
Ai, and the branch vertices idom 0. The protected right chain through
A0,B0,A1,... supplies paths avoiding 1; the left branch supplies disjoint
alternatives. At every deletion at least two core entrances to X remain.
All dominators, overlap labels and ES distances stay fixed. The physical
parent of X rotates from Ai to A_{i+1} at the same distance.

Induction on the EXACT native state before deletion i:

- A0 is established by 2->A0 at ROOT-OUT.
- Learned Aj (1<=j<=i) uses B_{j-1}->Aj at IN(A_{j-1}).
- Future Aj (j>i) and every F use Z0 as their driver at IN(Ai).
- X uses A_{i+1}->X at IN(Ai).

For the initial wave, A0 is the first model zero point. Its cut exposes
the Z and backup exits at the same potential. Z's driver tags precede
the backup tags; if the tail side is exposed, the X subtree precedes Bi
in the primary Euler order because Ai->X precedes Ai->Bi. On either
exposed side Z therefore first-establishes the future cores and fan.
Equal candidates never replace that choice. The other original IN
model points have potential zero; private OUT points wait at one.

After the rotation, the old IN(Ai) is off the fan and future-core paths.
The sparse prepass lacks the unused B_i->A_{i+1} entry. The genuine X
seed contains only future core entrances whose old zero proofs are not
rooted, so it cannot restore X yet. Each fan is a broken root, enumerated
before the next core by its identifier (not a mass-order interior).
Its T tail inputs and one left PRIMARY input cannot find a grounded
zero point. All tails have IN label one; the shared branch OUT has one;
the new core IN is not grounded. The selected-driver forward query fails
for exactly the same reason.

The next core's three incoming groups are 1->A_{i+1}, Z0->A_{i+1}, and
B_i->A_{i+1}. The last establishes it at the still-rooted IN(Ai). The
complete target union immediately uses A_{i+2}->X at IN(A_{i+1}) and
finishes: no other broken core is searched. Full sparse restoration
keeps all learned rooted descriptors. The same exposure/tie rule places
the remaining cores and fan at IN(A_{i+1}), returning the induction.

The genuine X star has s+1-i live inputs, the fan H(T+1), and the
establishing core three. Therefore at deletion i, exactly

    star input=TH+H+s-i+4, R=TH+2, fan R=TH, PRIMARY=H+1.

Summing: R=s(TH+2), PRIMARY=s(H+1). R_init=s(TH+1); the one remaining
input per update is the winning backup entry, whose tail is not dominated
by X initially. For s=T=H=t this is Theta(mn) actual residual input with
ZERO endpoint travel. It rejects a per-update O(n) residual shortcut,
but not the general total target. Explicit unit credits (g,Ai) match
the whole lifetime, since each causing tail Ai is distinct.

## Nested amplification: the future-entry shield (scoped, proved)

Reuse K+2 cores and the SAME tail/head fan. Replace X by E targets
Y0,...,Y_{E-1}. Each core enters every target. Protect the chain
Y_{j+1}->Yj and feed Z only from Y0. Keep the same ordering of the other
arcs. First remove ALL K+2 core entrances at each Yj, j<E-1, then the
first K core entrances of Y_{E-1}. Sizes:

    n=2K+E+T+H+6,
    m=G=(K+2)E+4K+E+T+H+TH+8.

Before the last core entrance of an early phase dies, the future
Y_{j+1} still has its primary parent A0 and a zero SOURCE proof independent
of Yj's rotating subtree. Its protected arc Y_{j+1}->Yj is in the GENUINE
head seed. IN(Y_{j+1}) is a proper zero point on that free path, so the
sparse seed proves the old head value and deletion locality restores the
entire old vector. No foreign star is needed in these flat early steps.

At the final entrance loss, only Y_{j+1} enters Yj. Hence its label and
its dominated lower target/tail labels rise. Those inputs are funded
by true travel. The future zero source still serves the unchanged fan
and cores; no residual is paid. No backup entries were learned by stars
in these early phases. Minimum-order compilation returns the same
Z0-first core/fan state at the future targets. Induction through the
E-1 early phases gives R=0 there.

In the final phase there is no future target. The exact parent-rotor
induction applies, with a longer chain below the moving target but the
same zero free-path boundary. Thus

    R=K(TH+2), PRIMARY=K(H+1), independently of E.

The attempted E multiplier is absent, not paid by an installation.
For E>1 the final target did NOT dominate the tails initially, so this
entire final residual is R_other. The initial-chain lemma therefore does
not hide the remaining difficulty: new dominators cannot renew its pool.
This shield proof covers this specified chain geometry only. A general
future-entry shield/Hall bound on crossing SOURCE proofs is still OPEN.

The independent runner is dom_primary_rotor_attack.py. Its post-answer
checks include exact descriptor induction, full D/certificate/catalog
replay and exact residual pair identities, plus arbitrary loop/parallel
words. Its matching and saved histories are slow research state, not
linear-space production state or a graph-native change feed.
