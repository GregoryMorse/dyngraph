# Tightness-only forward queries, with the packet boundary kept explicit

2026-10-05. GENERAL closure remains OPEN. This note proves a query gate,
its graph-native cache maintenance and a stronger SPLIT parameterized
bill. It does not implement an inverse reporter or price every residual.
The new candidate preserves the frozen TargetUnion's entire decisions.

## Convex old regions and a linear family forest

Let D be the PREVIOUS exact dominator tree, and T the rooted original
tree after a genuine deletion/ES repair. For surviving vertices a,u with
a dominating u in D, every vertex w of T[a,u] is also dominated by a
in D. Otherwise an old root-to-w path avoiding a, followed by the live
T suffix to u (which avoids a), would reach u avoiding a. The same
argument applies before or after deletion. Thus every old dominator
region is a connected rooted region of T, not an arbitrary colored set.

For each live h make one family tree F_h. It contains root R_h=OUT(h)
and, for every OLD D child c of h, gate I_c and spacer O_c. Its edges are

    anchor(parent_T(c)) -> I_c -> O_c.

Here the anchor is R_h if parent_T(c)=h, otherwise O_a for the OLD D
child a of h dominating parent_T(c). The live arc parent_T(c)->c forces
h to dominate that parent. Also a!=c: a tree parent cannot be dominated
by its own child. The anchor a occurs before c on T's root path, so the
family graph is a rooted tree. Across ALL families the node count is
exactly 3n_r-2. No n-vertex tree is replicated at every source.

Put phi_h=depth_D(h). The old overlap potential of R_h and every I_c is
phi_h; every original auxiliary point in the interior represented by
O_c has potential at least phi_h+1. Region convexity proves this is a
faithful contraction for markers at value phi_h, even though it is NOT
a representation of arbitrary weighted pair minima or witness paths.

For a live queried Original group u->b, h=idom_D(b). The input arc
forces h to dominate u. Its projected path is from R_h if u=h, otherwise
O_a (a=child_D(h,u)), to I_b. The old-value points on the actual free
path are exactly the R_h/I_c markers on this contracted path. Old
potential feasibility says no proper point has value below phi_h.
While b is ungrounded, I_b is unmarked; the endpoint exclusion is exact.
Thus there is an old-tight grounded proper point IFF the projected path
contains a marked node. A physical OUT(h) marks R_h in its own family;
an IN(c) marks I_c in its parent's family. Its O_c copy is never marked
in the parent family: its value there is too high. SOURCE is handled
by the baseline root edge. These are all existing native ground events.

## Insert-only markers: O(1) query, O(N log N) total cuts

In a fixed forest remove vertices as they are marked. Label every
unmarked connected component; keep its rootmost vertex r. If its root
has a parent, that parent is marked. For two originally connected
unmarked endpoints, equal component labels mean no path marker. If
labels differ, choose the component whose root has greater static depth
and return that root's marked parent. It lies on the queried path: the
other endpoint cannot be below that root without its own unmarked
component having a still deeper root (or sharing this component).
Marked endpoints are returned directly. No LCA or ancestor walk is
needed in a query. Each query reads O(1) fields.

Deleting a marker splits its old component. Enumerate all surviving
parts except a largest-weight one in round-robin lockstep, then relabel
only the completed parts. One task examines one adjacency entry, enters
a vertex or exits it. Fixed weight mu(v)=original_degree(v)+2 counts
EXACTLY a full walk's tasks. Using vertex counts alone would fail on
high-degree hubs; the implementation does not do that.

An unfinished retained part has weight at least every completed part's
weight minus one. The deleted vertex has weight at least two. Hence
each completed part has weight strictly less than half the old component
weight. A vertex can be relabeled at most log2(initial total weight)
times. Summing its fixed weight gives O(N log N) relabel/walk tasks.
The retained part's partial walk has at most the completed mass plus one
tasks; all mark-adjacency scans total at most twice the forest edges.
Only O(N) live fields and simultaneous scratch are needed. Top roots
are immediate child neighbors of the cut vertex, except the upward part
which keeps the old top. No scan of the retained largest part is hidden.

## Native anchor-cache maintenance: O(mn log n), linear space

Cache (idom_D(b),child_D(idom_D(b),u)) once per initial ordered-pair
group u->b. Initialize from the previous native answer with one
linear-space Euler/heavy-path index: O(G log(n+1)) time, O(G+n) space.
At each update build the family forest by querying only n_r primary
parents, in O(n log(n+1)) time. There is NO per-deletion all-group rebuild.

AFTER the native answer fixes D_new, flag the union of OLD D subtrees
whose root has changed immediate dominator, or disappeared. A changed
live root v has a NEW proper dominator p. It is new for EVERY surviving
old descendant u of v: if p dominated u before, the old dominator chain
would put p above v (contradicting p being new at v) or below v
(giving a domination cycle when p later dominates v). Thus every flagged
surviving endpoint gains a new proper dominator. Each endpoint is
flagged at most n times, then can die only once.

An O(n) propagation over the old tree finds the union without double
visits. Only groups incident to flagged endpoints are refreshed, with
one stamp to deduplicate the two ends. Sum INITIAL degrees: there are
at most 2G(n+1) incidence inspections and O(Gn) cache rewrites. Each
child lookup costs O(log(n+1)); a last group deletion clears its slot
once. If neither endpoint's ancestor chain changes, its cached anchor
cannot change. Terminal endpoints never revive under pure deletion.
All maps, indices, live/scratch fields and catalogs total O(m+n).

No current D is read before its native answer, no diff oracle feeds
repair, and no implicit semantic edit is assumed efficiently reported.
The refresh uses the explicit new D map which the algorithm already
returns. A queried group ID comes directly from its catalog token or
selected driver, not an endpoint-pair dictionary or quadratic table.

## Preserve every native decision; remove the failed-query logarithm

Keep the baseline link-cut minimum structure. Grounding its O(n) points
still costs O(n log(n+1)) per deletion. On a forward query, first use the
contracted marker gate. If it reports no old-tight point, return failure
without a link-cut query; the caller only tests equality with the old
head value. If it reports one, invoke the original minimum query to
recover its EXACT old numeric/point tie.

Every successful query immediately grounds its previously ungrounded
head. There are at most n per deletion. Hence all remaining link-cut
queries cost O(n log(n+1)) per deletion. Failed queries cost O(1).
True results have the same selected tuple as the baseline; false results
take the same branch. Induction preserves every ground event, descriptor,
certificate, root/interior order and actual star input. This is a
policy-preserving implementation, not a new favorable repair ordering.

dom_family_query_gate.py implements the gate and refresh. Its temporary
backend binding is an explicit single-threaded prototype adapter; frozen
source files are not edited. Field labels have bounded node IDs and can
be direct arrays. The adapter supplies no checker or changed set.

## Complete SPLIT bill -- packet compilation is not free

After the existing independently paid head/tail classes, split actual
residual R into Q (root/interior/retry search inputs) and P (unresolved
packet inputs). The latter are read into a native static-wave packet;
that compiler can still cost O(P log(n+1)). The gate does NOT remove it.
All sparse O(n)-token compilations, queries/marks, refresh, ES and paid
input classes total O((m+n+mn) log(n+1)). The complete new theorem is

    T=O((m+n+mn+P) log(n+1)+Q), total space O(m+n).

The initial-chain theorem can independently remove its portions from
P and Q, leaving P_other,Q_other with the same displayed bill. The
general sufficient target is now P_other=O(mn) AND
Q_other=O(mn log(n+1)). Neither is proved. A constant-capacity global
Hall theorem for all R_other is still sufficient but stronger than
needed for the first headline. No O(mn) conversion follows automatically.

## One exact weighted global proof obligation

Let L=ceil(log2(n+1)). Collapse the four passes of each genuine pair
(tested g=(u,b),deleted d=(x,y)). Call it HEAVY if any remaining packet
input uses the pair; otherwise LIGHT. Its whole cost is at most O(L)
or O(1) respectively, including repeated ordinary passes of a heavy pair.
The initial allowable credits are (g,x),(g,y),(d,u),(d,b), still shared.

For arbitrary S_a subset V, let I_P(S),I_Q(S) be heavy/light pairs whose
FOUR allowable credits all lie in {(a,v):v in S_a}. The sufficient
aggregate lifetime hypothesis is an absolute C with

    L |I_P(S)| + |I_Q(S)| <= C L sum_a |S_a|, for EVERY S.

Proof of sufficiency: give each initial credit CL unit tickets, each
heavy incidence L identical demands, each light incidence one. Each
demand has the same four choices. For a demand subset take its credit
neighborhood; the display pays all demands internal to it, so ordinary
capacitated Hall matches them. Total cost is O(GnL), in the proof only.
The converse is necessary for this matching route, not for all possible
algorithms. This weighted LEGAL-wave inequality remains OPEN. A light
capacity growing like log n would no longer refute our first target.

## Legal dense flat packets rule out a per-update shortcut

The late-chain guard has root branches 1,2, k>=4 chain points C0..C_{k-1},
H early fan heads, target Y, T mandatory Y tails Z and right backup W.
Initially Y's primary parent is 2; all C/fan heads have primary parent 1.
Use Y->Ci before the later W->C_{k-1}; root branch 2's primary Y subtree
also precedes W. Add reverse chain C_{i+1}->Ci, C0->Y, and every forward
Ci->Cj (i<j). Only delete 2->Y; 1->Y is the same-level new parent.

All D/overlap/ES values are flat: the protected right route through W,
the reverse chain and Y is independent of the direct left routes. The
initial selected zero drivers are Y->Ci, so W->C_{k-1} is not in C.
All these driver paths lose ROOT-OUT when Y folds left. The sparse
genuine Y seed does not contain W->C_{k-1}. Root order finds the late
C_{k-1} source, interior order advances one reverse-chain step, retry
advances one more. Forward dense arcs cannot advance to a smaller point.
The target union has not seen C0 when k>=4. Thus C0..C_{k-4} remain
ungrounded and are compiled by the packet.

Each such head has one reverse-chain input, plus its lower-index forward
inputs. These are actual P_other: the genuine head Y did not dominate
their tails initially, and no label/ES/terminal/PRIMARY class pays them.
Exactly

    P_other=(k-2)(k-3)/2,
    P=TH+(k-3)+(k-2)(k-3)/2.

The TH fan inputs and k-3 Y-tail inputs are in the already proved initial
chain class. Sizes are n=k+H+T+5 and
m=3k+T+(T+1)H+6+k(k-1)/2. Thus even P_other can be Theta(m) at ONE flat
update. It cannot be priced by O(n) per update or true rises alone.
This word still admits a UNIT global charge (g,2), each group once;
it is NOT a general bound refutation or a problem lower bound.

dom_family_query_gate_audit.py fixes answers before full D/certificate/
catalog/cache checks. It compares the entire baseline state at EVERY
prefix, exercises standalone tree cuts against direct paths, and records
the dense-packet boundary. Tests are not the weighted Hall proof.
