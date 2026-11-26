# Order-and-counters certificate: proofs and status

2026-11-23, revised 2026-11-24. A separate route from the frozen
ES-tree/overlap-label producer.
Nothing here closes either general headline. Sections 2-5 are proofs, and
so are Lemma 2a, Theorem 6, Lemma 6a, Theorem 7 and Lemmas 8 to 12; the
cost bound of section 6 is NOT proved, and for general graphs it is the
space question left open in the literature (section 6, "Position in the
literature"); section 7 is evidence up to k = 128 on one piece. Prototypes:
`verify/dom_order_counts.py`, `verify/dom_order_scale.py` and
`verify/dom_loop_forest.py` (Lemma 12).

## 1. Model and budgets

A *piece* is a root R with a set C of k vertices whose immediate dominator
is R (the children of one dominator-tree node, with each child standing
for its whole subtree). Its edges are R->v ("v is direct") and u->v with
u,v in C. Multiplicities do not matter below.

The piece is *flat* when no vertex of C is dominated by another vertex of
C, i.e. every v is reachable from R avoiding any single w != v.

A linear order x_1,...,x_k of C is *valid* when every vertex is direct or
has an in-neighbour earlier in the order, and is direct or has an
in-neighbour later in the order. This is a low-high order of the piece.

Free budgets, all immediate, n = vertices and m = initial edges of the
whole graph: O(n) work on each deletion; about n full O(m) rebuilds;
deg(v) work each time the dominator depth of v rises (at most n times).

With two counters per vertex (in-edges from earlier / later siblings) a
deletion that leaves both counters of its head positive, or the head
direct, costs O(1) and changes nothing. The only event with no payer is a
vertex losing its last earlier or last later supporter while the piece
stays flat. Everything below concerns that event.

## 2. Valid orders are chains of two-sided reachable sets

X subset of C is *root-connected* (RC) when every v in X is reachable from R
by a path whose other vertices lie in X. Let tau(X) be the set of vertices
of X reachable from R inside X.

(F1) tau(X) is RC and contains every RC subset of X.
(F2) X subset of Y implies tau(X) subset of tau(Y).
(F3) Deleting edges can only shrink tau(X) for a fixed X.

**Lemma 1.** An order is valid iff every prefix P_i = {x_1..x_i} and every
suffix Q_i = {x_{i+1}..x_k} is RC. Each half holds separately: "direct or
an earlier in-neighbour, for all v" iff all prefixes are RC, and likewise
for later in-neighbours and suffixes.

*Proof.* If x_i is direct or has an in-neighbour in P_{i-1}, and P_{i-1} is
RC, then P_i is RC; induct. Conversely if P_i is RC, a path to x_i inside
P_i ends with an edge from R or from P_{i-1}. Suffixes are symmetric. QED

**Lemma 2.** A piece with a valid order is flat.

*Proof.* Let v = x_i and w != v. If w is later than v, P_i is RC and omits
w. If w is earlier, Q_{i-1} is RC, contains v and omits w. QED

The converse (a flat piece has a valid order) is the existence of low-high
orders, Georgiadis and Tarjan, "Dominator tree certification and divergent
spanning trees", ACM Trans. Algorithms 12(1), 2015 (reference and the
statement "every flow graph has a low-high order, computable in linear
time" taken from the ESA 2019 paper cited in section 6; the article itself
was not opened).
Theorem 7 in section 6 proves it again from Menger's theorem alone, so
nothing here depends on the citation.

**Lemma 2a (ends).** Let the piece be flat, k >= 2, and let F be the
family of sets S with S and C\S both RC. Call v an *end candidate* when
{v} is in F, i.e. v is direct and C\{v} is RC.

1. The first and the last vertex of every valid order are end candidates.
2. For distinct end candidates a, b some valid order starts with a and
   ends with b.
3. Deleting edges never creates an end candidate.

*Proof.* (1) P_1 and Q_1 are RC, and so are Q_{k-1} and P_{k-1}. (2) Lemma
3 below with A = {a}, B = C\{b}. (3) F3. QED

So the two ends can be held fixed until one of them stops being a
candidate. By (3) that retires a vertex for good, and two candidates
always remain, so it happens at most k-2 times while the vertex set of
the piece is unchanged; a full rebuild each time costs O(m*k) in total.
With the ends fixed, the orders "a first, b last" form a nested family
under deletions, and for every vertex the least position beta(v) and the
least distance from the top theta(v) over these orders never decrease and
are at most k. Correction: I wrote here that fixing the ends removes the
reversal symmetry. It does so only for the ends themselves. When a and b
have no out-edges, as in the flip example of section 6, everything
between them can still be reversed and no pair of other vertices is
forced.

## 3. Refinement

**Lemma 3.** Let the piece be flat and A subset of B with A, B, C\A, C\B
all RC. Then D = B\A has an order d_1..d_t such that every A+{d_1..d_i}
and every (C\B)+{d_{i+1}..d_t} is RC.

*Proof.* Build a piece G* with root R*, vertices D+{L,H}, edges R*->L,
R*->H, L->w when w in D is direct or has an in-neighbour in A, H->w when w
is direct or has an in-neighbour in C\B, and all original edges inside D.

G* is flat. L and H are direct. Take w in D and x != w.
- x = H: B = A+D is RC, so some path R..w stays in B. Its last vertex
  outside D is R or lies in A, so the next vertex w' has L->w', and the
  rest stays in D. This is a path in G* avoiding H.
- x = L: symmetric, using C\A = D+(C\B).
- x in D: by flatness some path R..w avoids x. Cut it after its last
  vertex outside D; the next vertex has an edge from L or from H (both if
  that last vertex is R), and the rest stays in D\{x}.

So G* has a valid order. Its first vertex has no earlier in-neighbour and
its last no later one, so both are direct in G*, i.e. they are L and H.
Reversal preserves validity, so take L first and H last: L,d_1..d_t,H.
Each d_i then has an earlier in-neighbour in {L,d_1..d_{i-1}}, which by
induction makes A+{d_1..d_i} RC, and symmetrically above. QED

Read contrapositively: if A, B, C\A, C\B are RC and D has no such order,
the piece is not flat. That is how the rule below detects a dominator
change.

## 4. The delay rule

**Theorem 4.** Let x_1..x_k be valid for a piece G. Let G' arise by
deleting edges, with G' flat and every vertex still direct or having a
later in-neighbour in G' (the "high side" is intact). Put S_i = tau'(P_i),
reachability taken in G'. Then

1. S_0 = {} subset S_1 subset ... subset S_k = C;
2. every S_i is RC in G';
3. every C\S_i is RC in G';
4. S_i \ S_{i-1} is empty or contains x_i, and any other member of it is a
   vertex x_l with l < i (a *delayed* vertex).

Hence, by Lemma 3 applied to each nonempty step, G' has a valid order in
which the non-delayed vertices keep their relative order, each delayed
vertex moves later, and x_i is the first vertex of its step.

*Proof.* (1),(2) are F1, F2, and S_k = C because G' is flat. (4): if x_i is
not in S_i then S_i is an RC subset of P_{i-1}, so S_i = S_{i-1}.

(3): C\S_i = Q_i + D_i with D_i = P_i\S_i. Q_i is RC by Lemma 1 (high
side). Take d in D_i and follow later in-neighbours d = h_0, h_1, ... as
long as the current vertex is in P_i and not direct; positions increase,
so this stops. It cannot stop at a direct vertex of P_i, since then
R,h_j,...,h_0 would lie in P_i and d would be in S_i. So it stops at some
h_j in Q_i with h_0..h_{j-1} in P_i. None of those is in S_i, since from a
vertex of S_i the chain would reach d inside P_i. So h_j,...,h_0 lies in
Q_i+D_i and h_j is reachable inside Q_i.

Last claim: a delayed vertex of a step has no in-neighbour in S_{i-1} and
is not direct (else it would already be in S_{i-1}), so Lemma 3's first
vertex is x_i. QED

**Corollary 5 (one deletion).** Delete one edge from a flat piece with a
valid order, G' flat. Either the order is still valid, or exactly one
vertex y = x_j is violated, on exactly one side. For a low loss let r be
least with y in S_r. Then S_i = P_i for i < j and for i >= r, and every
delayed vertex joins at step r. With D the delayed set (y in D),
N = {x_{j+1}..x_{r-1}} \ D and c = x_r, the new order is

    x_1..x_{j-1},  N (old order),  c,  D (an order from Lemma 3),  x_{r+1}..x_k.

*Proof.* One deleted edge removes one supporter of one vertex y. If it was
an in-edge from an earlier (later) vertex, only the low (high) side of y
can fail. If it was the direct edge, y fails on each side where it has no
in-neighbour; it cannot fail on both, since then y would have no in-edge
at all and G' would not be flat. Any old path R..d inside P_{pos(d)} that is broken passes through y
after the deleted edge, so its tail y..d survives inside P_r; once y is
reachable inside P_r so is d. QED

A high loss is the same statement for the reversed order.

## 5. The two-sided rule

**Pull-down.** For a low loss at y = x_j let c be an in-neighbour of y
later than y that is direct or has an in-neighbour in P_{j-1}. Move c to
just before y. Every prefix is now RC: c by assumption, y through c, and
every other vertex through the earlier in-neighbour it had before, which
is still earlier. So the low side is intact and Theorem 4, mirrored,
repairs the high side.

`canon2` in the prototype takes the cheapest of the delay order and all
pull-down orders, where the cost of an order is the least total degree of
vertices that must be moved to reach it from the old order. For the delay
order that cost is at most deg(D), and at most deg(N)+deg(c) when D can
keep its old internal order: the lighter of the two groups that pass each
other.

**The delay rule alone is far from optimal.** Family `twoblock`: two
drivers with interleaved supporters on a rigid ladder, each with heavy
followers tethered between the driver and the top. The delay rule
re-inserts followers directly above the entry c, so the two blocks
leapfrog and one heavy block moves on every repair, linearly many times
in the ladder length. The exact optimum and `canon2` move one light rung.
Correction to an earlier reading: this family does NOT put the delay rule
above m*k. Each heavy pass uses up one in-edge of a driver, a driver has
at most k of them, so the total is at most k times the block weight. It
shows a large constant-factor loss, not a refutation of the bound.

**Polynomial form (`canon2p`, in `verify/dom_order_scale.py`).** The
internal order of a delayed batch needs no search. Let A be the set placed
so far (everything below the batch, then the batch vertices already
placed) and B the set after the whole batch. Both are two-sided
root-connected, so Lemma 3 gives an order of B\A; its first vertex v has a
supporter in A and leaves C\(A+v) root-connected. So the greedy step
"take the earliest vertex in old order that has a supporter placed and
whose removal keeps the unplaced rest root-connected" never gets stuck,
and it reproduces the old relative order whenever that order is valid.
Flatness after deleting (x,y) is tested at y only (locality), on the
vertices of one root path to y. In all runs up to k=128 the greedy step
never failed, and the rule matches backtracking `canon2` statistically
(cost over m*k 0.22/0.29/0.29 against 0.21/0.27/0.31 at k=8/10/12, p=0.5,
12 seeds each).

## 6. Cost: what is and is not known

Not proved: that any rule has total cost O(mn), or O(mn log n).

A sufficient condition. In a delay repair call y the trigger, c the entry,
D\{y} the followers and N the bystanders. Apart from any reordering inside
D, the cost is a minimum cut
between D and N+{c} in the bipartite graph of inverted pairs, so by
duality it equals a flow on inverted pairs with at most deg(u) through u.
Flow through y and through c is at most deg(y)+deg(c) = O(n), which the
per-deletion budget pays. The rest runs on (follower, bystander) pairs
with at most min(deg(d),deg(n)) on a pair. Summing min(deg(u),deg(v)) over
all pairs gives at most 2mk. So O(mn) total would follow if each pair is
charged a bounded number of times in the (follower, bystander) role, with
the analogous statement for pull-down. Under the delay rule alone pairs
are charged many times (twoblock), so this condition fails there even
though the total stays within m*k on that family. Whether `canon2`
satisfies it is open.

**A monotone label does not pay.** Policy `late` moves vertices only
later: the delay rule for a low loss; for a high loss, move an earlier
in-neighbour c of y that has a supporter after y to just after y (the high
side is then intact) and apply the delay rule. Give each vertex the label
"largest initial position among the vertices at or before it". Under
later-only repairs the label never decreases and is at most k, so it pays
for every move that raises it. Measured, it pays for a minority: at k=18,
151 moves raised a label and 1111 did not, cost over m*k grew from 0.37
(k=6) to 2.17 (k=18), and one vertex moved 48 times. Ties in the label
swallow the order. So no single-direction rule with this label gives
O(mn); the lighter-side choice is doing real work.

**The quantity a pair argument needs.** Call a swap of two vertices
*essential* when neither is the violated vertex nor the entry. If q_i is
the degree-weighted mass of essential swaps in repair i, the cost beyond
deg(y)+deg(c) is at most 2*sqrt(q_i) (cut the old order where half the
cost lies below; the two halves give at least cost^2/4 of swapped mass).
By Cauchy-Schwarz the total is at most 2*sqrt(T * sum q_i) over T repairs.
With T <= m this is O(m^1.5), hence O(mn), whenever the total essential
swapped mass is O(m^2); a bounded number of essential swaps per pair is
enough. Measured under `canon2`: about one repair in ten has any essential
swap against the greedy adversary and no pair exceeded 3 (k <= 13). A beam
adversary aimed at this quantity reached 6 for one pair and about 0.7
essential swaps per deletion at k=12, so "O(1) per pair" is not safe to
assume; the total is what must be bounded. At scale it is plainly false:
on sparse pieces (p=0.08) the most-swapped pair made 8/15/19/25 essential
swaps at k=32/64/96/128, about k/5. No argument that bounds swaps per pair
by a constant can work. What stays bounded in the same runs is the number
of moves of one vertex and the number of flips of one edge, both at most
about k (section 7).

**What the worst traced sequence looks like.** In the beam run with 6
essential swaps of one pair (k=12, m=95), the pair are mutual
in-neighbours, and every one of the six swaps is collateral in a cascade
of 2-5 vertices triggered at a third vertex. None is a swap of two large
groups.

**A dichotomy that every hand-built attack ran into (an idea, not a
lemma).** To make one deletion expensive under the two-sided rule both
options must be heavy: the dependents of y (heavy) must pass heavy
bystanders, and no entry may be cheap to pull down.
- If an entry c has a supporter below y, pulling c down costs deg(c) plus
  the vertices that need c above them. So c must be rooted, through its
  low supporters, in a heavy block B inside the window.
- But then, after y's block passes B and c, y is supported by c, c by B:
  y's block now depends on B's driver. The two blocks have merged into one
  dependency chain and move together afterwards. They cannot leapfrog
  again until some vertex gains an independent supporter, which costs the
  adversary an in-edge of a vertex in the chain.
- Rides are also not free for a follower with many in-edges: every vertex
  it rides past that is one of its in-neighbours becomes an independent
  supporter and ends its dependence, unless that edge is deleted first.
So the candidate potential is over the forest of low (and high)
dependencies: a heavy repair is a link of two heavy trees, charged to the
lighter one. Whether links can be undone cheaply enough to repeat is the
open point; if they cannot, a weighted small-to-large argument should give
O(mn log n).

Status after the scaling runs: on sparse pieces one pair re-swaps about
k/5 times, so dependencies are undone routinely and the forest potential
in this simple "trees only merge" form is not supported. The runs contain
no heavy repair at all, so they neither confirm nor refute the dichotomy
for heavy blocks.

Correction to an earlier remark here. I wrote that a pair forced into one
relative order never flips again. That is true and empty: the reverse of a
valid order is valid, so no pair is ever forced. The exact tables below
confirm it (0 forced pairs at every step of every run, including runs that
end with only an order and its reverse left). A permanent relation has to
be reversal-invariant, for instance "u is never between r and v".

**Offline, nothing has to move.** Deleting an edge only removes valid
orders (Lemma 1: sets stop being root-connected, none start). So while the
piece stays flat, an order valid for the last graph is valid for every
earlier one, and an algorithm that knew the future would never move a
vertex. The whole cost is the price of not knowing which orders survive:
this is chasing a nested family of sets, with offline optimum zero.

**Nearest-point repairs never come back.** Let the repair at step s be a
minimum-cost one, of cost c_s, with weights as at step s. Every later
order is valid for the graph right after step s, so it is at distance at
least c_s from the order before step s. (Checked: the smallest ratio of
later distance to c_s was 1.0 in all 8 exact-policy runs at k=10,12; under
`canon2p`, which is not always a minimum, it was 0.83 once.) This is true
but not enough: b equal blocks have b! arrangements that are pairwise far
apart, so separation alone allows far more than k heavy repairs.

**Counting valid orders.** For small k the family F of two-sided
root-connected sets can be tabulated; valid orders are its maximal chains
(Lemma 1), and v can precede u in some valid order iff some set of F
contains v and not u (Lemma 3). Every set of F was on a chain in every
table built, an independent check of Lemma 3. Two findings.
- Against the greedy adversary a dense piece becomes rigid fast: at k=10
  the count fell from 2^15.7 to 2 (one order and its reverse) after 12
  repairs, with 44 of 56 edges still present; the remaining 26 deletions
  killed no order. All of the loss happened at repair steps.
- Scale and scope (a correction). I wrote here that log of the count is
  not a potential, from this example: a chain D with head y, a chain N
  above it and a longer chain M above N, y fed from below D, from the top
  of N and from above; deleting y's lowest in-edge moves min(|D|,|N|)
  vertices and few valid orders die. Two things were off. The exchange
  rate: by Theorem 6 below one unit of ln(count) is worth one rebuild,
  i.e. up to k moved vertices or m weight, not one move. And the scope:
  what the example defeats is charging each nearest repair to the loss of
  its own step. The count as a budget is sound for a rule that sits at a
  typical order (Theorem 6). Exact numbers at the right rate
  (`--mode examples`, "three chains", |D| = |N| = 3, ends fixed): 3
  vertices must move, and k times the ln lost is 7.1, 3.1, 2.4 for
  |M| = 2, 6, 8. It falls below the cost as M grows.
- A cleaner instance of the same failure, "atypical": three bidirected
  chains X, N, D between a direct bottom a and a direct top b,
  |N| = |D| = 3; the head of D is fed by the top of X, the top of N and
  its chain successor; current order a, X, D, N, b. Deleting the edge
  from the top of X forces N below D, 3 vertices must move, and ln(count)
  drops by 0.97, 0.14, 0.064 for |X| = 2, 6, 8 (k = 10, 14, 16): k times
  the loss is 9.7, 1.9, 1.0. In both examples the current order was
  valid but sat where few valid orders are.

**What needs no argument.** A repair has one violated vertex y and, in
`canon2`, at most one entry c. Their moves cost at most 4k per deletion.
The open quantity is the weight of the other movers (riders when the
dependents move, bystanders when the passed block moves). Call it E-cost.

**An unweighted core.** Pad a piece H on b vertices with b new direct
vertices and an edge from every vertex of H to every new one. Validity
inside H is unchanged, the new vertices never matter, every H-vertex now
weighs at least b, and m*k is at most about 4b^3. So a weighted O(m*k)
bound for all pieces forces: on every b-vertex piece the total number of
vertex moves is O(b^2), however few edges it has. This is necessary, and
it is the cleanest statement to attack or refute. Sufficient for the
weighted bound: sum over v of deg(v) times the moves of v is O(m*k); in
particular it suffices that every vertex moves O(k) times. Moves per
deletion are NOT bounded: at average in-degree 3 they were 1.7/3.8/6.1 at
k=32/64/128, while total moves stayed near 0.08 k^2.

**A cheaper cost model, if adjacency can be read by position.** When d
jumps over a block, the counters that change belong to edges between d and
the block. With O(1) edge lookup a mover costs min(deg(d), vertices
passed). Counting only flipped edges (both ends change relative order),
the total is at most the degree-weighted cost, and the bound would follow
from "every edge flips O(k) times" plus O(k) movers per deletion. Measured
flips of one edge were at most 0.88 k. No data structure for this is
specified, and keeping adjacency sorted by position costs deg per move
again, so this is an accounting option, not yet an algorithm.

**One side alone is the Even-Shiloach order.** Suppose the high side can
never fail, for instance because a vertex that stays direct has an edge to
every other vertex. Then only the low half of Lemma 1 matters. Put that
vertex last and order the others by BFS depth from R inside the piece,
ties in any fixed way. Every vertex has an in-neighbour one level down or
is direct, so the order is low-valid.
Depths only grow under deletions and are at most k, and a vertex moves only
when its depth grows: at most k moves per vertex, O(m*k) weight in total.
That is the classical decremental BFS bound. Two things to take from it.
The order that achieves it is canonical, not a nearest repair. And the
label that pays is intrinsic to the graph (the size of the smallest RC set
containing v), unlike the order-inherited label of policy `late`. The open
problem is exactly the interaction of the two sides.

**Theorem 6 (a uniformly random order).** Keep sigma uniformly distributed
over the set V of valid orders of the current piece: after a deletion keep
sigma if it is still valid, otherwise draw a fresh uniform valid order. If
the deletions do not depend on sigma, the expected number of redraws
between two graphs of a flat era is at most ln(|V_before| / |V_after|),
hence at most ln(k!) < k ln k in the whole era.

*Proof.* By induction sigma is uniform on V_t before step t, whether it
was kept or redrawn. It is redrawn with probability 1 - |V_{t+1}|/|V_t|,
which is at most ln(|V_t|/|V_{t+1}|). Sum over t. QED

A redraw is at most one rebuild: k-1 moved vertices, O(m) weight. So the
expected totals are k^2 ln k moves and O(m k log k) weight. The same proof
works for any fixed distribution pi on permutations restricted to the
valid ones, with ln(1/pi(V_after)) as the bound. What this is and is not:
- It is not an algorithm. It needs an exact sample from the valid orders
  of a flat piece within the rebuild budget, and I know none.
- Independence costs nothing in the intended use: the answers of the
  structure (the dominator tree) are a function of the graph, so a caller
  who sees only answers, and not running times, learns nothing about
  sigma. The assumption is needed, though. Measured (`--mode resample`,
  k = 8, 10, 12, 4 pieces each, 300 runs over one fixed random deletion
  sequence): mean redraws
  2.5 to 5.9 against ln ratios 5.1 to 10.7, never above. An adversary that
  watches sigma and always deletes one of its critical edges forced 5 to
  24 redraws against ln ratios 5.5 to 13.3, above the bound in 10 of 12
  runs, by up to 2.2 times.
- It says where the cost is. No deletion sequence fixed in advance forces
  more than k ln k rebuild-sized repairs on this rule, so any family that
  beats m k log k has to use the current order against the algorithm. And
  a rule that follows the nearest repair can sit where few valid orders
  are (the two examples above), which this rule does not.

**Lemma 6a (any sampler).** Let a sampler return a random valid order for
every flat piece, with fresh randomness at each call, and let sigma be
redrawn only when a deletion kills it. Fix the deletion sequence
G_0, ..., G_T in advance and let kappa(s, t) be the probability that an
order drawn for G_s is not valid for G_t. If the times 0..T are cut into B
intervals with kappa(s, t) <= 1/2 whenever s < t lie in one interval, the
expected number of redraws is less than 3B.

*Proof.* The order alive when an interval begins is redrawn at most once
in it. Every order drawn inside the interval survives to its end with
probability at least 1/2, independently of the earlier draws, so the
further redraws inside it have mean at most 1. The step from one interval
to the next adds at most one. QED

So if kappa(s, t) <= C ln(N(G_s)/N(G_t)) for some size N >= 1 that never
grows under deletions, cutting whenever ln N has dropped by 1/(2C) gives
at most 2C ln N(G_0) + 1 intervals, hence O(C ln N(G_0)) redraws. Theorem
6 is C = 1 with N the number of valid orders. What the lemma adds: the
sampler need not be uniform, nor consistent from one graph to the next. It
is enough that an order it draws is unlikely to be killed by deletions
that remove little of some budget N with ln N(G_0) = O(k polylog k). No
sampler that runs within one rebuild is known to have this property.

Kill rates of three samplers that can at least be computed (`--mode
redraw`, random pieces, p = 0.5, 3 pieces, 12 runs each). Entries: mean
redraws over k ln k at k = 12, 16, 24, 32.

| fixed sequence | harmonic order, random weights | same, weights falling steeply with a random rank | lexicographically first, random keys |
|---|---|---|---|
| random deletions | 0.19, 0.23, 0.23, 0.23 | 0.18, 0.24, 0.26, 0.25 | 0.20, 0.25, 0.31, 0.31 |
| a random head loses its lowest in-edge | 0.19, 0.25, 0.26, 0.26 | 0.18, 0.26, 0.28, 0.27 | 0.20, 0.25, 0.27, 0.26 |
| the greedy adversary's sequence against `canon2p` | 0.27, 0.33, 0.44, 0.59 | 0.25, 0.29, 0.39, 0.45 | 0.22, 0.31, 0.38, 0.41 |

The uniform sampler gave 0.18 to 0.21 at k = 8, 10, 12 on random
deletions, the same as the others there. A redraw moved 0.5 to 0.7 k
vertices. On sequences that ignore the order all three behave like the
uniform one, about k ln k / 4 redraws; on the third sequence the ratio is
still rising at k = 32. None of the three runs within budget (a linear
solve, or k flat tests), so this measures kill rates, not an algorithm.

**Oriented depths do not pay per step.** With the ends fixed (Lemma 2a),
sum over v of deg(v) (beta(v) + theta(v)) is monotone with range 2mk, the
right size. It cannot be charged repair by repair. `--mode examples`,
"flip": direct vertices a, b (the ends), x, u_1, c, t; a head y with
in-edges from x, c, t; riders d_1..d_r, d_1 fed by y and t, d_j by d_{j-1}
and t; followers u_2..u_s, u_i fed by u_{i-1} and c. Order a, x, y,
d_1..d_r, u_1..u_s, c, t, b. Delete x->y. Now y must lie between c and t,
and from this order that takes y and its riders above c, or c below y
with the followers turned round. Exact tables for r = s = 3 and 4 (k = 12,
14): no beta or theta changes for any vertex, 3 resp. 4 vertices must
move, and ln(count) drops by 0.39 resp. 0.34. So here the count pays and
the depths do not; in the atypical example it is the reverse (the depth
sum rises by 9 for 3 moves). Sorting by beta alone is not a valid order
either: in the flip example the free direct vertices c and t get beta = 2
and land below y, which is left without a later in-neighbour.

On random pieces neither potential is refuted as an amortised payer
(`--mode exact --unit`, k = 8, 10, 12, 4 seeds, greedy adversary): total
moves over the increase of the depth sum (symmetric version: least
distance to the nearer end, ends not fixed) were 1.1 to 1.6 for the exact
rule and 1.5 to 3.1 for `canon2p`; total moves over k times the ln lost
were 0.15 to 0.30 for both. That is consistent with either paying a
constant fraction and proves nothing.

**No count-and-depth potential pays per step.** The flip example without
its two isolated ends, r = s = 2, ..., 6 (`--mode examples`): r vertices
must move, the depth sum does not change, and k times the ln lost is
3.57, 3.94, 4.12, 4.23, 4.31 (4.37 at r = s = 7, k = 18, scratch run).
The share of valid orders that die falls like 2.2/r. So
A k ln(count) + B (depth sum) + C cannot be charged repair by repair for
any constants: the cost of this repair grows with r while what the two
potentials offer stays bounded. Theorem 6 is not contradicted: a uniform
order sits in the dying share with probability about 2.2/r and then pays
r. The example shows where a deterministic rule must not sit. In the same
piece the order a, x, u_1..u_s, c, y, d_1..d_r, t, b is valid, and from
it every single deletion that keeps the piece flat needs at most one
vertex to move (checked exactly for r = s = 3, 4), against r from the
given order. The difference: y, whose riders are tethered above it, sits
above all its in-neighbours but one, and c, whose followers are tethered
below it, sits below y. A vertex with riders above it is safe high among
its in-neighbours, one with followers below it is safe low. This is a
lead for question (b) of section 8, not a rule: the riders' own later
in-neighbours limit how high their head can go.

**A key computed from the graph cannot be sorted.** If every vertex had a
key that is a function of the graph alone, changes O(k) times during a
flat era and sorts to a valid order, each change would move one vertex
and O(m*k) would follow at once; the Even-Shiloach order is the
one-sided case, and beta and theta of Lemma 2a change at most k times
each. Tried (`--mode keys`): beta, beta - theta, (beta, -theta) in
lexicographic order, beta/(beta + theta). On random pieces at k = 7, 8,
at every step of a random deletion sequence and for three pairs of ends
each (595 tests), no valid order at all was non-decreasing in the key in
108, 22, 108 and 33 cases.
The reason is general. Take a vertex v whose only in-neighbours are u and
w, in a piece with an automorphism that exchanges u and w. Any key
computed from the graph gives u and w the same value, and v needs a value
strictly between theirs. So a canonical order needs a tie-break that is
not canonical, and inside a tied class the whole problem returns (the
batch order of Lemma 3).

**Theorem 7 (harmonic orders).** Give every edge u->v of a flat piece a
positive weight, every direct vertex d a positive weight and a boundary
value rho(d). Let lambda be the solution of: lambda(v) is the weighted
mean of lambda over the in-neighbours of v, together with rho(v) when v is
direct. For all parameters outside a proper algebraic set, every order
sorted by lambda is valid.

*Proof.* lambda(v) is the expected boundary value at which a backward
random walk from v (step to an in-neighbour, or leave at a direct vertex,
with probabilities proportional to the weights) leaves the piece. Every
vertex is reachable from R, so the walk leaves with probability 1, lambda
exists, is unique, and is a rational function of the parameters with
values between the least and the largest rho.

Let v be non-direct. If lambda is not constant on the in-neighbours of v,
then lambda(v), a mean with positive weights, lies strictly between two
of them, so v has an in-neighbour strictly earlier and one strictly later
in any order sorted by lambda. It remains to show that for some
in-neighbours u_1, u_2 the difference lambda(u_1) - lambda(u_2) is not
the zero function. The piece is flat and R->v is not an edge, so no single
vertex separates R from v, and Menger's theorem gives two R-v paths
sharing only R and v: R, d_1, ..., u_1, v and R, d_2, ..., u_2, v. Put
weight 1 on their edges and on the direct edges of d_1, d_2, weight eps
on everything else, and rho(d_1) != rho(d_2). Each path vertex has exactly
one in-edge of weight 1, so as eps -> 0 the walk from u_i follows its path
back and leaves at d_i with probability tending to 1: lambda(u_i) tends
to rho(d_i). The difference is therefore non-zero for small eps. QED

Checked in exact arithmetic on 934 flat pieces (k = 7, selftest) and at
every step of the runs below. Two consequences.
- Existence of valid orders for flat pieces follows from Menger's theorem;
  Lemma 3 needs existence only for its auxiliary piece.
- It is a canonical order, and it is a bad rule. Recomputing lambda after
  every deletion and re-sorting (`--mode harmonic`, random pieces, p =
  0.5), cost over m*k was 0.45, 0.48, 0.86, 1.43, 2.15 at k = 8, 12, 16,
  24, 32 against a greedy adversary over 12 sampled edges, and 0.22, 0.24,
  0.46, 0.76, 0.85 for random deletions; moves over k^2 rose from 0.31 to
  1.63, and one vertex moved up to 3.2 k times. Tied chains collapse
  geometrically onto their far anchor, and a small shift of a head slides
  its whole chain past every other chain tied to the same anchor. On the
  flip example it does avoid the heavy repair on average (1.4, 1.7, 3.4
  vertices moved at r = s = 3, 6, 10, over 40 parameter draws, where the
  nearest repair from the tight order moves min(r+1, s)), but not in the
  worst draw (4, 7, 11). Computing lambda also costs a linear solve per
  deletion.
  So: a proof of existence and one natural canonical rule ruled out.

**The lexicographically first order.** Fix a key for every vertex and
build an order from the bottom, each time appending the vertex of least
key that keeps the placed prefix in F (some vertex always does, by Lemma
3). This is a deterministic canonical order with the keep-unless-killed
behaviour of Theorem 6: a deletion that leaves it valid leaves it first,
and over time it only increases lexicographically. Measured (`--mode
lex`, random keys, random pieces, p = 0.5):
- Random deletions: it changed on about 1.3 k of the deletions (59, 74,
  128 changes at k = 48, 64, 96, out of 1057, 1918, 4358), fewer than the
  ln(k!) of Theorem 6; cost over m*k fell from 0.10 (k = 8..16) to 0.017
  (k = 96); moves over k^2 stayed between 0.06 and 0.13.
- Greedy adversary over 12 sampled edges: cost over m*k 0.33, 0.43, 0.66,
  0.57, 0.63, 0.42, 0.32 at k = 8, 12, 16, 24, 32, 48, 64; moves over k^2
  0.21 rising to 0.64 at k = 32, then 0.60, 0.58; one vertex moved up to
  1.6 k times. (The sample is a shrinking share of the edges as k grows,
  so the last two cells flatter the rule.)
- Growing both ends alternately (`--mode lex2`) was worse against the
  adversary: cost over m*k 0.87 and moves over k^2 0.85 at k = 32.
No bound is proved. In behaviour it is the delay rule with tie-breaking
by key: a vertex of small key sits right above its first in-neighbour and
moves, with its small-key dependents, when that edge goes. Building it
takes one flat test per candidate and position, far above one rebuild. It
is recorded as the one canonical rule tried that does not blow up.

A cheap imitation of the harmonic placement does not exist yet. The
obvious one (move the violated vertex to the middle of its in-neighbours,
then treat every vertex this strands the same way) is not a rule at all:
two vertices that support each other from below leapfrog for ever, since
each jumps just above the other and neither reaches the third supporter
both need. A correct version must place a vertex early enough for the
vertices that depend on it, which is the batch order of Theorem 4 again.
Tried and removed from the prototype.

**Fixed sequences are cheap; the cost is an adversary that watches.**
`--mode replay` runs a rule from a random valid order against a deletion
sequence fixed in advance. For `canon2p`, cost over m (not over m*k) at
k = 12, 16, 24, 32:
- random deletions: 0.74, 1.21, 1.09, 0.99;
- a random head losing its lowest in-edge: 0.77, 1.15, 1.03, 1.04;
- the sequence the greedy adversary had played against `canon2p` from
  another start: 1.87, 2.63, 4.43, 4.42.
About k of the deletions in a run break the order, and a repair moves 1.2
to 1.7 vertices. With `--sequence watch` the adversary deletes a random
critical edge of the current order at every step, and cost over m*k is
back at 0.27, 0.36, 0.41, 0.41. Two readings.
- The m*k of the two-sided rule is not produced by any sequence I can
  write down in advance; the adversary has to follow the order. For a
  deterministic rule that is no restriction, since the adversary can
  simulate it. It is exactly what separates the randomised statements
  (Theorem 6, Lemma 6a) from a deterministic one.
- Even the watching adversary gets only 1.16 to 1.22 moved vertices per
  repair. Almost all of the measured cost is the violated vertex and the
  entry, the O(k) per deletion that needs no argument. The open quantity
  is a small correction in every run made so far.

**Random re-attachment fails.** `--mode replay --policy attach`: a
violated vertex is put back into a uniformly random gap between its
in-neighbours, and so is every vertex this strands. The hope was that
dependents then sit at random places of their span and rarely have to
follow. They do not. Re-placing a vertex strands each of its own tight
dependents with probability about 1/2, and in the late, tight stage of a
run that branching does not die out: one repair re-placed up to 1552
vertices at k = 32 on a fixed sequence and 3522 against the watching
adversary, where moves over k^2 were about 2. The forced set of the delay
rule is the right set to move.

**Witness bookkeeping: out-degrees drop out.** Two counters per vertex
make a move cost the degree of the mover. Keep instead, for every
non-direct vertex, one earlier and one later in-neighbour (its witnesses),
and the order in an order-maintenance list. Then
- deleting an edge that is not a witness costs O(1);
- deleting a witness of y scans the in-edges of y, at most k;
- moving a vertex costs O(1) whatever its degree, because nobody counts
  its out-edges;
- a repair at y sweeps the vertices between y and the entry once, O(k),
  to see whose earlier witness moves, and scans the in-edges of a vertex
  only when one of its witnesses has ended up on the wrong side of it, or
  when it must be decided whether it moves.
So beyond O(k) per deletion the cost is the sum of the IN-degrees of the
scanned vertices, and O(m*k) would follow from: every vertex is scanned
O(k) times; or from O(m) scans in total, m the initial number of edges.
This is weaker than the degree-weighted statements above (a vertex with
two in-edges and many out-edges is free) and it is a counting statement.

Correction. I first wrote the target as "O(1) scans per deletion,
amortised". Per deletion made, that is false. Family "heads" (`--mode
examples`): h heads below a chain of r vertices which every head feeds,
each head with its own feeder below and its own entry above the chain.
Deleting the h feeder edges makes every head jump over the chain, and
each chain vertex then finds its lowest in-neighbour above it: r - 1
scans per deletion (7, 15, 31 at r = 8, 16, 32). Every one of these scans
uses up a different edge, so the total stays below m (0.21 to 0.39 of
m), and the scan cost over m*k was 0.04 to 0.06. The budget is the
initial edge count, not the number of deletions made.

Measured on the order evolution of `canon2p`, witnesses = the farthest
in-neighbour on each side at the last scan, one scan charged per vertex
whose witness changed sides and one per moved vertex other than the
violated one and the entry (k = 12, 16, 24, 32, 48, 64, 3 seeds):
- greedy adversary on degree cost: 0.80, 0.77, 0.86, 0.84, 0.72, 0.51
  witness scans per repair, other movers falling from 0.35 to 0.04 per
  repair; cost over m*k 0.10, 0.17, 0.18, 0.18, 0.17, 0.12;
- greedy adversary on the scans themselves (`--objective wit`): 0.84,
  1.44, 1.28, 1.03, 1.05, 1.01 scans per repair; cost over m*k 0.10, 0.22,
  0.27, 0.25, 0.28, 0.29.
About one scan per repair, flat up to k = 64. Against the initial edge
count and per vertex (adversary on scans, k = 12, 16, 24, 32, 48, 64,
96): scans over m 0.23, 0.53, 0.68, 0.66, 0.74, 0.74, 0.64; most scans of
one vertex over k 0.50, 0.94, 0.92, 0.81, 0.73, 0.73, 0.69; most
crossings of one witness edge 4, 6, 7, 8, 11, 11, 14; scan cost over m*k
0.08, 0.19, 0.24, 0.23, 0.27, 0.26, 0.24. So a bounded number of
crossings per witness edge is false, like a bounded number of swaps per
pair; "every vertex scans O(k) times" and "O(m) scans in total" are the
forms the runs support. At k = 48 the scans per
repair were 0.59 by vertices that did not move, 0.34 by the entry, 0.07 by
the violated vertex and 0.05 by other movers. The nearest or a random
in-neighbour as witness is worse (0.35 and 0.30 of m*k at k = 48 against
0.27).

Caveats. This is an accounting on an order evolution computed with full
information; it is not shown that the two-sided choice itself can be made
within the same scans. Two rules that can be run this way were tried and
both drift upward: the delay rule alone (scan cost over m*k 0.11, 0.22,
0.27, 0.32, 0.37 at k = 12..48, degree cost 0.34 to 0.88), and the delay
rule run on the witness edges alone (`--mode witness`: a vertex whose
earlier witness moves rides along at O(1), in-edges are scanned only for a
vertex whose two witnesses get separated; valid at every step under
`--check`, but from k = 16 about 2 to 3 scans per repair, scan cost over
m*k 0.03, 0.31, 0.36, 0.51, 0.66, and the exact rule had to take over in
6 to 24 percent of the repairs because the riders needed a new internal
order). So the pull-down matters for how the order evolves, not only for
which side moves.

**Lemma 8 (the witness graph).** Give every non-direct vertex v two
distinct in-neighbours lo(v), hi(v), and let W be the graph on C with the
edges lo(v)->v and v->hi(v); it has at most 2k edges.

1. If W is acyclic, every topological order of W is a valid order. Every
   valid order arises this way.
2. Let y be non-direct, W_y the graph W without the two edges that belong
   to y, and suppose W_y is acyclic. Let Desc be the set of vertices
   reachable from y in W_y and Anc the set of vertices that reach y. For
   in-neighbours p != q of y, taking lo(y) = p and hi(y) = q gives an
   acyclic W iff p is not in Desc, q is not in Anc, and q does not reach p
   in W_y. Such a pair exists iff y has an in-neighbour outside Desc and
   an in-neighbour outside Anc.

*Proof.* (1) In a topological order lo(v) is earlier than v and hi(v)
later. Conversely take any earlier and any later in-neighbour of every
vertex in a valid order; all edges of W then point forward. (2) A cycle
of the new W uses p->y or y->q. Through p->y alone it needs a path from y
to p in W_y, through y->q alone a path from q to y, through both a path
from q to p. For existence let p be outside Desc and q outside Anc. If p
is in Anc, then q is not p and cannot reach p, or it would lie in Anc. If
q is in Desc, symmetrically. Otherwise both are outside Anc and Desc. If
they are distinct, at most one reaches the other since W_y is acyclic;
name them accordingly. If p = q is the only such vertex, y has another
in-neighbour z (a flat piece gives a non-direct vertex two), and z lies
in Anc or in Desc; use z, p in the first case and p, z in the second. QED

What this gives. The state can be the witness graph alone: an order is
then any topological order of at most 2k edges, O(k) to recompute, so
moving vertices costs nothing beyond the per-deletion budget. When the
deleted edge was a witness of y, one scan of the in-edges of y and one
search in W_y decide whether part 2 applies, and if it does the repair is
finished in O(k), whatever has to move. With an order kept in a list: the
vertices of Desc between y and p move, in their old order, to just after
p. The whole unpaid cost of this scheme is the *hard* repairs: every
in-neighbour of y lies in Desc (low loss) or every one lies in Anc (high
loss). Then witnesses of other vertices must change, and finding which
means scanning in-edges of vertices of Desc. Membership in Desc can be
false dependence: a vertex is in Desc because of the one witness it
happens to hold, not because all its earlier in-neighbours depend on y.

Measured (`--mode wtopo`, random pieces, p = 0.5, adversary greedy on the
unpaid scans, 2 seeds; in a hard repair the exact delay rule takes over
and the in-edges of the vertices of Desc in the stretch are counted):
- Farthest witnesses, nearest eligible p: 58 and 63 percent of the
  repairs were hard at k = 16, 24, unpaid cost over m*k 0.56 and 0.72.
- The same with a release step (`--release`: in a hard repair scan the
  in-neighbours of y, nearest first, for one that has an earlier
  in-neighbour outside Desc and give it that witness), k = 12, 16, 24,
  32, 48: hard share 0.13, 0.32, 0.25, 0.16, 0.11; unpaid cost of the
  hard repairs over m*k 0.11, 0.27, 0.45, 0.47, 0.49; and on top the
  release scans, 1.6 to 2.7 per repair at k = 32, 48, up to 28 in one
  repair, 0.38 to 0.65 of m*k. 60 to 70 percent of the repairs needed no
  scan at all.
- Nearest witnesses: 99 percent hard without the release step (the
  nearest later in-neighbour of y is its own later witness, hence in
  Desc, and drags its dependents in), 67 and 47 percent with it at
  k = 16, 24. Witnesses with the shortest witness chain to a direct
  vertex (`--wchoice shallow`, with release): no better than farthest
  (0.58 and 0.46 of m*k at k = 16, 24).
So with one witness per side and these choices the scheme is worse than
the accounting on the two-sided rule above (about 0.25 of m*k, flat) and
still rising at k = 48. What it settles is the caveat raised there, in
the negative for this state: decisions taken from one witness per side
drag too much. What it leaves is a statement with no moves in it: bound
the in-degree scanned in hard repairs, for some witness state richer than
one witness per side (two earlier witnesses with the rule "rides only if
both ride" is the obvious next state; it follows).

**Witness sets (`--mode wset`).** Keep up to N earlier and N later
in-neighbours per vertex. A vertex has to move with y only if all its
earlier witnesses move; a moved vertex needs a later witness that moves
too or lies beyond the entry, and if it has none, its last later witness
is made to move. One pass over the order computes the set; for N = 1 it
is Desc of Lemma 8 (asserted in the checked runs). A witness that ends on
the other side of its vertex is kept as a witness of that side when there
is room. All of it is O(N k) per repair and scans only y. Measured as for
`wtopo` (release step, adversary greedy on the unpaid scans, 3 seeds),
unpaid scans over m*k at k = 12, 16, 24, 32, 48:

| N | unpaid over m*k |
|---|---|
| 1 | 0.17, 0.50, 0.59, 0.43, 0.68 |
| 2 | 0.19, 0.42, 0.38, 0.48, 0.52 |
| 3 | 0.11, 0.41, 0.39, 0.36, 0.36 |
| all in-neighbours | 0.25, 0.23, 0.34, 0.28, 0.22 |

The last row is not an algorithm (every in-neighbour sorted by side is
the counter model again); it is the limit of the idea. More witnesses
lower the constant and do not change the picture, and even with all of
them 4 to 25 percent of the repairs stay hard. So false dependence is not
the main cause. The cause is the move: the delayed vertices of the exact
rule do not all wait for the entry of y, each stops behind its own first
later in-neighbour that stays, and that can put an in-neighbour of y in
front of y. Moving one block cannot do that. The next lemma removes the
restriction.

**Lemma 9 (repair inside a sparse subgraph).** Let K be a subgraph of the
piece with the same direct edges in which every non-direct vertex has an
earlier and a later in-neighbour in the current order. Delete an edge
into y from the piece, and let K' be K without its in-edges of y plus all
remaining in-edges of y.

1. K' is flat iff y is reachable in K' and no sibling dominates it there.
2. If K' is flat and y is violated, the delay rule (Corollary 5) applied
   to K' and the old order gives an order that is valid for the piece,
   and in it every non-direct vertex has an earlier and a later
   in-neighbour in K'.
3. Let y have lost its earlier side. If a sibling w dominates y in K',
   then w is later than y, every other in-neighbour c of y lies between
   y and w, and every path of K' from the root to such a c passes
   through y or w.

*Proof.* Let K+ be K plus all in-edges y had before the deletion. The
order is valid for K+, so K+ is flat (Lemma 2), and K' is K+ minus one
in-edge of y. (1) Let w dominate v != y in K'. Then w != y, because a
path of K+ to v that avoids y uses no edge into y and lies in K'. Some
path of K+ to v avoids w; it uses the deleted edge, so its part from y
to v lies in K' and avoids w. A path of K' to y avoiding w would extend
to v. So w dominates y. The same argument without w shows that every
vertex is reachable once y is. (2) is Corollary 5 for K+ and K'; an
order valid for K' is valid for the piece, which has the same direct
edges and more in-edges.
(3) All in-neighbours of y are later than y. From an in-neighbour c
follow later in-neighbours in K up to a direct vertex: a path from the
root to c on vertices later than c or equal to it, so it avoids y, and
it avoids w unless w is later than c. If c != w were not earlier than w,
or w not later than y, this path followed by c->y would reach y without
w. The last claim is domination itself. QED

What this gives. The state is K alone: at most 2 N k edges when N
witnesses per side are kept, and by Lemma 8 any valid order of K will do.
Deleting an edge outside K costs nothing. Deleting an edge of K into y
scans y (at most k edges), tests y for a dominator in K' and reruns the
order inside K': O(N k + k), whatever moves, and no witness is searched
for; the old witnesses only change sides. The single unpaid event is K'
not flat while the piece is flat ("hard"): then some in-edge outside K is
needed, and nothing says where it is. Part 3 says how special that is: a
later vertex w and all in-neighbours of y pinned between y and w inside
K. If the witnesses are the farthest in-neighbours of each side and up
to date, a pinned vertex has no in-neighbour at all outside [y, w].

Measured (`--mode wset --krepair`). Witnesses are the N farthest
in-neighbours of each side at the last scan of the vertex; a hard repair
rescans every vertex, which costs the current m. About k such rescans
fit the budget, so the figure that matters is the number of hard repairs
over k. Random pieces, p = 0.5. The greedy adversary takes a hard repair
whenever one is on offer (`--objective hard`, 3 seeds, k = 12, 16, 24,
32, 48, 64). The look-ahead adversary (`--objective hard2`) also values
every deletion, quiet ones included, by the number of hard repairs it
leaves on offer (2 seeds, k = 12, 16, 24, 32, 48). "Release" lets a
repair scan the two nearest in-neighbours of y and add their in-edges to
K' before giving up, which stays inside the per-deletion budget.

| adversary | N = 1 | N = 2 | N = 2 with release |
|---|---|---|---|
| greedy | 0.22, 0.44, 0.40, 0.32, 0.44, 0.37 | 0.08, 0.31, 0.22, 0.22, 0.19, 0.19 | 0.03, 0.17, 0.19, 0.14, 0.24, 0.14 |
| look-ahead | 0.21, 0.59, 0.73, 0.61, 0.60 | 0.04, 0.28, 0.21, 0.22, 0.23 | 0.00, 0.28, 0.19, 0.17 (k <= 32) |

For N = 2 the rescans cost 0.12 to 0.22 of m*k from k = 16 on. Sparse
and dense pieces (greedy, N = 2; p = 0.2 up to k = 96, p = 0.8 up to
k = 48): at most 0.16 k and 0.33 k hard repairs, with release 0.24 k and
0.29 k. `--family blocks`: none. The look-ahead adversary is not
toothless: against the one-block move of `wset`, with the same rescans,
it reached 0.46, 1.44, 1.98, 2.33, 3.03 k (N = 1, k = 12..48) where the
greedy one stayed between 0.4 and 1.1 k.

Random pieces flatter the scheme. A hand-built family (`--family chain
--chain h r`, see `ex_chain`): h heads in a chain, r children that every
head feeds and that feed every head, two vertices w1, w above that feed
every child, and for every child one more direct in-neighbour placed
below w1. The two farthest later in-neighbours of a child are w and w1,
so that last edge is the one K does not hold, and without it the
children hang on the chain of heads. Greedy adversary, (h, r) = (16,16),
(32,16), (32,32), (48,48), that is k = 51, 67, 99, 147, with 4, 4, 4, 2
seeds:

| | hard repairs over k, mean (largest) | unpaid over m*k, mean |
|---|---|---|
| N = 2 | 0.79 (0.88), 1.05 (1.55), 1.12 (1.31), 1.66 (1.73) | 0.62, 0.84, 0.87, 1.31 |
| N = 2 with release | 0.53 (0.61), not run, 0.58 (0.63), 0.66 (0.69) | 0.46, not run, 0.49, 0.53 |
| N = 1, one seed | 2.55, 2.73, not run, not run | 1.98, 2.23, not run, not run |

Without release the count outgrows k: it is 0.05 m at the two largest
sizes, so the two farthest witnesses alone are refuted as a rule. With
the two release scans it is two to three times what random pieces show
and still creeps up, by a quarter over a threefold range of k; that is
neither flat nor clearly growing. `--family chain2` moves the missing
edge one step away from the heads; with release it gave 0.41 k at
(16,16).

Status. This is the first scheme in this note that runs on what it
stores and reduces the unpaid work to one countable event.
Everything is paid per deletion except the full rescans, so the open
statement is a count: K' fails to be flat O(k) times (O(k log k) times
would still give O(m k log k)). It is not proved, and it is not safe:
the variant without release fell to the first hand-built family, and
the variant with release creeps upward on it. The evidence is two weak
adversaries and that one family, and "farthest" is the first witness
rule tried. The prototype reruns the delay rule where an
implementation would compute a fresh order of K' in time linear in K'
(by Lemma 8 any valid order of K will do), and where a rescan would
rebuild order and witnesses in O(m); linear-time constructions of such
orders exist in the literature on low-high orders (Georgiadis and
Tarjan, as cited in section 2).

**Lemma 10 (a hard repair needs a cycle).** In the setting of Lemma 9:

1. An in-neighbour c of y that y does not reach in K is reachable in K'
   without y and without any given w != c. So if two in-neighbours of y
   are not reachable from y in K, then K' is flat; and if exactly one is
   not, it is the only vertex that can dominate y in K'.
2. If the sibling graph of the piece is acyclic, no repair is hard,
   whichever witnesses are stored.
3. Flatness is decided strongly connected component by component. A
   piece is flat iff every component S of its sibling graph (single
   vertices included) (i) contains a direct vertex or has two different
   in-neighbours outside S, and (ii) for every w in S, every other v in S
   is reachable inside S - w from the entries of S other than w. The
   entries of S are its direct vertices and the heads of edges from
   outside S.

*Proof.* (1) K is flat, so a path of K reaches c without w. It does not
contain y, because y does not reach c; so it uses no in-edge of y and
lies in K'. With two such in-neighbours every w misses one of them, and
Lemma 9 part 1 applies. (2) In an acyclic sibling graph y reaches none of
its in-neighbours, and a non-direct vertex of a flat piece has at least
two. (3) A root path to v in S cannot leave S and return, so it is a part
outside S, one entering edge and a part inside S. Let (i) and (ii) hold
everywhere, take the components in a topological order of the
condensation, and let v in S, w != v. If w is in S, (ii) gives an entry
e != w that reaches v inside S - w; e is direct, or it has an
in-neighbour x outside S, which lies in an earlier component, is flat by
induction and differs from w, so x is reachable without w. If w is not in
S, a direct vertex of S or one of two outside in-neighbours other than w
leads into S, and S is strongly connected. Conversely, if (i) fails the
single outside in-neighbour dominates S or S is unreachable, and if (ii)
fails for w and v then every root path to v contains w, because its part
inside S starts at an entry. QED

Part 3 is compared with the direct flatness test in the selftest (2289
pieces, 259 of them flat). Part 1 is asserted at every repair of the
checked runs. Pieces with an acyclic sibling graph (`--family dag`) gave
no hard repair in 18 runs up to k = 48.

What this gives. Components only split under deletions. A vertex that
lies on no cycle needs two counters and nothing else, and all unpaid work
sits inside strongly connected blocks; the families that hurt the scheme
(chain, ring) are one such block each.

**Position in the literature (read 2026-11-24).** Georgiadis, Giannis,
Italiano, Karanasiou and Laura, "Dynamic dominators and low-high orders in
DAGs", ESA 2019 (LIPIcs 144, 50:1-50:18), maintain a low-high order of an
acyclic, and more generally a reducible, flow graph under deletions in
O(mn) total time and O(m) space. Their method is the scheme of Lemma 9
restricted to that case: a subgraph H with O(n) edges that keeps for
every vertex the edge from its immediate dominator or two entering edges
with different derived edges, and a low-high order recomputed from H in
O(n) (their Corollary 2 and Theorem 3; a faster bounded search follows).
In an acyclic graph two such edges always suffice, which is part 2 of
Lemma 10. So for acyclic pieces the scheme of Lemma 9 is known, and the
hard repair is exactly what cycles add.
For general flow graphs the best known decremental bound is O(mn log n)
total time with O(n^2 log n) space: Georgiadis, Hansen, Italiano,
Krinninger and Parotsidis, "Decremental data structures for connectivity
and dominators in directed graphs", ICALP 2017 (arXiv 1704.08235). It
is not a certificate method. For a balanced family of O(n) sets S of
vertices that may fail it keeps a decomposition of the graph without S
into strongly connected components (Lacki's structure), and "x dominates
v" is read off as "v and the start vertex are in different components
once x is removed", after adding an edge from every vertex to the start
vertex. The time is O(m) times the combined depth O(n log n) of these
decompositions; the space is their O(n log n) nodes, each indexing up to
n vertices. The same paper gives O(mn) time and O(m+n) space for
reducible graphs, shows that total time O((mn)^(1-eps)) would refute the
OMv conjecture, and states the space bound as an open problem ("it is
not clear that the O(n^2 log n) space ... is near-optimal").
Read for this paragraph: the ESA paper (the PDF, up to its section 4,
and its reference list); of the ICALP paper the ar5iv text of the arXiv
version, introduction and sections 3, 4.1, 4.2, 6 and 7, through an
automated reader that quoted the statements, not opened page by page.
Consequence: the general headline of this note (O(mn) or O(mn log n) time
in linear space) is that open problem. Nothing found says it is false,
and nothing known proves it. A linear-space method cannot keep one
description per failed vertex; sharing them is what a certificate does.

**Why the chain family hurts, and a deeper family.** A trace of the chain
runs shows the mechanism. Farthest witnesses make the two lowest and the
two highest vertices of each class the witnesses of everybody ("hubs"),
so K hangs on a few vertices; an in-edge from a vertex that is free of
them is stored nowhere. Without release, deleting the edges hub -> child
one after the other is a hard repair each time: runs of single deletions,
which is the growth like m. In all traced hard repairs but one the scan
of one single vertex would have made K' flat; without release it was
usually an in-neighbour of y, with release it was two steps back in 93
of 108 repairs (4 runs at (16,16)). With release, r - 1 of the hard
repairs are of one kind and happen once each: the lowest child loses its
last direct feeder a_j, again as single deletions in a row (15 in each
of those four runs). Without them the count is 0.24 k at k = 51, and
0.27, 0.34 k at k = 99, 147 if the larger runs, which were not traced,
have r - 1 of them as well.
`--family ring --ring 3 s` (`ex_ring`) puts the missing in-edge two steps
back for every vertex: three layers of s vertices, each feeding the next
completely and the last feeding the first, one strongly connected block;
the release scans never help. Two release scans, 3 seeds, s = 16, 24,
32, 40, that is k = 50, 74, 98, 122:

| adversary | hard repairs over k, mean (largest) | unpaid over m*k, mean |
|---|---|---|
| greedy | 0.70 (0.86), 1.02 (1.10), 0.90 (0.97), 0.98 (1.03) | 0.48, 0.71, 0.62, 0.65 |
| greedy, no release, s = 16, 24 | 0.55 (0.62), 0.99 (1.16) | 0.36, 0.70 |
| look-ahead, s = 16, 2 seeds | 0.52 (0.56) | 0.40 |

Look-ahead on chain (16,16), two release scans, 2 seeds: 0.47 and 0.53
k, against 0.53 for the greedy adversary. So the variant with release is
not broken by the deeper family: about one rescan per vertex, flat from
k = 74, five times the count on random pieces, and the look-ahead
adversary adds nothing. Without release the ring family gives the same
counts, so the growth like m of the chain family does not come back
here. That is still only a search that takes what is on offer.

**The proof attempt, and why it stops.** Tried for the variant with full
rescans (and for the idealised one whose witnesses are always the
current farthest ones):
- No two rescans are forced apart. The chain family has r - 1 hard
  repairs at consecutive single deletions, so a bound must charge the
  rescans to a resource of size O(k); each of those repairs uses up a
  direct feeder, and in general no such resource was found.
- The window of Lemma 9 part 3 does not exclude anything. With current
  farthest witnesses a hard repair at y under w needs a pinned vertex
  with a free in-neighbour inside the window and N pinned in-neighbours
  beyond it on the same side, nothing more; and then every pinned vertex
  goes down to the root through y only and up through w only in K.
  Hubs produce that, and nothing bounds how often.
- Counting per vertex, per dominator w or per pair (y, w) fails on the
  traces: one vertex was repaired hard 4 times at k = 51, one w
  dominated in 15 hard repairs in a row, and pairs only give k^2.
What a proof would have to use is in Lemma 10 and in the literature: the
whole difficulty is cycles, and for cycles the only known method keeps
quadratic space.

**Lemma 11 (pivots).** Let P be a set of vertices of a piece, flat or
not, let v outside P be reachable from R and w != v. Then w dominates v
iff
(a) v is not reachable from R once P and w are removed, and
(b) for every p in P other than w: p is not reachable from R without w,
    or v is not reachable from p once w and the rest of P are removed.

*Proof.* Sort the walks from R to v that avoid w by the last vertex of P
on them. One with no vertex of P exists iff (a) fails. One whose last
vertex of P is p is a walk from R to p without w followed by a walk from
p to v without w and without P; the two halves exist independently, and
their concatenation avoids w. QED

Checked by brute force in the selftest (`dominates_by_pivots`).
Consequence, argued and not implemented. Let P meet every cycle of the
sibling graph and apply the lemma to the pivots as well
(`reach_by_pivots`, also checked by brute force). Whether v is reachable
without w is then decided by questions of one kind: is t reachable from
R, or from a pivot p, without w and without passing a pivot, for t = v
or t a pivot. Each of these |P| + 1 families lives in an acyclic flow
graph (the piece without P, entered from R or from one p, the other
pivots as sinks), where the cited algorithms maintain the dominator tree
under deletions in O(mk) time and O(m) space and the answer is an
ancestor test. After an in-edge of y is deleted, y is tested against
every w on its dominator chain in the graph entered from R (against all
w if it is not reachable there), each time by a search over the pivots
with O(f^2) ancestor tests: O(f^2 k) per deletion, no order and no hard
repair. So a piece whose sibling graph has a feedback vertex set of f
vertices costs O(f^2 m k) time and O((f+1) m) space, and f = 0 is the
acyclic case. The pivots cannot be taken as free in that test: a pivot
that y reaches may lose its paths together with y (a first version of
this paragraph assumed they stay free and was wrong).
It is no answer for dense blocks, where f is of order k. Nesting pivots
along a decomposition into strongly connected components (remove a
pivot, recurse into the components that remain) needs one such graph per
ancestor pivot, so it pays only if that decomposition is balanced.
Lemma 12 removes that worry for pivots taken among the entries of a loop.

**Lemma 12 (loop forest).** Call a strongly connected set of at least
two siblings a loop, and its vertices with an edge from R or from
outside it its entries. Build a forest: the loops of the top level are
the nontrivial strongly connected components of the sibling graph; in
every loop choose any nonempty set of entries as headers, remove them,
and take the nontrivial components of what remains (its body) as the
loops of the next level. Call a vertex plain if it is no header and in
no loop of the level below it. The piece is flat iff
(i)  every loop has a direct entry, or entry edges from two different
     vertices, and
(ii) every plain vertex is direct or has two different in-neighbours.
This holds for every choice of headers.

*Proof.* Necessity: if no entry of a loop is direct and all its entry
edges leave one vertex u, every path from R into the loop passes u; a
plain vertex with one in-neighbour and no direct edge is dominated by
it. Sufficiency: order the vertices loop by loop from the top, the
headers of a loop before its body, the components of a body in
topological order, each component completely before the next. An edge
u -> v with u outside a loop that contains v, or into a plain vertex v,
has u before v: u is a header of a loop around v, or in an earlier
component of the same body, or outside the loop around v, where the
same holds one level up. Show by induction along this order that every
vertex is reachable from R without any one other vertex w. A header v
of a loop C is direct, or has an entry edge u -> v; u is before v, so
this settles every w != u. For w = u, (i) gives a direct entry v' or an
entry edge u' -> v' with u' != u; u' is reachable without u, and v is
reachable from v' inside C, which does not contain u. A plain vertex
that is not direct has two in-neighbours, both before it, and one of
them is not w. QED

Checked against brute force in `verify/dom_loop_forest.py --selftest`:
3083 graphs (391 flat), with random header sets, with all entries as
headers, and with the sticky rule below; the first scratch version was
checked on a further 10,803 graphs (1,248 flat) for all entries.

What it gives. The certificate is counters only: per loop the number
of different entry sources, per plain vertex the in-degree. There is no
order. Headers are pivots in the sense of Lemma 11 that can be reached
from outside their loop without entering it, so no separate graph per
pivot is needed, and the forest takes O(m + k) space however deep it
is. This is the reduction of dominators to the acyclic case through a
loop nesting forest (Ramalingam, "On loops, dominators, and dominance
frontiers", ACM TOPLAS 24(5), 2002; cited from memory, not opened; all
entries as headers is Steensgaard's forest, one header Havlak's). What
is used here is proved above.

Under deletions loops only split and entries only appear, with one
exception: a header whose last entry edge is deleted. It is still in
its loop, it is no entry any more, so it joins the body and can merge
loops of the level below. The dominator tree need not change at such
an event; it is the counterpart of a hard repair.

Measured (the prototype recomputes the forest after every deletion, so
these are counts of change, not running times; all divided by m k):
*sink*, the degree-weighted number of vertices that end one loop
deeper; *touch*, the degree-weighted number of (vertex, level) pairs
whose loop at that level is new or grew, i.e. the cost of rebuilding
every loop that is not a shrunken old one; *relabel*, the
degree-weighted number of vertices whose innermost loop changed, the
largest group of every new loop keeping its label.

All entries as headers is refuted as an O(m k) scheme. `--family
toggle` (two dense blocks X, Y joined one way; per pass a switch from Y
back to X; r feeders of the switches; a gate per pass that takes the
feeders back into the loop) comes with a deletion script that keeps the
piece flat (brute force at every step up to k = 64) and makes X and Y
merge and split r times per pass:

    n = r = t        k    steps   merges   relabel   touch
    6, 4, 3         26       30       15     0.39     0.88
    8               44      144       72     0.80     1.72
    12              64      312      156     1.19     2.51
    16              84      544      272     1.58     3.31
    24             124     1200      600     2.37     4.90
    32             164     2112     1056     3.16     6.50

Relabel grows like k / 52, on fewer than half the edges. The greedy
adversary (best of 12 random deletions by relabel) did not find this:
0.18, 0.17, 0.17, 0.13 on random pieces at k = 20, 30, 40, 56 (three
seeds, p = 0.3) and 0.12, 0.11 on the ring family at k = 26, 38.

Sticky headers (`--headers sticky`: a header stays until its last entry
edge is gone; a loop left without a header promotes the entry with the
most entry sources) do not toggle: on the same scripts relabel is
0.085, 0.028, 0.018, 0.013, 0.009, 0.006 and no loop merges from
n = 8 on. Against the greedy adversary: relabel 0.30, 0.41, 0.37, 0.31
on random pieces at k = 20, 30, 40, 56 and 0.28, 0.35 on the ring.
Flat, at a higher level than all entries under the same search, and
not a bound: the search is weak (it missed the toggle), and an attempt
to rebuild the toggle against the sticky rule by hand failed for a
reason that is no proof (each merge then uses up a vertex, or a header
with many entry sources never falls).

Status. Lemma 12 replaces the order by a nesting and the question
"how many hard repairs" by "how much merging after a header loses its
last entry edge". It does not answer it. Not done: an algorithm.
Relabel leaves out finding the merged region and keeping the
components of every body under deletions; touch, the cost of the
obvious implementation, grows under greedy search for both rules
(0.58, 1.12, 1.83, 1.90 for all entries and 0.88, 2.58, 2.88, 3.40 for
sticky at k = 20, 30, 40, 56).

**Riders are a dominator subtree; one head alone is cheap.** Split the
edges by the current order into the forward graph (R->direct, and u->v
with u earlier) and the backward graph. The delayed set of a low loss at
y is the subtree of y in the dominator tree of the forward graph;
mirrored for a high loss. Every repair at y deletes an in-edge of y, so y
is repaired at most indeg(y) times. If no other vertex is repaired in
between, a repair at y leaves y with exactly one in-neighbour on the
repaired side, so all later repairs at y are on that side, they take y
one way through its in-neighbours, and the bystander sets passed are
disjoint: the lighter sides sum to at most k + indeg(y) over all repairs
at y. So everything beyond O(k) per vertex comes from other repairs
refilling the stretch ahead of a head between its own repairs. This is a
reformulation, not a bound.

Not modelled in the cost: discovering D costs deg(D) even when the lighter
side N moves, so a real implementation must run push-up and pull-down
exploration in parallel and stop with the cheaper.

## 7. Evidence (prototype, not a bound)

All runs: one piece, greedy or beam adversary, weights = degrees unless a
heavy weight is planted. The canonical orders were valid in every repair.

| Check | Result |
|---|---|
| `canon2` cost vs exact minimum, random p=0.7, k=6..12 | 1.00-1.02 |
| delay-only vs exact minimum, same | 1.03-1.27 |
| `twoblock`, ladder 9: delay-only / `canon2` / exact | 1254 / 53 / 45 |
| share of `canon2` cost above 2k per deletion, k=8/10/12 | 14% / 7% / 2% |
| beam adversary on heavy moves, random, k=12 | one vertex moved at most 6 times |
| beam adversary, tethered family, k=20 | one vertex moved at most 6 times |
| dominator-changing deletions, k=10..14 | add about 2-4% unpaid cost |
| `canon2` cost over m*k, beam adversary on cost, k=8/10/12 | 0.42 / 0.51 / 0.48 |
| `late` cost over m*k, greedy, k=6/10/14/18 | 0.37 / 0.81 / 1.13 / 2.17 |
| essential swaps per pair, `canon2`, greedy k<=13 / beam k=12 | at most 3 / at most 6 |

Scaling runs with `canon2p` (`verify/dom_order_scale.py`): random pieces,
adversary greedy over the critical edges (those whose deletion breaks the
current order), 2-4 seeds per cell. "E-cost" excludes the violated vertex
and the entry.

| p | k | cost / (m k) | E-cost / (m k) | max moves of a vertex / k | max flips of an edge / k |
|---|---|---|---|---|---|
| 0.7 | 8, 12, 16, 24, 32, 48 | 0.37, 0.40, 0.51, 0.54, 0.53, 0.54 | 0.07 falling to 0.014 | 0.62 to 1.0 | 0.50 to 0.88 |
| 0.5 | 16, 24, 32, 48, 64, 96 | 0.40, 0.40, 0.42, 0.41, 0.37, 0.43 | 0.09 falling to about 0.01 | 0.59 to 0.74 | 0.36 to 0.50 (k=16, 32, 64) |
| 0.08 | 32, 64, 96, 128 | 0.14, 0.24, 0.24, 0.23 | 0.09, 0.17, 0.16, 0.14 | 0.33 to 0.41 | 0.22, 0.27 (p=0.1, k=32, 64) |

The rise seen earlier at p=0.7 (0.37 at k=8 to 0.46 at k=14) flattens at
about 0.54 from k=24. No repair cost more than about 6k in any run.
Total moves over k^2 stayed between 0.03 and 0.43 at every density tried
(average in-degree 3, 5, 8, 12 and p=0.5, 0.7).

Stronger adversaries against the same rule (`canon2p`, random pieces,
p = 0.5, k = 12, 16, 24, 32, 3 seeds each):
- Maximising the weight of the other movers (`--objective ecost`): cost
  over m*k 0.27, 0.38, 0.41, 0.43; E-cost over m*k 0.07, 0.08, 0.05, 0.05;
  largest step 6.2 k.
- The same with two-step attacks (`--lookahead`: a deletion that breaks
  nothing but leaves another in-edge of the same head critical, valued by
  the repair which that edge then forces): cost 0.28, 0.36, 0.41, 0.41;
  E-cost 0.08, 0.08, 0.07, 0.04. The set-up was worth taking 0 to 5
  times per run. It finds nothing the greedy adversary had not.
- One step of look-ahead over all deletions (`--ply2`: a deletion, quiet
  or not, is valued by its own repair plus the dearest repair it leaves
  available; 2 seeds, k = 12, 16, 24, 32, 48): cost over m*k 0.32, 0.44,
  0.48, 0.49, 0.46, against 0.28, 0.44, 0.43, 0.41, 0.42 for the greedy
  adversary on the same pieces. About a tenth more, and flat.

Tight blocks (`--family blocks`): h heads with r riders each, d direct
anchors with s followers each, every head fed by every anchor, so that a
head which loses its low supporter can neither rise without its riders
nor have an anchor brought down without its followers. The rule pays the
h*d passes of r+1 vertices and nothing more: (h, d, r, s) = (4,4,6,6),
(6,6,4,4), (3,3,10,10), (8,8,2,2), (5,5,5,5) gave 112, 180, 99, 192, 150
moved vertices, 0.02 to 0.08 of k^2, and cost over m*k 0.03 to 0.10. No
family of this shape can beat k^2: it has h*d passes of about min(r,s)
vertices and (h+d) min(r,s) <= k. Blowing every vertex of a piece up into
a tight block scales moves and k^2 alike, so heavy blocks by themselves
are not a route to a counterexample; a counterexample needs the same two
groups to pass each other many times.

Unit weights (`--unit`: the rule minimises the number of moved vertices
and the greedy adversary maximises it; random pieces, p = 0.5, 2 seeds):
total moves over k^2 were 0.33, 0.40, 0.45, 0.51, 0.48 at k = 16, 24, 32,
48, 64, and no vertex moved more than 0.96 k times. This is the
unweighted core of section 6 measured directly; it levels off near
k^2 / 2 against this adversary.

Known limits: one piece; k <= 128; the adversaries are greedy, beam or
two-step heuristics on random pieces and never produced a heavy repair
there; none of them uses the structure of the rule against it, which by
Theorem 6 is what a real lower bound has to do; after a dominator change
the repair is still the exponential exact search; merged vertices simply
leave the single modelled piece.

## 8. Open, in order

1. The amortised bound. Smallest form: on a b-vertex flat piece, total
   vertex moves under some rule are O(b^2), or O(b^2 log b), which is
   what Theorem 6 gives in expectation for a rule that cannot yet be run.
   Working form: every vertex moves O(k) times, or E-cost totals O(m*k).
   Counting form: with witnesses instead of counters, every vertex scans
   its in-edges O(k) times (measured: at most 0.94 k on the evolution of
   the two-sided rule; "O(1) scans per deletion made" is false, family
   heads in section 6).
   Scan form without moves (Lemma 8): with the witness graph as the
   only state a repair costs O(k) unless every in-neighbour of the
   violated vertex depends on it through witness chains; bound the
   in-degree scanned in those hard repairs. With one to three witnesses
   per side and a one-block move it is not bounded by the runs.
   Sparse form (Lemma 9), the one to work on: keep a subgraph K of O(k)
   edges, repair inside it, and rescan everything when K plus the
   in-edges of the violated vertex is not flat. Everything else is
   paid, so the whole question is how often that happens; O(k) times
   gives O(m k). Measured for the two farthest witnesses per side
   with two release scans per repair: about 0.2 k on random pieces,
   0.5 to 0.7 k on the family chain (of which r - 1 one-off repairs),
   about 1.0 k and flat on the family ring. Without the release scans
   chain makes it grow like m. No proof, and the attempt in section 6
   found no resource to charge the rescans to.
   By Lemma 10 only strongly connected blocks of the sibling graph are
   at stake; the acyclic and reducible cases are published (ESA 2019),
   and the general case in linear space is the open problem of ICALP
   2017. Pivots (Lemma 11) give O(f^2 m k) for a feedback vertex set
   of f vertices. Pivots taken among the entries of a loop need no
   structure of their own (Lemma 12): flatness becomes counters on a
   loop forest in O(m + k) space, with no order. Its one event that is
   not a split is a header losing its last entry edge. With all
   entries as headers the forced change is more than m k (family
   toggle, growing like k / 52); with sticky headers it measured 0.3
   to 0.4 m k and flat under a weak adversary. No bound, and no
   algorithm behind the count yet.
   Known: one side alone is O(m*k) (the Even-Shiloach order); a uniformly
   random valid order is redrawn at most ln(k!) times in expectation.
   Also known: on deletion sequences fixed in advance the two-sided rule
   costs a few m in every run; random re-attachment and push-only rules
   (the delay rule, the delay rule on witness edges) do not hold up.
   Ruled out as proof routes: a monotone per-vertex label inherited from
   the order; a constant number of swaps per pair; forced pairs without
   fixed ends; charging each nearest repair to the ln(count) lost or to
   the rise of the oriented depths at that step, or to any combination
   of the two (flip with growing r); a sort key computed from the graph
   alone (symmetric in-neighbours); the harmonic order as
   the canonical rule; heavy tight blocks as a source of counterexamples
   (blowing vertices up into blocks scales cost and budget alike).
   Two sharper questions. (a) A sampler of valid orders that runs in
   O(m) and whose draws are rarely killed in the sense of Lemma 6a: it
   gives expected O(m k log k) per flat era at once.
   (b) A deterministic rule that provably stays where most valid orders
   are, or an adversary that beats every deterministic rule by watching
   its order. A concrete lead for (b): keep a vertex with tethered riders
   above it high among its in-neighbours and one with tethered followers
   below it low, as in the robust order of the flip example.
2. Pull-down when no entry has a supporter below y (several vertices must
   come down together).
3. A polynomial repair after a dominator change. (The Lemma 3 order is
   now polynomial, section 5.)
4. The multi-piece algorithm: pieces per dominator-tree node, arrivals,
   class changes of edges, and discovery cost.

## 9. Reproduce

From `dom/`, one job at a time:

    python -I verify/dom_order_counts.py --k 6 7 8 9 --p 0.7 --seeds 6 --crosscheck --tie first
    python -I verify/dom_order_counts.py --k 6 8 10 12 --p 0.7 --seeds 6 --policy canon2 --compare
    python -I verify/dom_order_counts.py --family twoblock --rungs 9 --fan 2 --heavy 100 --k 0 --seeds 1 --policy canon
    python -I verify/dom_order_counts.py --family twoblock --rungs 9 --fan 2 --heavy 100 --k 0 --seeds 1 --policy canon2
    python -I verify/dom_order_counts.py --k 10 12 --p 0.7 --seeds 3 --heavy 1000 --heavy-frac 0.4 --policy canon2 --strategy beam --beam 60 --objective heavy
    python -I verify/dom_order_counts.py --k 10 12 14 --p 0.7 --seeds 5 --merge --prefer merge
    python -I verify/dom_order_counts.py --k 6 10 14 18 --p 0.7 --seeds 3 --policy late
    python -I verify/dom_order_counts.py --k 8 10 12 --p 0.7 --seeds 3 --policy canon2 --strategy beam --beam 40 --objective ess

`canon2` and `late` get slow from about k=14 (backtracking batch order);
k=18 with `late` took several minutes for three runs.

Polynomial rule, scaling and exact tables:

    python -I verify/dom_order_scale.py --mode selftest
    python -I verify/dom_order_scale.py --k 8 12 16 24 32 48 --seeds 3 --p 0.7
    python -I verify/dom_order_scale.py --k 16 24 32 --seeds 4
    python -I verify/dom_order_scale.py --k 48 64 96 --seeds 3
    python -I verify/dom_order_scale.py --k 96 128 --seeds 2 --p 0.08 --q 0.05
    python -I verify/dom_order_scale.py --mode exact --k 10 12 --seeds 4
    python -I verify/dom_order_scale.py --mode exact --policy exact --k 10 12 --seeds 4

The selftest compares the subset tables, the depths, the flat test and the
repair against brute force over all orders at k=7, and checks the sampler
and the harmonic order in exact arithmetic. k=96 at p=0.5 takes about
five minutes for three runs; k=192 at p=0.08 did not finish in nine.

Examples, random order, harmonic order, stronger adversaries:

    python -I verify/dom_order_scale.py --mode examples
    python -I verify/dom_order_scale.py --mode resample --k 8 10 12 --seeds 4 --trials 300
    python -I verify/dom_order_scale.py --mode harmonic --k 8 12 16 24 32 --seeds 3
    python -I verify/dom_order_scale.py --mode harmonic --k 8 12 16 24 32 --seeds 3 --sample 1
    python -I verify/dom_order_scale.py --mode lex --k 8 12 16 24 32 --seeds 3 --sample 12
    python -I verify/dom_order_scale.py --mode lex --k 48 64 96 --seeds 3 --sample 1
    python -I verify/dom_order_scale.py --mode lex --k 48 64 --seeds 2 --sample 12
    python -I verify/dom_order_scale.py --mode lex2 --k 8 12 16 24 32 --seeds 3 --sample 12
    python -I verify/dom_order_scale.py --mode exact --policy exact --k 8 10 12 --seeds 4 --unit
    python -I verify/dom_order_scale.py --mode exact --k 8 10 12 --seeds 4 --unit
    python -I verify/dom_order_scale.py --k 12 16 24 32 --seeds 3 --objective ecost
    python -I verify/dom_order_scale.py --k 12 16 24 32 --seeds 3 --objective ecost --lookahead
    python -I verify/dom_order_scale.py --family blocks --blocks 4 4 6 6 --seeds 1 --unit --check
    python -I verify/dom_order_scale.py --k 16 24 32 48 64 --seeds 2 --unit

The harmonic runs use floating point and fall back to exact integer
elimination when a sorted order fails the validity test (897 times at
k = 32).

Samplers, fixed sequences, witnesses:

    python -I verify/dom_order_scale.py --mode redraw --sampler harmonic --sequence random --k 12 16 24 32 --seeds 3 --trials 12
    python -I verify/dom_order_scale.py --mode redraw --sampler uniform --sequence random --k 8 10 12 --seeds 3 --trials 40
    python -I verify/dom_order_scale.py --mode replay --policy canon2p --sequence random --k 12 16 24 32 --seeds 3 --trials 6
    python -I verify/dom_order_scale.py --mode replay --policy attach --sequence watch --k 12 16 24 32 --seeds 3 --trials 6
    python -I verify/dom_order_scale.py --policy canon2p --objective wit --k 12 16 24 32 48 64 --seeds 3
    python -I verify/dom_order_scale.py --policy delay --objective wit --k 12 16 24 32 48 --seeds 3
    python -I verify/dom_order_scale.py --mode witness --objective wit --k 12 16 24 32 48 --seeds 3 --check

`--sampler` takes uniform (k <= 12), ranked, harmonic, lex; `--sequence`
takes random, lowfirst, canon2p, and for replay also watch.

Sort keys from the depths (the flip series, the robust order and the
heads family are part of `--mode examples`):

    python -I verify/dom_order_scale.py --mode keys --k 7 8 --seeds 6

The witness graph of Lemma 8:

    python -I verify/dom_order_scale.py --mode wtopo --objective wit --k 16 24 --seeds 2 --check
    python -I verify/dom_order_scale.py --mode wtopo --objective wit --k 12 16 24 32 48 --seeds 2 --release
    python -I verify/dom_order_scale.py --mode wtopo --objective wit --k 16 24 --seeds 2 --release --wchoice near
    python -I verify/dom_order_scale.py --mode wtopo --objective wit --k 16 24 --seeds 2 --release --wchoice shallow

Witness sets, the sparse subgraph of Lemma 9, look-ahead adversaries:

    python -I verify/dom_order_scale.py --mode wset --objective wit --k 12 16 24 32 48 --seeds 3 --release --wit 2
    python -I verify/dom_order_scale.py --mode wset --objective wit --k 12 16 24 32 48 --seeds 3 --release --wit 0
    python -I verify/dom_order_scale.py --mode wset --rebuild --objective hard2 --k 12 16 24 32 48 --seeds 2 --wit 1
    python -I verify/dom_order_scale.py --mode wset --krepair --objective hard --k 12 16 24 32 48 64 --seeds 3 --wit 2
    python -I verify/dom_order_scale.py --mode wset --krepair --objective hard --k 12 16 24 32 48 64 --seeds 3 --wit 2 --release --rcap 2
    python -I verify/dom_order_scale.py --mode wset --krepair --objective hard2 --k 12 16 24 32 48 --seeds 2 --wit 2
    python -I verify/dom_order_scale.py --mode wset --krepair --objective hard --family chain --chain 32 32 --seeds 4 --wit 2
    python -I verify/dom_order_scale.py --mode wset --krepair --objective hard --family chain --chain 48 48 --seeds 2 --wit 2 --release --rcap 2
    python -I verify/dom_order_scale.py --mode wset --krepair --objective hard --k 10 14 --seeds 3 --wit 2 --check
    python -I verify/dom_order_scale.py --mode wset --krepair --objective hard --family ring --ring 3 24 --seeds 3 --wit 2 --release --rcap 2
    python -I verify/dom_order_scale.py --mode wset --krepair --objective hard2 --family ring --ring 3 16 --seeds 2 --wit 2 --release --rcap 2
    python -I verify/dom_order_scale.py --mode wset --krepair --objective hard --family dag --k 16 24 32 48 --seeds 3 --wit 2 --check
    python -I verify/dom_order_scale.py --k 12 16 24 32 48 --seeds 2 --ply2

`--wit` takes 1, 2, 3 or 0 (all in-neighbours). The look-ahead runs take
about eight minutes at k = 48 for two seeds, thirteen with `--ply2`; the
chain family at (32,32) about four minutes for four seeds, at (48,48)
about six for two. The look-ahead adversary on the ring family at
s = 16 takes about twelve minutes for two seeds. `--check` also asserts
part 1 of Lemma 10 at every repair; the selftest compares part 3 and
Lemma 11 with brute force.

Loop forest (Lemma 12):

    python -I verify/dom_loop_forest.py --selftest
    python -I verify/dom_loop_forest.py --family toggle --size 16 16 16 --headers all
    python -I verify/dom_loop_forest.py --family toggle --size 16 16 16 --headers sticky
    python -I verify/dom_loop_forest.py --family toggle --size 12 12 12 --headers all --check
    python -I verify/dom_loop_forest.py --family random --k 20 30 40 56 --headers all
    python -I verify/dom_loop_forest.py --family random --k 20 30 40 56 --headers sticky
    python -I verify/dom_loop_forest.py --family ring --ring 3 12 --seeds 2 --headers sticky

The random runs take a few minutes at k = 56. `--check` compares the
counters test with brute force at every step.
