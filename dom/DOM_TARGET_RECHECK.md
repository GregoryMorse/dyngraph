# Immediate causal-target recheck

2026-10-05. A separately funded constructor rule, NOT the general volume
theorem. The frozen producers are unchanged. This rule never scans a
head star at a grounding event and never consumes a checker answer.

## The gap it addresses

HeadTargetPacketWave stops when the genuine deleted-head point already
belongs to the grounded proof set. It does not immediately try to rebind
that point's surviving driver when another component first becomes
grounded. The root pass can therefore test other heads before revisiting
the actual target. Same-label PRIMARY splices can invalidate the old
witness while a newly grounded proper point supplies a replacement.
Grounding is a producer event, not an affected-set oracle.

## Producer rule

Let z be the genuine target IN point, phi its OLD exact potential, and T
the NEW live primary tree. Run the existing sparse prepass unchanged.
Choose at most one additional target driver as follows. For each live
ordered-pair group entering the genuine deleted head, take its current
representative g=u->z. Query the minimum old point potential on the
fundamental path OUT(u)--IN(z), EXCLUDING IN(z). If it equals phi(z), the
record has a proper tight point; retain one such record with a fixed tie
rule. This is only a candidate, not a certificate. Do not discard any
other group or accept its value as an answer.

At each existing grounding callback, update a forward path-minimum index
with exactly the newly grounded points. Query at most two paths: that of
the target's current live selected Original driver, and that of the one
extra candidate. This index stores the old potential on grounded points,
infinity elsewhere. If a query returns phi(z), its attained point q is
already grounded. Install q->z using that actual live Original driver and
invoke the existing full-certificate target restoration immediately.
Otherwise do nothing; all baseline attempts and the complete packet
fallback remain available. The extra candidate is not an optimum-mate
oracle, nor a claim to enumerate all eligible target records.

## Correctness proof

The previous exact point potential is feasible for all offers in T after
deletion. Thus every queried path minimum is at least phi(z). Equality at
a grounded point q gives a real tight offer q->z of cost zero, with a live
Original token and q on the CURRENT fundamental path. The existing
grounded set has a closed, tight SOURCE-rooted proof forest. Since z is
not in that set, appending q->z creates no cycle. It proves the old target
value without using a new dominator answer or a flow/snapshot result.

Deleted-head locality then proves the whole old dominator tree survives.
Here is its short path argument. For any old root-to-v path avoiding a
candidate new dominator a, an intact path still works. If it used the
deleted arc into y, its suffix from y to v is intact and avoids a. Its
old prefix shows a was not a dominator of y. Equality of y's old/new
dominator sets gives a surviving prefix avoiding a; concatenate and
erase cycles. Every old non-dominance fact at v survives. Reachability
also survives by the same prefix replacement. Under deletion, unchanged
dominator depth at reachable y implies unchanged dominator SET because
that set can only grow. No reducibility or locality-of-affected-heads
assumption is used.
The existing restoration input (current TREE, live previous certificate,
and grounded Original drivers including the new target descriptor) has at
most 4(n_r-1) tokens. Its exact native wave restores a FULL certificate;
the kept rooted descriptors merge as before. If no equality is found,
nothing about the baseline correctness/completeness proof is changed.
The candidate's proper-point test affects only which extra forward query
is attempted; it has no independent correctness burden as an answer.

## Independently funded work and space

For initial incoming-group degrees d_b, candidate selection inspects at
most d_b groups on a LAST-group deletion into b. Over the whole physical
word its input is at most sum_b d_b^2 <=Gn. It is not repeated at each
grounding callback. A static old-potential forward path index costs
O(n log(n+1)) construction/update work and O(n) state; exclude z by
leaving its value at infinity. One query per candidate group costs log n.

For the shadow grounded index, validate the retained descriptors after
the prepass and save their valid child lists. This is O(n log(n+1)) work
and O(n) state. An existing callback at start traverses only its saved
valid descendants that still have that retained parent. These are exactly
the baseline's newly grounded points. A point and its saved child list
are processed once; do NOT diff or rescan the whole grounded set at every
callback. At most 2n points are added and at most 2n callbacks occur in
one deletion. Two forward queries per callback and all point insertions
cost O(n log(n+1)) per deletion. The only set copy is the successful final
grounded set, once per deletion.

Consequently all added work is

    O((mn+Gn) log(n+1)), with O(n) extra live/scratch space.

The physical catalog and semantic retirement state still cost O(m+n).
The complete bill remains O((m+n+mn+R)log(n+1)), linear space, where R
must be counted afresh for this candidate. Neither a pointwise reduction
on every word nor R=O(Gn) is asserted. Exactness tests are evidence for
the executed rule, not the missing lifetime proof. This is not a return
to maintaining every dormant witness or shortest-pair deadline.

## A proper candidate is not a complete target minimum

The nine-vertex decoy guard is the quiet eight-vertex core, with new
vertex 8 placed before 4 in input vertex order, and added arcs
3->8,2->8,4->8,8->2. Delete the same token 6->2. Every old-vertex
dominator stays unchanged: a simple path through 8 into an old vertex
first returns to 2, and its entry replaces 3->2 or 4->2, both already
present. The 2->8->2 return adds no simple old-vertex path. Vertex 8 has
two internally disjoint paths, through 1,3 and through 5,6,7,4, so its
proper dominator remains root. All ES levels also remain unchanged.

After the splice, the minimum proper old point on 8->2 is IN(8), so the
one extra candidate is that record rather than 4->2. IN(8)'s current
proof is still dormant when IN(4) becomes SOURCE-rooted. The selected
3->2 is the current TREE arc and has no grounded tight proper point.
Thus neither recheck fires at that first useful grounding, although the
OTHER record 4->2 would certify the target. The baseline's later actual
head star does so. The audit locks (old input,new input,recheck hits) as
(13,13,0), with the exact candidate/grounding trace.

This is a constructive refutation of claiming that these two probes
implement a complete target-minimum operation. The algorithm does not
make that claim and remains exact. The example is not an asymptotic
obstruction to R=O(Gn) or to either dominator target. A global proof must
pay misses like this, not identify a proper witness with an early one.

## Complete FIXED-target entry by one path union

Proof-first replacement for the incomplete two-probe rule. This does NOT
maintain such a structure for every head, and does not price discovery
of the other grounding components. The baseline and earlier candidate
remain frozen. The NEW primary tree stays fixed throughout one repair.

Reroot its undirected auxiliary tree at the real deleted-head IN point z.
Seed OUT(u) with one live representative of each ordered group u->z.
Postorder propagate one seeded representative from children to parents.
At any point q other than z, the resulting catalog M(q) is nonempty if
and only if q is on the current path of SOME live record into z. Indeed
the path from an endpoint OUT(u) to root z contains q exactly when OUT(u)
lies in q's rerooted subtree. Retaining just one seeded record per subtree
is sufficient; this is a union of common-endpoint paths, not an inverse
minimum over unrelated heads. Every M(q) names an actual live token.

On each existing grounding callback visit only its newly grounded points
using the same saved valid children as above. At q, test M(q) and whether
phi(q)=phi(z), in O(1). Equality supplies an actual grounded tight offer
q->z. Install it and use the existing FULL restoration. The rooted proof
and deleted-head-locality argument above prove correctness unchanged.

COMPLETENESS at a callback is exact: if ANY currently grounded proper
point supports ANY live Original record into z at the old target value,
that point has nonempty M(q), has the required equality, and is visited
on its first grounding callback. Its chosen representative also contains
q, so it establishes the target immediately. Conversely a reported entry
is such an offer. This includes the decoy's 4->2 when IN(4) grounds.
It does not promise that a grounded entering point already exists, find
which OTHER component to ground, or solve a target whose true label rises.

The rerooting, catalogs and postorder take O(n+d_z) time and O(n) space
per physical deletion, including parallel-token deletions. Scan the
physical LIVE GROUP catalog once, not the whole original-token adjacency:
d_z<=n, so the WHOLE word costs <=sum_z m_z*d_z<=mn seed inspections.
Even non-last parallel deletions use only this initially funded account;
do not apply the narrower sum d_z^2 bound to them. Representatives use
the already amortized dead-member cursors. Saved valid children cost
O(n log(n+1)); each point and edge is visited once per repair. The only
grounded-set copy is the successful final copy. No current D/flow/LT,
snapshot, changed-set oracle, path walk per member, or callback star is
needed. The added work is O(mn log(n+1)) and state/scratch O(n).

Thus the target-entry operation ITSELF is closed at this additive budget.
The complete new producer still has O((m+n+mn+R)log(n+1)) time and linear
space, with its actual R counted afresh. A lifetime bound for discovery
of other components remains OPEN. Completeness of this single-target
catalog must not be promoted to a global Hall/volume theorem.
