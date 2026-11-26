module

public import SccReach

namespace SccReach

public section

namespace Headline

/-- Section 3, the query `lp.find(y) in reach[lp.find(x)]` (page 92). In every valid state the query answers exactly
whether there is a path of length at least one from `x` to `y` (see E09: the reachability is the transitive, not the
reflexive, closure). -/
theorem query_correct {n : Nat} {G : Digraph n} {st : State n} (h : Inv G st) (x y : Fin n) :
    st.query x y ↔ G.Reaches x y := Inv.query_correct h x y

/-- Non-vacuity of the invariant: every digraph has a valid state (the canonical offline one), so the statements that start from
a valid state are not about an empty set of states. -/
theorem inv_exists {n : Nat} (G : Digraph n) : ∃ st : State n, Inv G st := ⟨offline G, offline_inv G⟩

/-- Algorithm 1 (edge insertion, page 91), both the printed variant and the corrected one (E04). Starting from a valid
state of `G0`, every run of the algorithm on the insertion of `(x, y)` ends in a valid state of the new graph. -/
theorem add_correct {n : Nat} {G0 : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost} (var : Variant)
    (h : Inv G0 st) (hrun : AddRun var (G0.insertEdge x y) x y st st2 c) : Inv (G0.insertEdge x y) st2 := AddRun.correct var h hrun

/-- Algorithm 1 never gets stuck: from a valid state there is a run for every inserted edge, in both variants. -/
theorem add_exists {n : Nat} {G0 : Digraph n} {st : State n} (var : Variant) (h : Inv G0 st) (x y : Fin n) :
    ∃ st2 c, AddRun var (G0.insertEdge x y) x y st st2 c := AddRun.exists var h x y

/-- Algorithm 2 (edge deletion, page 95) as corrected in this development (E01 to E03): any good oracle for the SCCs of
a subgraph (Nuutila's algorithm, E10). From a valid state of `G0` containing the edge `(x, y)`, every run on its
deletion ends in a valid state of `G0` minus `(x, y)`. -/
theorem remove_correct {n : Nat} {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st st2 : State n}
    {x y : Fin n} {c : Cost} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y)
    (h : RemoveRunFix G O x y st st2 c) : Inv G st2 := removeEdgeFix_correct hO hI hG hE h

/-- The corrected Algorithm 2 never gets stuck: from a valid state there is a run for every deleted edge. -/
theorem remove_exists {n : Nat} {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st : State n}
    {x y : Fin n} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) :
    ∃ st2 c, RemoveRunFix G O x y st st2 c := removeEdgeFix_exists hO hI hG hE

/-- E10: the specification of the SCC subroutine of Algorithm 2 is fulfilled by a simple oracle, so the theorems above hold
unconditionally. -/
theorem simpleOracle_good {n : Nat} : Oracle.Good (simpleOracle : Oracle n) := _root_.SccReach.simpleOracle_good

/-- Section 4, insertion cost (page 96), in the cost model of `doc/COST_MODEL.md`: the corrected insertion costs at most
`8 (m + n^2 + n)` unit operations (`m` the edges after the insertion), with at most `m + n + 3` find operations. -/
theorem add_cost_le {n : Nat} {G0 : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost} (h : Inv G0 st)
    (hrun : AddRun Variant.fixed (G0.insertEdge x y) x y st st2 c) :
    c.total ≤ 8 * ((G0.insertEdge x y).edgeCount + n * n + n) ∧ c.finds ≤ (G0.insertEdge x y).edgeCount + n + 3 := Complexity.addEdgeFix_cost_le h hrun

/-- E04: the corrected insertion visits every component root at most once, so at most `n` visits. -/
theorem add_visits_le {n : Nat} {G0 : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost}
    (h : Inv G0 st) (hrun : AddRun Variant.fixed (G0.insertEdge x y) x y st st2 c) : c.visits ≤ n := AddRun.fixed_visits_le h hrun

/-- E04: with the visited test as printed (comparing a vertex with a set of roots) the number of visits is exponential: for
every `k` there is a valid state and an insertion on `4k + 2` vertices with `2^(k+1) - 1` visits, each costing a union. -/
theorem literal_add_exponential (k : Nat) : ∃ (n : Nat) (G0 : Digraph n) (st : State n) (x y : Fin n)
    (st2 : State n) (c : Cost), Inv G0 st ∧ AddRun Variant.literal (G0.insertEdge x y) x y st st2 c ∧
    c.visits = 2 ^ (k + 1) - 1 ∧ c.visits ≤ c.union := by
  obtain ⟨st2, c, h1, h2, h3, h4⟩ := Complexity.Ladder.addEdgeLit_visits_exponential (k := k)
  exact ⟨4 * k + 2, Complexity.Ladder.graph k, Complexity.Ladder.st0 k, Complexity.Ladder.xv k, Complexity.Ladder.yv k,
    st2, c, h1, h2, h3, h4⟩

/-- Section 4, deletion cost (page 96): the corrected deletion costs at most `16 (n m + n^2 + n)` unit operations, with at
most `2n` visits (the paper's `O(m + n^2)` does not hold, see E05 below). -/
theorem remove_cost_le {n : Nat} {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st st2 : State n} {x y : Fin n}
    {c : Cost} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y)
    (h : RemoveRunFix G O x y st st2 c) :
    c.total ≤ 16 * (n * G.edgeCount + n * n + n) ∧ c.visits ≤ 2 * n := Complexity.removeEdgeFix_cost_le hO hI hG hE h

/-- E05: the deletion bound `O(m + n^2)` of the abstract and Section 4 fails for Algorithm 2. For every constant `C` there is
a graph with an edge whose deletion has a run for every good oracle, but every run costs more than `C (m + n^2)`. -/
theorem deletion_not_linear (C : Nat) : ∃ (n : Nat) (G0 : Digraph n) (x y : Fin n), G0.Edge x y ∧
    (∀ O : Oracle n, O.Good → ∃ st, Inv G0 st ∧ ∃ st2 c, RemoveRunFix (G0.deleteEdge x y) O x y st st2 c) ∧
    (∀ (O : Oracle n) (st st2 : State n) (c : Cost), Inv G0 st →
      RemoveRunFix (G0.deleteEdge x y) O x y st st2 c → C * ((G0.deleteEdge x y).edgeCount + n * n) < c.total) := by
  obtain ⟨k, _, hlt, hex, hlow⟩ := Complexity.Layered.deletion_not_linear C
  refine ⟨3 * k + 2, Complexity.Layered.graph k, Complexity.Layered.xv k, Complexity.Layered.yv k,
    Complexity.Layered.hE_edge k, hex, fun O st st2 c hI h => ?_⟩
  exact Nat.lt_of_lt_of_le hlt (hlow O st st2 c hI h)

/-- E01: Algorithm 2 as printed chooses an element of the empty set (line 13). When the deleted edge splits its component,
the printed algorithm has no run at all. -/
theorem literal_remove_stuck {n : Nat} {G : Digraph n} {O : Oracle n} {x y : Fin n} {st : State n}
    (hxy : x ≠ y) (hs : st.find x = st.find y) (hcard : (subRes O G st x).roots.card ≠ 1)
    (hne : ∃ v, v ∈ (subRes O G st x).roots) :
    ¬ ∃ (st2 : State n) (c : Cost), RemoveRun RVariant.literal G O x y st st2 c := removeEdgeLit_stuck_of_split hxy hs hcard hne

/-- E02: without the propagation step after the split (the `min` variant) the result is not a valid state as soon as an
ancestor component reached something that is no longer reachable. -/
theorem remove_without_propagation_invalid {n : Nat} {G : Digraph n} {O : Oracle n} {x y : Fin n}
    {st st2 : State n} {c : Cost} (hrun : RemoveRun RVariant.min G O x y st st2 c) (hxy : x ≠ y)
    (hs : st.find x = st.find y) (hcard : (subRes O G st x).roots.card ≠ 1) {p t : Fin n} (hp : p ∈ st.dom)
    (hpx : p ≠ st.find x) (hpr : p ∉ (subRes O G st x).roots) (ht : t ∈ st.reach p) (hnt : ¬ G.Reaches p t) :
    ¬ Inv G st2 := removeEdgeMin_not_inv hrun hxy hs hcard hp hpx hpr ht hnt

/-- E03: seeding the propagation with the new sub-components (as the prose of Appendix A suggests) loses the reachability of
the old component: the result is not a valid state. -/
theorem remove_seed_new_invalid {n : Nat} {G : Digraph n} {O : Oracle n} {x y : Fin n} {st st2 : State n}
    {c : Cost} (hrun : RemoveRun RVariant.seedNew G O x y st st2 c) (hxy : x ≠ y)
    (hs : st.find x = st.find y) (hcard : (subRes O G st x).roots.card ≠ 1) {v : Fin n}
    (hv : v ∈ (subRes O G st x).roots) (hvR : v ∈ st.reach (st.find x) ∪ {st.find x}) (hcyc : G.Reaches v v)
    (hcl : ∀ w z, G.SameSCC w v → G.Edge w z → G.SameSCC z v) : ¬ Inv G st2 := removeEdgeSeedNew_not_inv hrun hxy hs hcard hv hvR hcyc hcl

/-- E01, the premises of the statement above are satisfiable: on a three-vertex graph with a good oracle and a valid state, the
deletion of an edge splits its component and the algorithm as printed has no run. -/
theorem literal_remove_stuck_instance : ∃ (n : Nat) (G0 G : Digraph n) (O : Oracle n) (x y : Fin n) (st : State n),
    O.Good ∧ Inv G0 st ∧ G = G0.deleteEdge x y ∧ G0.Edge x y ∧ x ≠ y ∧
    ¬ ∃ (st2 : State n) (c : Cost), RemoveRun RVariant.literal G O x y st st2 c := RefuteEx.literal_remove_stuck_instance

/-- E02, the premises of the statement above are satisfiable: on a three-vertex graph with a good oracle and a valid state, a run
of the variant without propagation exists, and every run ends in a state that is not valid. -/
theorem min_remove_invalid_instance : ∃ (n : Nat) (G0 G : Digraph n) (O : Oracle n) (x y : Fin n) (st : State n),
    O.Good ∧ Inv G0 st ∧ G = G0.deleteEdge x y ∧ G0.Edge x y ∧
    (∃ (st2 : State n) (c : Cost), RemoveRun RVariant.min G O x y st st2 c) ∧
    ∀ (st2 : State n) (c : Cost), RemoveRun RVariant.min G O x y st st2 c → ¬ Inv G st2 := RefuteEx.min_remove_invalid_instance

/-- E03, the premises of the statement above are satisfiable: on a four-vertex graph with a good oracle and a valid state, the
deletion splits the component and every run of the variant seeded with the new sub-components ends in an invalid state.
(The existence of a run of this hypothetical variant is not claimed.) -/
theorem seedNew_remove_invalid_instance : ∃ (n : Nat) (G0 G : Digraph n) (O : Oracle n) (x y : Fin n) (st : State n),
    O.Good ∧ Inv G0 st ∧ G = G0.deleteEdge x y ∧ G0.Edge x y ∧ x ≠ y ∧ st.find x = st.find y ∧
    (subRes O G st x).roots.card ≠ 1 ∧
    ∀ (st2 : State n) (c : Cost), RemoveRun RVariant.seedNew G O x y st st2 c → ¬ Inv G st2 := RefuteEx.seedNew_remove_invalid_instance

/-- E09: the maintained reachability is the transitive closure. On a single vertex without edges the query `x -> x` is false,
although `x ->* x` holds with paths of length zero. -/
theorem query_reflexive_reading_fails :
    ∃ (G : Digraph 1) (st : State 1), Inv G st ∧ ¬ st.query 0 0 ∧ G.ReachesRefl 0 0 := _root_.SccReach.query_reflexive_reading_fails

/-- E08: the definition of a trivial SCC as printed (a component with one vertex and no path from it to itself) is
unsatisfiable: no vertex is literally trivial. -/
theorem not_literallyTrivial {n : Nat} (G : Digraph n) (x : Fin n) : ¬ G.LiterallyTrivial x := Digraph.not_literallyTrivial G x

/-- Sections 3 and 4 together (the headline theorem of the development). Run any sequence of insertions and deletions from the
empty graph with either insertion variant and any good oracle: after every prefix of the sequence the state is valid
for the graph built so far, so every query is correct there. -/
theorem dynamic_prefix_inv {n : Nat} {var : Variant} {O : Oracle n} (hO : O.Good) {G2 : Digraph n} {st2 : State n}
    {c : Cost} (pre post : List (Dynamic.Upd n))
    (h : Dynamic.DynRun var O Digraph.empty (State.initial n) (pre ++ post) G2 st2 c) :
    ∃ G1 st1, Inv G1 st1 ∧ G1 = pre.foldl (fun g u => u.apply g) Digraph.empty ∧
      ∀ a b, st1.query a b ↔ G1.Reaches a b := Dynamic.prefix_inv hO pre post h

/-- Non-vacuity of the dynamic theorem: from the empty graph, for any good oracle and every sequence of insertions and
deletions there is a run of the algorithm (never stuck). -/
theorem dynamic_run_exists {n : Nat} {var : Variant} {O : Oracle n} (hO : O.Good) (us : List (Dynamic.Upd n)) :
    ∃ G2 st2 c, Dynamic.DynRun var O Digraph.empty (State.initial n) us G2 st2 c := by
  obtain ⟨st2, c, h⟩ := Dynamic.run_exists (var := var) hO (initial_inv n) us
  exact ⟨_, st2, c, h⟩

/-- COR-8 (Section 3, the inverse-Ackermann claim, as corrected in E07): for union by rank with path compression (`RUF`), any
sequence of `k` finds and unions starting from the initial forest visits at most `(3 alpha n + 5) k` nodes, where `alpha` is
the inverse of the Ackermann function `A_k(1)` (`Ack.alpha`). Resets of whole classes are counted separately. -/
theorem unionfind_amortized {n : Nat} {u : UnionFind.RUF n} {c k r : Nat}
    (hr : UnionFind.RUF.Run (UnionFind.RUF.init n) u c k r) : c ≤ (3 * Ack.alpha n + 5) * k := UnionFind.RUF.Run.total_cost hr

/-- Section 4 with the union-find cost made explicit: for the corrected algorithm run on `u` updates from the empty graph, all
unit operations, plus the union-find nodes visited by the finds and unions of the run (with union by rank and path
compression), are bounded by `u B + (3 alpha n + 5) u (B + n) + u n`, where `B n = 16 (n^3 + n^2 + n)`. -/
theorem dynamic_uf_time {n : Nat} {O : Oracle n} (hO : O.Good) {G2 : Digraph n} {st2 : State n}
    {us : List (Dynamic.Upd n)} {c : Cost}
    (h : Dynamic.DynRun Variant.fixed O Digraph.empty (State.initial n) us G2 st2 c)
    {w : UnionFind.RUF n} {visited r : Nat}
    (hR : UnionFind.RUF.Run (UnionFind.RUF.init n) w visited (c.finds + c.ufu) r) :
    c.total + visited + c.unm ≤
      us.length * Complexity.updBound n + (3 * Ack.alpha n + 5) * (us.length * (Complexity.updBound n + n)) + us.length * n := Complexity.dynamic_uf_time hO h hR

end Headline

end

end SccReach
