module

public import SccReach.Basic.DAG

/-! The maintained state `(lp, scc, reach)`, its invariant, and the query (R14).

`lp.find` is the abstract root map (the concrete union-find is shown to refine it in R31).
`dom` is the set of keys of the dictionaries `scc` and `reach`, that is, the set of roots.
`reach r` holds every vertex reached by a path of length at least one from the component of `r` (E09). -/

namespace SccReach

public section

open Classical

/-- The maintained data of the paper: the union-find root map and the two dictionaries keyed by roots. -/
structure State (n : Nat) where
  find : Fin n → Fin n
  dom : VSet n
  scc : Fin n → VSet n
  reach : Fin n → VSet n

namespace State

variable {n : Nat}

/-- The query of Section 3: `lp.find(y) in reach[lp.find(x)]`. -/
@[expose] def query (st : State n) (x y : Fin n) : Prop := st.find y ∈ st.reach (st.find x)

end State

/-- The invariant: roots are representatives, the dictionaries hold exactly the SCCs and their reachability. -/
structure Inv {n : Nat} (G : Digraph n) (st : State n) : Prop where
  root_idem : ∀ v, st.find (st.find v) = st.find v
  dom_iff : ∀ r, r ∈ st.dom ↔ st.find r = r
  find_same : ∀ v w, st.find v = st.find w ↔ G.SameSCC v w
  scc_eq : ∀ r, r ∈ st.dom → ∀ w, w ∈ st.scc r ↔ st.find w = r
  reach_eq : ∀ r, r ∈ st.dom → ∀ w, w ∈ st.reach r ↔ ∃ v, st.find v = r ∧ G.Reaches v w

namespace Inv

variable {n : Nat} {G : Digraph n} {st : State n}

theorem find_mem_dom (h : Inv G st) (v : Fin n) : st.find v ∈ st.dom :=
  (h.dom_iff _).2 (h.root_idem v)

theorem find_sameSCC (h : Inv G st) (v : Fin n) : G.SameSCC v (st.find v) :=
  (h.find_same _ _).1 (h.root_idem v).symm

/-- `scc[find v]` is the SCC of `v`. -/
theorem scc_correct (h : Inv G st) (v : Fin n) : st.scc (st.find v) = G.sccOf v := by
  apply VSet.ext
  intro w
  rw [h.scc_eq _ (h.find_mem_dom v)]
  exact (h.find_same w v).trans ⟨Digraph.sameSCC_symm, Digraph.sameSCC_symm⟩

/-- `reach[find v]` is the set of vertices reached from `v` by paths of length `>= 1`. -/
theorem reach_correct (h : Inv G st) (v w : Fin n) :
    w ∈ st.reach (st.find v) ↔ G.Reaches v w := by
  rw [h.reach_eq _ (h.find_mem_dom v)]
  constructor
  · rintro ⟨u, hu, p⟩
    have : G.SameSCC u v := (h.find_same _ _).1 hu
    rw [Digraph.sameSCC_iff_mutualRefl] at this
    exact this.2.trans_reaches p
  · intro p
    exact ⟨v, rfl, p⟩

/-- The query is correct: it holds exactly when there is a path of length `>= 1` from `x` to `y`. -/
theorem query_correct (h : Inv G st) (x y : Fin n) : st.query x y ↔ G.Reaches x y := by
  unfold State.query
  rw [h.reach_correct]
  constructor
  · intro p
    have : G.SameSCC y (st.find y) := h.find_sameSCC y
    rw [Digraph.sameSCC_iff_mutualRefl] at this
    exact p.trans_refl this.2
  · intro p
    have : G.SameSCC y (st.find y) := h.find_sameSCC y
    rw [Digraph.sameSCC_iff_mutualRefl] at this
    exact p.trans_refl this.1

/-- Independence of the choice of roots: any two states satisfying the invariant for `G` answer all queries alike. -/
theorem query_root_independent {st' : State n} (h : Inv G st) (h' : Inv G st') (x y : Fin n) :
    st.query x y ↔ st'.query x y :=
  (h.query_correct x y).trans (h'.query_correct x y).symm

/-- The roots of the same SCC coincide as sets, for any two valid states. -/
theorem scc_root_independent {st' : State n} (h : Inv G st) (h' : Inv G st') (v : Fin n) :
    st.scc (st.find v) = st'.scc (st'.find v) := by
  rw [h.scc_correct, h'.scc_correct]

theorem reach_root_independent {st' : State n} (h : Inv G st) (h' : Inv G st') (v : Fin n) :
    st.reach (st.find v) = st'.reach (st'.find v) :=
  VSet.ext fun w => (h.reach_correct v w).trans (h'.reach_correct v w).symm

/-- The reachability relation among distinct roots. -/
@[expose] def _root_.SccReach.State.RootEdge (st : State n) (r s : Fin n) : Prop :=
  r ∈ st.dom ∧ s ∈ st.dom ∧ s ≠ r ∧ s ∈ st.reach r

/-- COR-3: the root reachability information is acyclic. -/
theorem rootEdge_acyclic (h : Inv G st) (r : Fin n) : ¬ Relation.TransGen st.RootEdge r r := by
  intro t
  have key : ∀ a b, st.RootEdge a b → G.Reaches a b ∧ ¬ G.SameSCC a b := by
    rintro a b ⟨ha, hb, hne, hr⟩
    refine ⟨?_, fun hs => hne ?_⟩
    · have := (h.reach_correct a b)
      rw [(h.dom_iff a).1 ha] at this
      exact this.1 hr
    · have e := (h.find_same a b).2 hs
      rw [(h.dom_iff a).1 ha, (h.dom_iff b).1 hb] at e
      exact e.symm
  exact (Digraph.transGen_reaches_not_back key t).2 (Digraph.sameSCC_refl G r)

end Inv

end

end SccReach
