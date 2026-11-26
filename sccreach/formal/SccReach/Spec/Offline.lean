module

public import SccReach.Spec.State

/-! The canonical offline state, the empty-graph state, and the semantics of the query on a vertex (R15, E09). -/

namespace SccReach

public section

open Classical

namespace Digraph

variable {n : Nat}

/-- A canonical representative of the SCC of `v` (chosen by `Classical.epsilon`; equal for vertices of one SCC). -/
noncomputable def rootOf (G : Digraph n) (v : Fin n) : Fin n :=
  @Classical.epsilon (Fin n) ⟨v⟩ (G.sccOf v)

theorem rootOf_mem (G : Digraph n) (v : Fin n) : G.rootOf v ∈ G.sccOf v :=
  @Classical.epsilon_spec (Fin n) (G.sccOf v) ⟨v, mem_sccOf_self G v⟩

theorem rootOf_eq {G : Digraph n} {v w : Fin n} (h : G.SameSCC v w) : G.rootOf v = G.rootOf w := by
  have key : ∀ (a b : Nonempty (Fin n)) (p q : Fin n → Prop), p = q →
      @Classical.epsilon _ a p = @Classical.epsilon _ b q := by
    intro a b p q hpq; subst hpq; rfl
  exact key _ _ _ _ (sccOf_eq_of_sameSCC h)

end Digraph

/-- The offline state: roots by `rootOf`, exact components and reachability. -/
noncomputable def offline {n : Nat} (G : Digraph n) : State n where
  find := G.rootOf
  dom := VSet.ofPred fun r => G.rootOf r = r
  scc := fun r => G.sccOf r
  reach := fun r => VSet.ofPred fun w => G.Reaches r w

theorem offline_inv {n : Nat} (G : Digraph n) : Inv G (offline G) where
  root_idem := fun v => by
    have h : G.SameSCC (G.rootOf v) v :=
      Digraph.sameSCC_symm (Digraph.rootOf_mem G v)
    exact Digraph.rootOf_eq h
  dom_iff := fun r => Iff.rfl
  find_same := fun v w => by
    constructor
    · intro h
      have hv := Digraph.rootOf_mem G v
      have hw := Digraph.rootOf_mem G w
      change G.rootOf v = G.rootOf w at h
      rw [h] at hv
      exact Digraph.sameSCC_trans hv (Digraph.sameSCC_symm hw)
    · exact Digraph.rootOf_eq
  scc_eq := fun r hr w => by
    change G.SameSCC r w ↔ G.rootOf w = r
    change G.rootOf r = r at hr
    constructor
    · intro h
      exact (Digraph.rootOf_eq h).symm.trans hr
    · intro h
      have hw := Digraph.rootOf_mem G w
      change G.SameSCC w (G.rootOf w) at hw
      rw [h] at hw
      exact Digraph.sameSCC_symm hw
  reach_eq := fun r hr w => by
    change G.Reaches r w ↔ ∃ v, G.rootOf v = r ∧ G.Reaches v w
    change G.rootOf r = r at hr
    constructor
    · intro p; exact ⟨r, hr, p⟩
    · rintro ⟨v, hv, p⟩
      have h : G.SameSCC v r := by
        have := Digraph.rootOf_mem G v
        change G.SameSCC v (G.rootOf v) at this
        rw [hv] at this
        exact this
      rw [Digraph.sameSCC_iff_mutualRefl] at h
      exact h.2.trans_reaches p

/-- Every digraph has a valid state. -/
theorem exists_inv {n : Nat} (G : Digraph n) : ∃ st : State n, Inv G st := ⟨offline G, offline_inv G⟩

/-- The empty-graph state: every vertex is a singleton component with empty reach. -/
@[expose] def State.initial (n : Nat) : State n where
  find := id
  dom := VSet.univ
  scc := fun r => {r}
  reach := fun _ => ∅

theorem Digraph.not_reaches_empty {n : Nat} (x y : Fin n) : ¬ (Digraph.empty : Digraph n).Reaches x y := by
  intro p
  induction p with
  | edge e => exact e
  | tail _ e _ => exact e

theorem initial_inv (n : Nat) : Inv (Digraph.empty : Digraph n) (State.initial n) where
  root_idem := fun _ => rfl
  dom_iff := fun r => ⟨fun _ => rfl, fun _ => trivial⟩
  find_same := fun v w => by
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨p, _⟩)
      · exact h
      · exact absurd p (Digraph.not_reaches_empty v w)
  scc_eq := fun r _ w => by
    change w = r ↔ w = r
    exact Iff.rfl
  reach_eq := fun r _ w => by
    constructor
    · intro h; exact absurd h id
    · rintro ⟨v, _, p⟩; exact absurd p (Digraph.not_reaches_empty v w)

namespace Inv

variable {n : Nat} {G : Digraph n} {st : State n}

/-- E09: the query on a single vertex answers whether the vertex lies on a cycle, not `true`. -/
theorem query_self_iff (h : Inv G st) (x : Fin n) : st.query x x ↔ G.Nontrivial x :=
  h.query_correct x x

end Inv

/-- E09, the reflexive reading fails: on a single vertex without edges the query is `false`,
although `x ->* x` holds with paths of length `>= 0`. -/
theorem query_reflexive_reading_fails :
    ∃ (G : Digraph 1) (st : State 1), Inv G st ∧ ¬ st.query 0 0 ∧ G.ReachesRefl 0 0 :=
  ⟨Digraph.empty, State.initial 1, initial_inv 1,
    fun h => (Digraph.not_reaches_empty 0 0) (((initial_inv 1).query_correct 0 0).1 h),
    Digraph.ReachesRefl.refl _ 0⟩

end

end SccReach
