module

public import SccReach.Defs

/-! `simpleOracle` meets the contract of `nuutilaReachSCC` (R25, E10). -/

namespace SccReach

public section

open Classical

namespace Digraph

variable {n : Nat}

/-- Paths in `G.subGraph S` stay inside `S`. -/
theorem subGraph_reaches_mem (G : Digraph n) (S : VSet n) {u v : Fin n} (p : (G.subGraph S).Reaches u v) : v ∈ S := by
  induction p with
  | edge e => exact ((edge_subGraph G S _ _).1 e).2.2
  | tail _ e _ => exact ((edge_subGraph G S _ _).1 e).2.2

theorem subGraph_sameSCC_mem (G : Digraph n) (S : VSet n) {v u : Fin n} (hv : v ∈ S)
    (h : (G.subGraph S).SameSCC v u) : u ∈ S := by
  rcases h with rfl | ⟨p, _⟩
  · exact hv
  · exact subGraph_reaches_mem G S p

end Digraph

theorem simpleOracle_good {n : Nat} : Oracle.Good (simpleOracle : Oracle n) where
  roots_sub := fun G S v h => h.1
  roots_unique := fun G S v v' hv hv' hs => by
    have := Digraph.rootOf_eq hs
    rw [hv.2, hv'.2] at this
    exact this
  comp_eq := fun G S v hv w => Iff.rfl
  cover := by
    intro G S w hw
    let H := G.subGraph S
    have hsc : H.SameSCC w (H.rootOf w) := Digraph.rootOf_mem H w
    have hrS : H.rootOf w ∈ S := Digraph.subGraph_sameSCC_mem G S hw hsc
    have hroot : H.rootOf (H.rootOf w) = H.rootOf w :=
      Digraph.rootOf_eq (Digraph.sameSCC_symm hsc)
    exact ⟨H.rootOf w, ⟨hrS, hroot⟩, hw, Digraph.sameSCC_symm hsc⟩
  subreach_eq := fun G S v hv t => Iff.rfl

end

end SccReach
