module

public import SccReach.Proof.NuutilaRun
public import SccReach.Defs

/-! X03: the released `nuutila_reach_scc` as an oracle, and `Oracle.Good` for it. -/

namespace SccReach

public section

namespace Nuutila

open Classical

variable {n : Nat}

/-- The call data of `nuutila_reach_scc(succ, subg)` for a graph `H` and a vertex set `S`: `succ` lists the successors in
`H`, and `subg` is `S`. -/
@[expose] noncomputable def probOf (H : Digraph n) (S : VSet n) : Prob n where
  adj := fun u => (List.finRange n).filter (fun w => decide (H.Edge u w))
  inS := fun u => decide (u ∈ S)
  slen := sizeOf' (fun u => decide (u ∈ S))
  slen_ok := Or.inl rfl

theorem probOf_inS (H : Digraph n) (S : VSet n) (u : Fin n) : (probOf H S).inS u = true ↔ u ∈ S := by
  unfold probOf
  exact decide_eq_true_iff

/-- On a sub-graph of `S` the explored graph is the graph itself. -/
theorem probOf_gr (H : Digraph n) (S : VSet n) (hH : ∀ u w, H.Edge u w → u ∈ S ∧ w ∈ S) :
    (probOf H S).gr = H := by
  apply Digraph.ext
  intro u w
  rw [Prob.edge_iff, probOf_inS, probOf_inS]
  constructor
  · rintro ⟨_, _, hw⟩
    unfold probOf at hw
    have := (List.mem_filter.1 hw).2
    exact of_decide_eq_true this
  · intro he
    obtain ⟨hu, hw⟩ := hH u w he
    refine ⟨hu, hw, ?_⟩
    unfold probOf
    exact List.mem_filter.2 ⟨List.mem_finRange w, decide_eq_true he⟩

/-- The released `nuutila_reach_scc` as an oracle: `roots` are `sccs`, `comp` is `sccs[v]` and `subreach` is `reach[v]`. -/
@[expose] noncomputable def nuutilaOracle : Oracle n := fun H S =>
  { roots := VSet.ofPred fun r => (nuutila (probOf H S).adj (probOf H S).inS).rt r = true
    comp := fun r => VSet.ofPred fun w => (nuutila (probOf H S).adj (probOf H S).inS).comp r w = true
    subreach := fun r => VSet.ofPred fun t => (nuutila (probOf H S).adj (probOf H S).inS).rch r t = true }

/-- The released algorithm meets the contract `Oracle.Good` of erratum E10 (modulo the modelling of the explicit stack as a
recursion, see the report). -/
theorem nuutilaOracle_good : (nuutilaOracle (n := n)).Good := by
  have key : ∀ (G : Digraph n) (S : VSet n), Final (probOf (G.subGraph S) S)
      (nuutila (probOf (G.subGraph S) S).adj (probOf (G.subGraph S) S).inS) ∧
      (probOf (G.subGraph S) S).gr = G.subGraph S := fun G S => by
    refine ⟨nuutila_final _ rfl, probOf_gr _ _ fun u w he => ?_⟩
    have := (Digraph.edge_subGraph G S u w).1 he
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G S v hv
    obtain ⟨⟨f1, _⟩, _⟩ := key G S
    exact (probOf_inS _ _ v).1 (f1 v hv)
  · intro G S v v' hv hv' hs
    obtain ⟨⟨_, _, f3, _⟩, hg⟩ := key G S
    rw [← hg] at hs
    exact f3 v v' hv hv' hs
  · intro G S v hv w
    obtain ⟨⟨_, f2, _⟩, hg⟩ := key G S
    have := f2 v w hv
    rw [hg] at this
    exact this.trans (and_congr_left' (probOf_inS _ _ w))
  · intro G S w hw
    obtain ⟨⟨_, _, _, f4, _⟩, _⟩ := key G S
    exact f4 w ((probOf_inS _ _ w).2 hw)
  · intro G S v hv t
    obtain ⟨⟨_, _, _, _, f5⟩, hg⟩ := key G S
    have := f5 v t hv
    rw [hg] at this
    exact this

end Nuutila

end

end SccReach
