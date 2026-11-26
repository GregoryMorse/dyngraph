module

public import SccReach.Proof.NuutilaMach
public import SccReach.Proof.NuutilaOracle

/-! X03b: the contract for the call shapes of the released code: `nuutila_reach_scc(succ, subg)` with the full successor map
and a vertex set (lines 159, 332 of `sccreach.py`), and `nuutila_reach_scc(succ)` (`subg is None`), for the iterative
machine, whatever the order of the keys of `succ`. -/

namespace SccReach

public section

namespace Nuutila

open Classical

variable {n : Nat}

/-- The answer read off a final state: `sccs`, `sccs[v]`, `reach[v]`. -/
@[expose] def subResultOf (st : NSt n) : SubResult n where
  roots := VSet.ofPred fun r => st.rt r = true
  comp := fun r => VSet.ofPred fun w => st.comp r w = true
  subreach := fun r => VSet.ofPred fun t => st.rch r t = true

/-- The five clauses of `Oracle.Good` for one answer `r` on the graph `H` and the vertex set `S`. -/
@[expose] def SubGood (H : Digraph n) (S : VSet n) (r : SubResult n) : Prop :=
  (∀ v, v ∈ r.roots → v ∈ S) ∧
  (∀ v v', v ∈ r.roots → v' ∈ r.roots → H.SameSCC v v' → v = v') ∧
  (∀ v, v ∈ r.roots → ∀ w, w ∈ r.comp v ↔ w ∈ S ∧ H.SameSCC v w) ∧
  (∀ w, w ∈ S → ∃ v, v ∈ r.roots ∧ w ∈ r.comp v) ∧
  (∀ v, v ∈ r.roots → ∀ t, t ∈ r.subreach v ↔ H.Reaches v t)

theorem Oracle.good_iff (O : Oracle n) :
    O.Good ↔ ∀ (G : Digraph n) (S : VSet n), SubGood (G.subGraph S) S (O (G.subGraph S) S) :=
  ⟨fun h G S => ⟨h.roots_sub G S, h.roots_unique G S, h.comp_eq G S, h.cover G S, h.subreach_eq G S⟩,
   fun h => ⟨fun G S => (h G S).1, fun G S => (h G S).2.1, fun G S => (h G S).2.2.1,
     fun G S => (h G S).2.2.2.1, fun G S => (h G S).2.2.2.2⟩⟩

theorem subGood_of_final {P : Prob n} {H : Digraph n} {S : VSet n} (hg : P.gr = H)
    (hS : ∀ u, P.inS u = true ↔ u ∈ S) {st : NSt n} (hf : Final P st) : SubGood H S (subResultOf st) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf
  rw [hg] at f2 f3 f5
  refine ⟨fun v hv => (hS v).1 (f1 v hv), fun v v' hv hv' hs => f3 v v' hv hv' hs, fun v hv w => ?_,
    fun w hw => f4 w ((hS w).2 hw), fun v hv t => f5 v t hv⟩
  exact (f2 v w hv).trans (and_congr_left' (hS w))

/-- The data of the call `nuutila_reach_scc(succ, subg)`. -/
@[expose] noncomputable def probCall (adj : Fin n → List (Fin n)) (S : VSet n) : Prob n where
  adj := adj
  inS := fun u => decide (u ∈ S)
  slen := sizeOf' (fun u => decide (u ∈ S))
  slen_ok := Or.inl rfl

/-- The data of the call `nuutila_reach_scc(succ)` (`subg is None`): every vertex is in, and `len(subg)` is never equal. -/
@[expose] def probNone (adj : Fin n → List (Fin n)) : Prob n where
  adj := adj
  inS := fun _ => true
  slen := n + 1
  slen_ok := Or.inr (Nat.lt_succ_self n)

theorem probCall_gr (G : Digraph n) (S : VSet n) (adj : Fin n → List (Fin n)) (hadj : ∀ u w, w ∈ adj u ↔ G.Edge u w) :
    (probCall adj S).gr = G.subGraph S := by
  apply Digraph.ext
  intro u w
  rw [Prob.edge_iff, Digraph.edge_subGraph]
  show (decide (u ∈ S) = true ∧ decide (w ∈ S) = true ∧ w ∈ adj u) ↔ _
  rw [decide_eq_true_iff, decide_eq_true_iff, hadj]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨c, a, b⟩
  · rintro ⟨c, a, b⟩; exact ⟨a, b, c⟩

theorem probNone_gr (G : Digraph n) (adj : Fin n → List (Fin n)) (hadj : ∀ u w, w ∈ adj u ↔ G.Edge u w) :
    (probNone adj).gr = G := by
  apply Digraph.ext
  intro u w
  rw [Prob.edge_iff]
  show (true = true ∧ true = true ∧ w ∈ adj u) ↔ _
  rw [hadj]
  exact ⟨fun h => h.2.2, fun h => ⟨rfl, rfl, h⟩⟩

/-- The released iterative `nuutila_reach_scc(succ, subg)` halts, and every halting run meets the contract of `Oracle.Good`
for the sub-graph `G.subGraph S`, whatever the order of the keys of `succ`. -/
theorem released_call_good (G : Digraph n) (S : VSet n) (adj : Fin n → List (Fin n))
    (hadj : ∀ u w, w ∈ adj u ↔ G.Edge u w) (order : List (Fin n)) (hord : ∀ u, u ∈ order) :
    (∃ st', IterRun (probCall adj S) order (NSt.init n) st') ∧
      ∀ st', IterRun (probCall adj S) order (NSt.init n) st' → SubGood (G.subGraph S) S (subResultOf st') := by
  obtain ⟨hex, hfin⟩ := iter_final (P := probCall adj S) order hord
  exact ⟨hex, fun st' h => subGood_of_final (probCall_gr G S adj hadj) (fun u => decide_eq_true_iff) (hfin st' h)⟩

/-- The same for `nuutila_reach_scc(succ)` without `subg`: the contract on the whole graph. -/
theorem released_call_good_none (G : Digraph n) (adj : Fin n → List (Fin n))
    (hadj : ∀ u w, w ∈ adj u ↔ G.Edge u w) (order : List (Fin n)) (hord : ∀ u, u ∈ order) :
    (∃ st', IterRun (probNone adj) order (NSt.init n) st') ∧
      ∀ st', IterRun (probNone adj) order (NSt.init n) st' → SubGood G VSet.univ (subResultOf st') := by
  obtain ⟨hex, hfin⟩ := iter_final (P := probNone adj) order hord
  exact ⟨hex, fun st' h => subGood_of_final (probNone_gr G adj hadj) (fun u => ⟨fun _ => trivial, fun _ => rfl⟩)
    (hfin st' h)⟩

/-- The oracle `nuutilaOracle` is the output of the iterative machine on the adjacency lists of `H` (keys in order). -/
theorem iter_eq_model (H : Digraph n) (S : VSet n) {st' : NSt n}
    (h : IterRun (probOf H S) (List.finRange n) (NSt.init n) st') :
    st' = nuutila (probOf H S).adj (probOf H S).inS := by
  have hex := iterRun_exists (P := probOf H S) (List.finRange n) (NSt.init n) (Or.inl ⟨GInv.init _, rfl, rfl⟩)
  rw [← hex.unique h]
  rfl

end Nuutila

end

end SccReach
