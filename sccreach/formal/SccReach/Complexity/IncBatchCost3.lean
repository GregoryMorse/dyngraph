module

public import SccReach.Complexity.IncBatchCost2
public import SccReach.Complexity.LoopsCost

/-! X19, cost, part 3: the merge loop of the repaired `do_inc_batch_reach_scc` costs `O(n^2)` over the whole batch.

One iteration (`incStepC`): one unit for the iteration, `1 + |sccs[w]|` per absorbed member `w`, `|subreach[v]|` for
`reach[v] |= subreach[v]` and `1 + |sccs[z]|` per alive `z` in `subreach[v]` (`reach[v] |= sccs[z]`; the released union
`reach[v] |= reach[z]` is gone, it cost `O(n^3)` on a path and is redundant: the node set is closed under successors).
The alive components have disjoint members (`IM.scc_disj`), so one iteration costs at most `1 + 6 n`, the whole loop at most
`n (1 + 6 n)`. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

section disj

variable {G1 G Gin : Digraph n} {st1 : State n} {S0 : VSet n} {sub : SubResult n} {lw : Fin n → List (Fin n)}

/-- The alive components of the merge loop are disjoint. -/
theorem IM.scc_disj (c : Stage G1 G st1 S0 (Gin.subGraph S0)) (hok : SubOK Gin S0 sub)
    {done : List (Fin n)} {s : State n} (h : IM G st1 sub done s) (hdone : ∀ v, v ∈ done → v ∈ sub.roots)
    (r r' t : Fin n) (hr : r ∈ s.dom) (hr' : r' ∈ s.dom) (ht : t ∈ s.scc r) (ht' : t ∈ s.scc r') : r = r' := by
  have key : ∀ r, r ∈ s.dom → t ∈ s.scc r → (r ∈ done ∧ st1.find t ∈ sub.comp r) ∨ (r ∉ done ∧ st1.find t = r) := by
    intro r hr ht
    by_cases hrd : r ∈ done
    · exact Or.inl ⟨hrd, (h.scc_done r hrd t).1 ht⟩
    · right
      refine ⟨hrd, ?_⟩
      rw [h.scc_rest r hrd] at ht
      exact (c.inv1.scc_eq r ((h.dom r).1 hr).1 t).1 ht
  rcases key r hr ht with ⟨hd, hc⟩ | ⟨hd, hc⟩ <;> rcases key r' hr' ht' with ⟨hd', hc'⟩ | ⟨hd', hc'⟩
  · exact hok.comp_unique (hdone r hd) (hdone r' hd') hc hc'
  · rw [hc'] at hc
    exact absurd (((h.dom r').1 hr').2 r hd hc ▸ hd) hd'
  · rw [hc] at hc'
    exact absurd (((h.dom r).1 hr).2 r' hd' hc' ▸ hd') hd
  · exact hc.symm.trans hc'

/-- The members of the group of an unprocessed root are alive. -/
theorem IM.alive_comp (c : Stage G1 G st1 S0 (Gin.subGraph S0)) (hok : SubOK Gin S0 sub)
    {done : List (Fin n)} {s : State n} (h : IM G st1 sub done s) (hdone : ∀ v, v ∈ done → v ∈ sub.roots)
    {v : Fin n} (hv : v ∈ sub.roots) (hvd : v ∉ done) {u : Fin n} (hu : u ∈ sub.comp v) : u ∈ s.dom :=
  (h.dom u).2 ⟨c.S0dom _ (hok.comp_sub hv hu), fun v0 hv0 hc =>
    absurd (hok.comp_unique (hdone v0 hv0) hv hc hu ▸ hv0) hvd⟩

end disj

namespace Complexity

theorem sum_scc_card_le {G : Digraph n} {s : State n} {V : VSet n}
    (hd : ∀ w w' t, w ∈ V → w' ∈ V → t ∈ s.scc w → t ∈ s.scc w' → w = w') :
    sumOver V (fun w => (s.scc w).card) ≤ n := by
  have h := sumOver_disjoint V s.scc (fun _ => 1) hd
  have hc : ∀ r, sumOver (s.scc r) (fun _ => 1) = (s.scc r).card := fun r => (Digraph.card_eq_sum _).symm
  rw [show (fun r => sumOver (s.scc r) (fun _ => 1)) = fun r => (s.scc r).card from funext hc] at h
  have h2 : ((List.finRange n).map fun _ => 1).sum = n := by
    rw [Digraph.sum_const, List.length_finRange, Nat.mul_one]
  omega

end Complexity

/-- The units of one iteration of the merge loop. -/
@[expose] noncomputable def incStepC (sub : SubResult n) (lw : Fin n → List (Fin n)) (s : State n) (v : Fin n) : Nat :=
  1 + ((lw v).map fun w => 1 + (s.scc w).card).sum + (sub.subreach v).card +
    sumOver (sub.subreach v) (fun z => 1 + if z ∈ s.dom then (s.scc z).card else 0)

/-- The merge loop with its units. -/
@[expose] noncomputable def incMergeC (sub : SubResult n) (lw : Fin n → List (Fin n)) :
    List (Fin n) → State n → State n × Nat
  | [], s => (s, 0)
  | v :: l, s =>
    let r := incMergeC sub lw l (incStep sub lw s v)
    (r.1, incStepC sub lw s v + r.2)

theorem incMergeC_fst (sub : SubResult n) (lw : Fin n → List (Fin n)) :
    ∀ (l : List (Fin n)) (s : State n), (incMergeC sub lw l s).1 = l.foldl (incStep sub lw) s
  | [], s => rfl
  | v :: l, s => by
    unfold incMergeC
    simp only [List.foldl_cons]
    exact incMergeC_fst sub lw l _

section cost

variable {G1 G Gin : Digraph n} {st1 : State n} {S0 : VSet n} {sub : SubResult n} {lw : Fin n → List (Fin n)}

theorem IM.stepC_le (c : Stage G1 G st1 S0 (Gin.subGraph S0)) (hok : SubOK Gin S0 sub)
    (hlw : ∀ v, v ∈ sub.roots → (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ sub.comp v ∧ w ≠ v)
    {done : List (Fin n)} {s : State n} (h : IM G st1 sub done s) (hdone : ∀ v, v ∈ done → v ∈ sub.roots)
    {v : Fin n} (hv : v ∈ sub.roots) (hvd : v ∉ done) : incStepC sub lw s v ≤ 1 + 6 * n := by
  obtain ⟨hnd, hmem⟩ := hlw v hv
  -- the absorbed members
  have a1 : ((lw v).map fun w => 1 + (s.scc w).card).sum ≤ n + n := by
    have e : ((lw v).map fun w => 1 + (s.scc w).card).sum = (lw v).length + ((lw v).map fun w => (s.scc w).card).sum := by
      rw [Amort.lsum_add (lw v) (fun _ => 1) (fun w => (s.scc w).card), Digraph.sum_const, Nat.mul_one]
    have hl : (lw v).length ≤ n := Complexity.list_len_le_n _ hnd
    have hV := Complexity.lsum_eq_sumOver' (fun w => (s.scc w).card) (lw v) (VSet.ofPred fun w => w ∈ lw v) hnd
      (fun u => by simp [VSet.mem_ofPred])
    have hb := Complexity.sum_scc_card_le (G := G) (s := s) (V := VSet.ofPred fun w => w ∈ lw v)
      (fun w w' t hw hw' ht ht' => IM.scc_disj c hok h hdone w w' t
        (IM.alive_comp c hok h hdone hv hvd ((hmem w).1 (VSet.mem_ofPred.1 hw)).1)
        (IM.alive_comp c hok h hdone hv hvd ((hmem w').1 (VSet.mem_ofPred.1 hw')).1) ht ht')
    omega
  have a2 : (sub.subreach v).card ≤ n := VSet.card_le _
  -- the alive components reached
  have a3 : sumOver (sub.subreach v) (fun z => 1 + if z ∈ s.dom then (s.scc z).card else 0) ≤ n + n := by
    rw [Complexity.sumOver_add]
    have b1 : sumOver (sub.subreach v) (fun _ => 1) ≤ n * 1 := Complexity.sumOver_le_const _ _ 1 (fun _ => Nat.le_refl _)
    have b2 : sumOver (sub.subreach v) (fun z => if z ∈ s.dom then (s.scc z).card else 0) ≤ n := by
      have e : sumOver (sub.subreach v) (fun z => if z ∈ s.dom then (s.scc z).card else 0) =
          sumOver (VSet.ofPred fun z => z ∈ sub.subreach v ∧ z ∈ s.dom) (fun z => (s.scc z).card) := by
        unfold sumOver
        congr 1
        apply List.map_congr_left
        intro z _
        by_cases h1 : z ∈ sub.subreach v <;> by_cases h2 : z ∈ s.dom <;> simp [h1, h2, VSet.mem_ofPred]
      rw [e]
      exact Complexity.sum_scc_card_le (G := G) (s := s) (fun w w' t hw hw' ht ht' =>
        IM.scc_disj c hok h hdone w w' t (VSet.mem_ofPred.1 hw).2 (VSet.mem_ofPred.1 hw').2 ht ht')
    omega
  unfold incStepC
  omega

theorem incMerge_cost (c : Stage G1 G st1 S0 (Gin.subGraph S0)) (hok : SubOK Gin S0 sub)
    (hlw : ∀ v, v ∈ sub.roots → (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ sub.comp v ∧ w ≠ v) :
    ∀ (todo done : List (Fin n)) (s : State n), todo.Nodup → (∀ v, v ∈ todo → v ∈ sub.roots ∧ v ∉ done) →
      (∀ v, v ∈ done → v ∈ sub.roots) → IM G st1 sub done s →
      (incMergeC sub lw todo s).2 ≤ todo.length * (1 + 6 * n) := by
  intro todo
  induction todo with
  | nil => intro done s _ _ _ _; simp [incMergeC]
  | cons v todo ih =>
    intro done s hnd htodo hdone h
    have hv := htodo v List.mem_cons_self
    have h1 := h.step c hok hlw hdone hv.1 hv.2
    have hnd' := List.nodup_cons.1 hnd
    have := ih (done ++ [v]) (incStep sub lw s v) hnd'.2 (fun w hw => by
        refine ⟨(htodo w (List.mem_cons_of_mem _ hw)).1, fun hh => ?_⟩
        rcases List.mem_append.1 hh with hh | hh
        · exact (htodo w (List.mem_cons_of_mem _ hw)).2 hh
        · exact hnd'.1 ((List.mem_singleton.1 hh) ▸ hw))
      (fun w hw => by
        rcases List.mem_append.1 hw with hw | hw
        · exact hdone w hw
        · exact (List.mem_singleton.1 hw) ▸ hv.1) h1
    have hs := IM.stepC_le c hok hlw h hdone hv.1 hv.2
    unfold incMergeC
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end cost

end

end SccReach
