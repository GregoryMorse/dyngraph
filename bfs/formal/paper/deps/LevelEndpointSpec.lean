module
public import LevelShape

@[expose] public section

/-! The stored cumulative counts are actual last positions, with every
earlier position at most that level and every later position above it. -/
namespace DynamicLexBFS.LevelEndpointSpec
open Relabel LevelEnds

theorem threshold_position (labels : List Nat) (hs : labels.Pairwise (fun a b => a ≤ b))
    (k i : Nat) (hi : i < labels.length) :
    labels[i] ≤ k ↔ i < (labels.filter (fun j => decide (j ≤ k))).length := by
  induction labels generalizing i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons a tail ih =>
    have hp := List.pairwise_cons.mp hs
    by_cases ha : a ≤ k
    · cases i with
      | zero => simp [ha]
      | succ i =>
        have hit : i < tail.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi
        simpa only [List.getElem_cons_succ,List.filter_cons,decide_eq_true ha,ite_true,List.length_cons,
          Nat.succ_lt_succ_iff] using ih hp.2 i hit
    · have hall : ∀ j ∈ a :: tail, k < j := by
        intro j hj
        rcases List.mem_cons.mp hj with he | ht
        · omega
        · have hh := hp.1 j ht
          omega
      have hf : (a :: tail).filter (fun j => decide (j ≤ k)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro j hj
        have hh := List.mem_filter.mp hj
        have hb := hall j hh.1
        have hle : j ≤ k := by simpa only [decide_eq_true_eq] using hh.2
        omega
      have hb := hall _ (List.getElem_mem hi)
      rw [hf]
      simp only [List.length_nil,Nat.not_lt_zero,iff_false]
      omega

theorem endpoint_position (labels : List Nat) (hs : labels.Pairwise (fun a b => a ≤ b))
    (k i : Nat) (he : endpoint labels k = some i) :
    0 < i ∧ i ≤ labels.length ∧ position labels 0 (i-1) = k ∧
      ∀ j, j < labels.length → (position labels 0 j ≤ k ↔ j < i) := by
  have hk : k ∈ labels := by
    by_cases hh : k ∈ labels
    · exact hh
    · simp only [endpoint,ite_eq_right hh] at he
      cases he
  have hcount : (labels.filter (fun j => decide (j ≤ k))).length = i := by
    exact Option.some.inj (by simpa only [endpoint,ite_eq_left hk] using he)
  obtain ⟨j,hj,hjk⟩ := List.mem_iff_getElem.mp hk
  have hjbefore : j < i := by
    rw [← hcount]
    exact (threshold_position labels hs k j hj).mp (by omega)
  have hibound : i ≤ labels.length := by
    rw [← hcount]
    exact List.length_filter_le _ _
  have himinus : i-1 < labels.length := by omega
  have hlastLe : labels[i-1] ≤ k := by
    apply (threshold_position labels hs k (i-1) himinus).mpr
    omega
  have hkLe : k ≤ labels[i-1] := by
    by_cases heq : j = i-1
    · subst j
      omega
    · have hmono := (List.pairwise_iff_getElem.mp hs) j (i-1) hj himinus (by omega)
      omega
  refine ⟨by omega,hibound,?_,?_⟩
  · rw [position_eq labels 0 (i-1) himinus]
    omega
  · intro q hq
    rw [position_eq labels 0 q hq,← hcount]
    exact threshold_position labels hs k q hq

variable {α : Type} [DecidableEq α]

theorem stored_endpoint (E : α → α → Bool) (r : α) (V order : List α)
    (state : LevelCore.State α) (hm : LevelCore.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (k i : Nat) (he : state.bounds.ends k = some i) :
    0 < i ∧ i ≤ order.length ∧
      LevelValues.level state.base.base (position order r (i-1)) = k ∧
      ∀ j, j < order.length → (LevelValues.level state.base.base (position order r j) ≤ k ↔ j < i) := by
  let levels := LevelValues.level state.base.base
  have hlabels := LevelShape.labels_sorted E r V order state.base.base hm.core.core hr hn
  have hh := endpoint_position (order.map levels) hlabels k i ((hm.bounds.1 k).symm.trans he)
  have hibound : i ≤ order.length := by simpa only [List.length_map] using hh.2.1
  have hmap : ∀ j, j < order.length → position (order.map levels) 0 j = levels (position order r j) := by
    intro j hj
    simp only [position_eq order r j hj,position_eq (order.map levels) 0 j (by simpa using hj),List.getElem_map]
  refine ⟨hh.1,hibound,?_,?_⟩
  · have hlast := hh.2.2.1
    rw [hmap (i-1) (by omega)] at hlast
    exact hlast
  · intro j hj
    have hboundary := hh.2.2.2 j (by simpa using hj)
    rw [hmap j hj] at hboundary
    exact hboundary

end DynamicLexBFS.LevelEndpointSpec
