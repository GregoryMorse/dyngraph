module
public import PositionMinimum

@[expose] public section

/-! Identify an adjacency-driven minimum-rank scan with the first hit in
the selected order. The order scans below appear only in specifications. -/
namespace DynamicLexBFS.FirstMinimum
open PositionMinimum
variable {α : Type} [DecidableEq α]

theorem find_rank (order : List α) (hn : order.Nodup) (P : α → Bool) (p : α)
    (hf : order.find? P = some p) : order.idxOf p = order.findIdx P := by
  have hp := List.mem_of_find?_eq_some hf
  have hlt := List.idxOf_lt_length_iff.mpr hp
  have hget : order[order.idxOf p]? = some p := by
    simp only [List.getElem?_eq_getElem hlt,List.getElem_idxOf]
  rw [List.find?_eq_getElem?_findIdx] at hf
  exact (List.Nodup.getElem?_inj hlt hn).mp (hget.trans hf.symm)

theorem find_le_rank (order : List α) (P : α → Bool) (v : α) (hv : P v = true) :
    order.findIdx P ≤ order.idxOf v := by
  change order.findIdx P ≤ order.findIdx (fun w => w == v)
  apply List.findIdx_le_findIdx
  intro w _ he
  have hw : w = v := eq_of_beq he
  simpa only [hw] using hv

theorem find_minimum (position : PositionStore.Store α) (order neighbors : List α) (P : α → Bool)
    (hp : PrefixVisited.Positions position order) (hn : order.Nodup)
    (he : ∀ v, v ∈ neighbors ↔ P v = true) :
    Minimum position neighbors ((order.find? P).bind position) := by
  cases hf : order.find? P with
  | none =>
    simp only [Option.bind,Minimum]
    intro v hv
    by_cases hm : v ∈ order
    · exact False.elim (((List.find?_eq_none.mp hf) v hm) ((he v).mp hv))
    · rw [hp v,ite_eq_right hm]
  | some p =>
    have hpm := List.mem_of_find?_eq_some hf
    have hpe := List.find?_some hf
    have hpp : position p = some (order.idxOf p+1) := by rw [hp p,ite_eq_left hpm]
    simp only [Option.bind,hpp,Minimum]
    refine ⟨⟨p,(he p).mpr hpe,hpp⟩,?_⟩
    intro v hv j hj
    have hm : v ∈ order := by
      by_cases hm : v ∈ order
      · exact hm
      · rw [hp v,ite_eq_right hm] at hj
        cases hj
    have hpos : position v = some (order.idxOf v+1) := by rw [hp v,ite_eq_left hm]
    have hij := Option.some.inj (hpos.symm.trans hj)
    have hmin := find_le_rank order P v ((he v).mp hv)
    rw [← find_rank order hn P p hf] at hmin
    omega

theorem scan_eq_find_rank (position : PositionStore.Store α) (order neighbors : List α) (P : α → Bool)
    (hp : PrefixVisited.Positions position order) (hn : order.Nodup)
    (he : ∀ v, v ∈ neighbors ↔ P v = true) :
    (scan position neighbors).1 = (order.find? P).bind position :=
  minimum_unique position neighbors _ _ (scan_correct position neighbors)
    (find_minimum position order neighbors P hp hn he)

end DynamicLexBFS.FirstMinimum
