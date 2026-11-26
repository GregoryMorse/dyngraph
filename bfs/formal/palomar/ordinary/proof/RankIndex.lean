module
public import RankStore

@[expose] public section

/-! Coherence of the two direct indexing directions. -/
namespace DynamicLexBFS.RankIndex
variable {α : Type} [DecidableEq α]

theorem position_read (rank : RankStore.Store α) (position : PositionStore.Store α) (order : List α)
    (hr : RankStore.Model rank order) (hp : PrefixVisited.Positions position order)
    (v : α) (i : Nat) (hi : position v = some i) : rank i = some v := by
  rw [hp v] at hi
  split at hi
  next hv =>
    have he := Option.some.inj hi
    subst i
    rw [hr.2]
    have hlt := List.idxOf_lt_length_iff.mpr hv
    simp only [List.getElem?_eq_getElem hlt,List.getElem_idxOf]
  next => cases hi

theorem read_position (rank : RankStore.Store α) (position : PositionStore.Store α) (order : List α)
    (hr : RankStore.Model rank order) (hp : PrefixVisited.Positions position order) (hn : order.Nodup)
    (v : α) (i : Nat) (hi : rank i = some v) : position v = some i := by
  cases i with
  | zero => rw [hr.1] at hi; cases hi
  | succ i =>
    have hget : order[i]? = some v := (hr.2 i).symm.trans hi
    have hv := List.mem_of_getElem? hget
    have hlt := List.idxOf_lt_length_iff.mpr hv
    have hgetIndex : order[order.idxOf v]? = some v := by
      simp only [List.getElem?_eq_getElem hlt,List.getElem_idxOf]
    have he : order.idxOf v = i := (List.Nodup.getElem?_inj hlt hn).mp (hgetIndex.trans hget.symm)
    rw [hp v,ite_eq_left hv,he]

theorem lookup_iff (rank : RankStore.Store α) (position : PositionStore.Store α) (order : List α)
    (hr : RankStore.Model rank order) (hp : PrefixVisited.Positions position order) (hn : order.Nodup)
    (v : α) (i : Nat) : rank i = some v ↔ position v = some i :=
  ⟨read_position rank position order hr hp hn v i,position_read rank position order hr hp v i⟩

end DynamicLexBFS.RankIndex
