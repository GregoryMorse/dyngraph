module
public import FirstMinimum

@[expose] public section

/-! Compute the first selected predecessor by incoming adjacency and
the two maintained order indices, without scanning the selected order. -/
namespace DynamicLexBFS.IndexedParent
open Completion ActualDistances
variable {α : Type} [DecidableEq α]

def compute (position : PositionStore.Store α) (rank : RankStore.Store α)
    (neighbors : List α) (r v : α) : Option α × Nat :=
  if v = r then (none,1) else
    let found := PositionMinimum.scan position neighbors
    (found.1.bind rank,found.2+3)

theorem correct_cost (E : α → α → Bool) (r v : α) (order neighbors : List α)
    (position : PositionStore.Store α) (rank : RankStore.Store α)
    (hp : PrefixVisited.Positions position order) (hrank : RankStore.Model rank order)
    (hn : order.Nodup) (he : ∀ p, p ∈ neighbors ↔ E p v = true) :
    (compute position rank neighbors r v).1 = ParentState.first E r order v ∧
      (compute position rank neighbors r v).2 ≤ 4*neighbors.length+3 := by
  by_cases hv : v = r
  · simp only [compute,ite_eq_left hv,ParentState.first]
    refine ⟨True.intro,?_⟩
    omega
  · have hs := FirstMinimum.scan_eq_find_rank position order neighbors (fun p => E p v) hp hn he
    simp only [compute,ite_eq_right hv,ParentState.first,hs,PositionMinimum.scan_charge]
    refine ⟨?_,Nat.le_refl _⟩
    cases hf : order.find? (fun p => E p v) with
    | none => rfl
    | some p =>
      have hm := List.mem_of_find?_eq_some hf
      have hi : position p = some (order.idxOf p+1) := by rw [hp p,ite_eq_left hm]
      simpa only [Option.bind,hi] using RankIndex.position_read rank position order hrank hp p _ hi

theorem bfs_parent (E : α → α → Bool) (r v : α) (V order neighbors : List α)
    (position : PositionStore.Store α) (rank : RankStore.Store α) (d : α → Nat)
    (hp : PrefixVisited.Positions position order) (hrank : RankStore.Model rank order)
    (he : ∀ p, p ∈ neighbors ↔ E p v = true) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order) (hd : ShortestOn E r order d) (hv : v ∈ order) (hvr : v ≠ r) :
    ∃ p, (compute position rank neighbors r v).1 = some p ∧ d v = d p+1 ∧
      (compute position rank neighbors r v).2 ≤ 4*neighbors.length+3 := by
  have hc := correct_cost E r v order neighbors position rank hp hrank ho.2.1 he
  obtain ⟨p,hp,hlevel⟩ := parent_distance E r V order d hr hn ho hd v hv hvr
  exact ⟨p,hc.1.trans hp,hlevel,hc.2⟩

end DynamicLexBFS.IndexedParent
