module
public import LevelUpdate

@[expose] public section

/-! The endpoint keys form the actual consecutive BFS levels. Their order
and absence of gaps are derived from shortest paths in the computed graph. -/
namespace DynamicLexBFS.LevelShape
open Completion Relabel ActualDistances
variable {α : Type} [DecidableEq α]

theorem labels_sorted (E : α → α → Bool) (r : α) (V order : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V order state) (hr : r ∈ V) (hn : V.Nodup) :
    (order.map (LevelValues.level state)).Pairwise (fun a b => a ≤ b) := by
  apply List.pairwise_map.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hh := LevelValues.monotone E r V order state hm hr hn i j (by omega) hj
  simpa only [position_eq order r i hi,position_eq order r j hj] using hh

theorem every_level (E : α → α → Bool) (r : α) (V order : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V order state) (hr : r ∈ V) (hn : V.Nodup) :
    ∀ v ∈ order, ∀ k, k ≤ LevelValues.level state v →
      ∃ w, w ∈ order ∧ LevelValues.level state w = k := by
  have hshort := LevelValues.shortest E r V order state hm
  have hzero := LevelValues.root_zero E r V order state hm
  have hmain : ∀ n, ∀ v ∈ order, LevelValues.level state v = n → ∀ k, k ≤ n →
      ∃ w, w ∈ order ∧ LevelValues.level state w = k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hv hvn k hk
      by_cases he : k = n
      · exact ⟨v,hv,hvn.trans he.symm⟩
      · have hvr : v ≠ r := by
          intro hh
          subst v
          rw [hzero] at hvn
          omega
        obtain ⟨p,hp,hlevel⟩ := parent_distance E r V order (LevelValues.level state) hr hn
          hm.core.core.rooted hshort v hv hvr
        have hpm : p ∈ order := by
          apply List.mem_of_find?_eq_some
          simpa only [ParentState.first,ite_eq_right hvr] using hp
        exact ih (LevelValues.level state p) (by omega) p hpm rfl k (by omega)
  intro v hv k hk
  exact hmain (LevelValues.level state v) v hv rfl k hk

theorem dense_endpoints (E : α → α → Bool) (r last : α) (V pre : List α)
    (state : LevelCore.State α) (hm : LevelCore.Model E r V (pre ++ [last]) state)
    (hr : r ∈ V) (hn : V.Nodup) (k : Nat) :
    k < state.bounds.height ↔ ∃ i, state.bounds.ends k = some i := by
  let levels := LevelValues.level state.base.base
  have hheight : state.bounds.height = levels last+1 := by
    have hh := hm.bounds.2
    simpa only [List.map_append,List.map_cons,List.map_nil,LevelEnds.height_append] using hh
  constructor
  · intro hk
    have hle : k ≤ levels last := by omega
    obtain ⟨v,hv,hvk⟩ := every_level E r V (pre ++ [last]) state.base.base hm.core.core hr hn
      last (by simp) k hle
    have hmem : k ∈ (pre ++ [last]).map levels := List.mem_map.mpr ⟨v,hv,hvk⟩
    rw [hm.bounds.1 k,LevelEnds.endpoint,ite_eq_left hmem]
    exact ⟨_,rfl⟩
  · rintro ⟨i,hi⟩
    have hmem : k ∈ (pre ++ [last]).map levels := by
      by_cases hh : k ∈ (pre ++ [last]).map levels
      · exact hh
      · rw [hm.bounds.1 k,LevelEnds.endpoint,ite_eq_right hh] at hi
        cases hi
    obtain ⟨v,hv,hvk⟩ := List.mem_map.mp hmem
    have hle : levels v ≤ levels last := by
      rcases List.mem_append.mp hv with hp | hp
      · exact LevelValues.prefix_le_pivot E r last V pre [] state.base.base hm.core.core hr hn v hp
      · have he := List.mem_singleton.mp hp
        simp only [he,Nat.le_refl]
    rw [hvk] at hle
    omega

end DynamicLexBFS.LevelShape
