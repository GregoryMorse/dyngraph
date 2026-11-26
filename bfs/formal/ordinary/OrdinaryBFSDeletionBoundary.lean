module
public import OrdinaryBFSDeletionStoredLevels
public import OrdinaryBFSDeletionControl
public import OrdinaryBFSInsertionLabels

@[expose] public section

set_option autoImplicit false

/-! BFS:28–29. Re-emitting the next layer leaves earlier boundaries
unchanged. The final boundary append uses the stored cursor and the
last recorded boundary, without scanning the order. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionBoundary
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSDeletionDispatch
open OrdinaryBFSDeletionControl OrdinaryBFSDeletionStoredLevels OrdinaryBFSInsertionLabels
open OrdinaryBFSNumberingSweep
variable {α : Type} [DecidableEq α]

theorem retained_boundary (G : α → α → Bool) (r : α) (old : State α) (s next : Body α)
    (done emitted : List α) (depth : Nat)
    (before : StoredLevels G r old s done) (after : StoredLevels G r old next (done ++ emitted))
    (previous : ∀ v ∈ done, ∃ d, AtDistance G r v d)
    (new : ∀ v ∈ emitted, AtDistance G r v (depth+1)) (k : Nat) (lo : k ≤ depth) :
    LevelEnds.endpoint ((done ++ emitted).map (storedLevel next.tree)) k =
      LevelEnds.endpoint (done.map (storedLevel s.tree)) k := by
  have same : done.map (storedLevel next.tree) = done.map (storedLevel s.tree) := by
    apply List.map_congr_left
    intro v mem
    obtain ⟨d,dist⟩ := previous v mem
    simp only [storedLevel,after.seen v (List.mem_append_left _ mem) d dist,before.seen v mem d dist]
  rw [List.map_append,same]
  apply LevelEnds.below_cut _ _ (depth+1) k (by omega)
  intro label member
  obtain ⟨v,mem,same⟩ := List.mem_map.mp member
  rw [←same,storedLevel,after.seen v (List.mem_append_right _ mem) _ (new v mem)]
  simp

theorem owner_boundary (G : α → α → Bool) (r : α) (old : State α) (s : Body α)
    (done : List α) (depth : Nat) (levels : StoredLevels G r old s done)
    (seen : ∀ v ∈ done, ∃ d, d ≤ depth ∧ AtDistance G r v d)
    (owner : ∃ p ∈ done, AtDistance G r p depth) :
    LevelEnds.endpoint (done.map (storedLevel s.tree)) depth = some done.length := by
  obtain ⟨owner,mem,current⟩ := owner
  rw [←List.length_map (f := storedLevel s.tree)]
  apply LevelEnds.at_cut
  · exact List.mem_map.mpr ⟨owner,mem,by simp [storedLevel,levels.seen owner mem depth current]⟩
  · intro d found
    obtain ⟨v,vMem,mark⟩ := List.mem_map.mp found
    obtain ⟨earlier,le,dist⟩ := seen v vMem
    simpa only [←mark,storedLevel,levels.seen v vMem earlier dist,Option.getD_some] using le

omit [DecidableEq α] in
def sealEnds (final : Final α) : Array Nat :=
  if final.ends[final.ends.size-1]? = some (final.body.numbering.next-1) then final.ends
  else final.ends.push (final.body.numbering.next-1)

omit [DecidableEq α] in
theorem seal_ends (final : Final α) (done : List α) (depth : Nat)
    (cursor : final.body.numbering.next = done.length+1)
    (size : final.ends.size = depth+1)
    (closed : ∀ k ≤ depth, final.ends[k]? = LevelEnds.endpoint (done.map (storedLevel final.body.tree)) k)
    (present : depth ∈ done.map (storedLevel final.body.tree))
    (bounded : ∀ k ∈ done.map (storedLevel final.body.tree), k ≤ depth+1) :
    ∀ k, (sealEnds final)[k]? = LevelEnds.endpoint (done.map (storedLevel final.body.tree)) k := by
  let labels := done.map (storedLevel final.body.tree)
  have length : labels.length = done.length := List.length_map _
  have last : final.ends.size-1 = depth := by omega
  have cursorEnd : final.body.numbering.next-1 = labels.length := by omega
  intro k
  change (sealEnds final)[k]? = LevelEnds.endpoint labels k
  unfold sealEnds
  rw [last,cursorEnd,closed depth (Nat.le_refl _)]
  by_cases tail : depth+1 ∈ labels
  · let early := labels.filter (fun j => decide (j ≤ depth))
    have sub : early.Sublist labels := List.filter_sublist
    have short : early.length < labels.length := by
      apply Nat.lt_of_le_of_ne sub.length_le
      intro same
      have lists := sub.eq_of_length same
      have inside : depth+1 ∈ early := lists.symm ▸ tail
      have weak := of_decide_eq_true (List.mem_filter.mp inside).2
      omega
    have unsealed : LevelEnds.endpoint labels depth ≠ some labels.length := by
      simpa [LevelEnds.endpoint,show depth ∈ labels from present,early] using Nat.ne_of_lt short
    rw [ite_eq_right unsealed]
    by_cases recorded : k ≤ depth
    · rw [Array.getElem?_push,ite_eq_right (by omega : k ≠ final.ends.size)]
      exact closed k recorded
    · by_cases new : k = depth+1
      · subst k
        rw [Array.getElem?_push,ite_eq_left size.symm]
        exact (LevelEnds.at_cut labels (depth+1) tail bounded).symm
      · have outside : depth+1 < k := by omega
        rw [Array.getElem?_eq_none_iff.mpr (by simp only [Array.size_push,size]; omega)]
        exact (LevelEnds.above_cut labels (depth+1) k outside bounded).symm
  · have lower (d : Nat) (mem : d ∈ labels) : d ≤ depth := by
      have le := bounded d mem
      apply Nat.le_of_not_gt
      intro beyond
      exact tail ((show d = depth+1 by omega) ▸ mem)
    rw [ite_eq_left (LevelEnds.at_cut labels depth present lower)]
    by_cases recorded : k ≤ depth
    · exact closed k recorded
    · rw [Array.getElem?_eq_none_iff.mpr (by omega)]
      exact (LevelEnds.above_cut labels depth k (by omega) lower).symm

end DynamicLexBFS.OrdinaryBFSDeletionBoundary
