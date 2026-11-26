module
public import OrdinaryBFSInsertionStop
public import OrdinaryBFSState

@[expose] public section

set_option autoImplicit false

/-! BFS:14,18–20. The reached levels of a valid BFS certificate are
exactly the consecutive indices up to its final depth. Materializing
the initial boundary array needs at most one slot per reached vertex. -/
namespace DynamicLexBFS.OrdinaryBFSInitialBoundaries
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSInsertionStop ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
def depthSlots (source : State α) : Nat := source.order.foldl (fun _ v => source.level v+1) 0

omit [DecidableEq α] in
def boundaryArray (source : State α) : Array Nat :=
  Array.ofFn (n := depthSlots source) (fun k => (source.ends k.val).getD 0)

omit [DecidableEq α] in
theorem snoc_of_nonempty (xs : List α) (nonempty : xs ≠ []) : ∃ before last, xs = before ++ [last] := by
  induction xs with
  | nil => exact (nonempty rfl).elim
  | cons v tail ih =>
    cases tail with
    | nil => exact ⟨[],v,rfl⟩
    | cons w rest =>
      obtain ⟨before,last,shape⟩ := ih (by simp)
      exact ⟨v::before,last,congrArg (List.cons v) shape⟩

theorem depth_slots_exact (E : α → α → Bool) (r : α) (source : State α) (valid : Valid E r source) :
    ∀ k, k < depthSlots source ↔ k ∈ source.order.map source.level := by
  have nonempty : source.order ≠ [] := by
    intro empty
    have root := valid.view.bfs.1
    simp [empty] at root
  obtain ⟨before,last,shape⟩ := snoc_of_nonempty source.order nonempty
  have lastMem : last ∈ source.order := by simp [shape]
  have notBefore : last ∉ before := by
    have unique := valid.view.bfs.2.1
    rw [shape] at unique
    exact fun mem => (List.nodup_append.mp unique).2.2 last mem last (by simp) rfl
  have rank : source.order.idxOf last = before.length := by
    rw [shape,List.idxOf_append,ite_eq_right notBefore]
    simp
  have count : depthSlots source = source.level last+1 := by
    rw [depthSlots,shape,List.foldl_append]
    rfl
  intro k
  constructor
  · intro below
    obtain ⟨q,path⟩ := shortest_prefix E r k (source.level last) last (valid.view.shortest last lastMem) (by omega)
    have member := (valid.view.bfs.2.2.1 q).1 (Metric.walk_reachable E r path.1)
    have oldPath := valid.view.shortest q member
    have level := Nat.le_antisymm (oldPath.2 _ path.1) (path.2 _ oldPath.1)
    exact List.mem_map.mpr ⟨q,member,level⟩
  · intro atLevel
    obtain ⟨v,member,found⟩ := List.mem_map.mp atLevel
    have bound := List.idxOf_lt_length_of_mem member
    have length : source.order.length = before.length+1 := by simp [shape]
    have sorted := valid.view.sorted (source.order.idxOf v) (source.order.idxOf last)
      (by omega) (List.idxOf_lt_length_of_mem lastMem)
    rw [at_index source.order r v member,at_index source.order r last lastMem] at sorted
    omega

theorem boundary_array_correct (E : α → α → Bool) (r : α) (source : State α) (valid : Valid E r source) :
    (∀ k, (boundaryArray source)[k]? = source.ends k) ∧ (boundaryArray source).size ≤ source.order.length := by
  have profile := depth_slots_exact E r source valid
  have size : (boundaryArray source).size = depthSlots source := by simp [boundaryArray]
  refine ⟨?_,?_⟩
  · intro k
    by_cases inArray : k < depthSlots source
    · have hasLevel := (profile k).1 inArray
      have read : (boundaryArray source)[k]? = some ((source.ends k).getD 0) := by
        rw [Array.getElem?_eq_getElem (by omega : k < (boundaryArray source).size)]
        simp [boundaryArray]
      rw [read,valid.ends k]
      simp [LevelEnds.endpoint,hasLevel]
    · rw [Array.getElem?_eq_none_iff.mpr (by omega),valid.ends k]
      exact ((LevelEnds.at_none _ k).2 (fun mem => inArray ((profile k).2 mem))).symm
  · have enough := (List.nodup_range (n := depthSlots source)).length_le_of_subset
      (fun k mem => (profile k).1 (List.mem_range.mp mem))
    simpa only [List.length_range,List.length_map,size] using enough

end DynamicLexBFS.OrdinaryBFSInitialBoundaries
