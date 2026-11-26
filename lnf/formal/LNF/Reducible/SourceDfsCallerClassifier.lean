module

public import LNF.Reducible.SourceDfsCallerDeletionRollback

public section

/-! Entire literal do_classify_edge and its readonly helpers. Return values
    keep the actual integer constants and Python None fallthrough. Only
    native integer/container reads are modeled; no desired classification or
    after-state is an input. Short-circuit and repeated parent reads retained. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceCallerAncestor (heap : Heap) (intervals : Nat) (x y : Int) : Option Bool := do
  let target ← readSubscript heap (.reference intervals) (.integer y)
  let source ← readSubscript heap (.reference intervals) (.integer x)
  sourceRangeSubset heap target source

@[expose] def sourceCallerBackEdge (heap : Heap) (tree intervals : Nat) (x y : Int) : Option Bool := do
  let parent ← sourceTreeParentRead heap (.reference tree) (.integer y)
  if parent ≠ .integer x then sourceCallerAncestor heap intervals y x else return false

@[expose] def sourceCallerForwardCross (heap : Heap) (intervals : Nat) (x y : Int) : Option Bool := do
  let left ← deletionSlotInt heap intervals x 1
  let right ← deletionSlotInt heap intervals y 0
  return decide (left < right)

@[expose] def sourceCallerBackCross (heap : Heap) (intervals : Nat) (x y : Int) : Option Bool := do
  let left ← deletionSlotInt heap intervals y 1
  let right ← deletionSlotInt heap intervals x 0
  return decide (left < right)

@[expose] def sourceCallerClassifySuffix (heap : Heap) (tree intervals : Nat) (x y : Int) : Option Value := do
  let back ← sourceCallerBackEdge heap tree intervals x y
  if back then return .integer 0
  let ancestor ← sourceCallerAncestor heap intervals x y
  if ancestor then return .integer 2
  let forward ← sourceCallerForwardCross heap intervals x y
  if forward then return .integer 4
  let backward ← sourceCallerBackCross heap intervals x y
  if backward then return .integer 3
  return .none

@[expose] def sourceCallerClassifyEdge (heap : Heap) (tree intervals : Nat) (x y : Int) : Option Value := do
  let parent ← sourceTreeParentRead heap (.reference tree) (.integer y)
  if parent = .integer x then return .integer 1
  sourceCallerClassifySuffix heap tree intervals x y

theorem sourceCallerClassifySuffix_notTree {heap : Heap} {tree intervals : Nat} {x y : Int} :
    sourceCallerClassifySuffix heap tree intervals x y ≠ some (.integer 1) := by
  cases back : sourceCallerBackEdge heap tree intervals x y with
  | none => simp [sourceCallerClassifySuffix, back]
  | some flag =>
    cases flag with
    | true => simp [sourceCallerClassifySuffix, back]
    | false =>
      cases ancestor : sourceCallerAncestor heap intervals x y with
      | none => simp [sourceCallerClassifySuffix, back, ancestor]
      | some flag =>
        cases flag with
        | true => simp [sourceCallerClassifySuffix, back, ancestor]
        | false =>
          cases forward : sourceCallerForwardCross heap intervals x y with
          | none => simp [sourceCallerClassifySuffix, back, ancestor, forward]
          | some flag =>
            cases flag with
            | true => simp [sourceCallerClassifySuffix, back, ancestor, forward]
            | false =>
              cases backward : sourceCallerBackCross heap intervals x y with
              | none => simp [sourceCallerClassifySuffix, back, ancestor, forward, backward]
              | some flag => cases flag <;> simp [sourceCallerClassifySuffix, back, ancestor, forward, backward]

theorem sourceCallerClassifyEdge_tree_iff {heap : Heap} {tree intervals : Nat} {x y : Int} :
    sourceCallerClassifyEdge heap tree intervals x y = some (.integer 1) ↔
      sourceTreeParentRead heap (.reference tree) (.integer y) = some (.integer x) := by
  cases parentRead : sourceTreeParentRead heap (.reference tree) (.integer y) with
  | none => simp [sourceCallerClassifyEdge, parentRead]
  | some parent =>
    by_cases same : parent = .integer x
    · simp [sourceCallerClassifyEdge, parentRead, same]
    · simp [sourceCallerClassifyEdge, parentRead, same, sourceCallerClassifySuffix_notTree]

theorem sourceDeletionWhole_classifierNonTree_frames {before after : OwnedHeap}
    {tree children intervals reverse graph pred : Nat} {x y : Int} {kind : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (classify : sourceCallerClassifyEdge before.heap tree intervals x y = some kind)
    (notTree : kind ≠ .integer 1)
    (run : SourceDeletionWholeRun tree children intervals reverse graph pred x y before after) :
    ExistingObjectFrame before.heap after.heap ∧ GraphPayloadFrame before after := by
  cases run with
  | returned allocateVisited parentField parentRead nonTree =>
    exact ⟨allocateOwned_existingObjects allocateVisited, graphPayloadFrame_allocate storage.core.live allocateVisited⟩
  | active allocateVisited actualField actualRead remove subtreeRun lowRead allocateWindow timeRead selector loop =>
    have frame := allocateOwned_existingObjects allocateVisited
    obtain ⟨treeObject, treeTyped⟩ := storage.core.live tree .treeAttributes storage.core.fields.owned
    have field : readAttribute before.heap (.reference tree) "pred" = some _ :=
      (existingObjects_attribute frame treeTyped "pred").symm.trans actualField
    obtain ⟨address, reference, owned⟩ := storage.core.fields.fields "pred" .parentDictionary (by decide) _ field
    obtain ⟨object, typed⟩ := storage.core.live address .parentDictionary owned
    rw [reference] at actualRead
    have original : readSubscript before.heap (.reference address) (.integer y) = some (.integer x) :=
      (existingObjects_subscript frame typed (.integer y)).symm.trans actualRead
    have parent : sourceTreeParentRead before.heap (.reference tree) (.integer y) = some (.integer x) := by
      simp [sourceTreeParentRead, field, reference, original]
    have treeClass := (sourceCallerClassifyEdge_tree_iff (intervals := intervals)).mpr parent
    have same : kind = .integer 1 := Option.some.inj (classify.symm.trans treeClass)
    exact False.elim (notTree same)

end LNF.Reducible.DfsD3
