module
public import SelfcoreTerminalAlphabet
public import MarkedLevelNativeTableInterfaces

@[expose] public section

/-! Actual nonterminal one-mark return levels have one genuine child and
no singleton mark. Their WHOLE level-family native tables therefore have
literal role parameters zero/one, with FULL child degrees and return Q. -/
namespace ReducibleFlow.Formal
universe u
open Classical

theorem selfcore_nonterminal_native_role_counts (original : MarkedStrongState.{u})
    (m : original.carrier) (marks : ∀ v, original.marks v → v = original.header ∨ v = m)
    {target : MarkedStrongState.{u}} (path : MarkedFatReturnPath original target)
    (child : MarkedLevelVertex target) (selected : markedLevelChildSlots target child) :
    selectionSize (markedLevelVertices target).elements (markedLevelSingletonMarks target) = 0 ∧
    selectionSize (markedLevelVertices target).elements (markedLevelChildSlots target) = 1 := by
  classical
  have childRole : markedLevelChildSlots target = (fun q => q = child) := by
    funext q
    apply propext
    exact ⟨fun chosen => single_mark_actual_path_child_unique original m marks path q child chosen selected,
      fun same => same.symm ▸ selected⟩
  have noSingleton : ∀ q, ¬ markedLevelSingletonMarks target q := by
    intro q role
    obtain ⟨a, markedA, labelA⟩ := role.2.1
    obtain ⟨b, markedB, labelB⟩ := selected.2.2
    have firstProper : a ≠ target.header := fun same => role.1 ((same ▸ labelA).symm)
    have secondProper : b ≠ target.header := fun same => selected.1 ((same ▸ labelB).symm)
    have same := single_mark_actual_path_proper_marks_unique original m marks path
      a b markedA markedB firstProper secondProper
    have equal : q = child := labelA.symm.trans ((congrArg (markedLevelLabel target) same).trans labelB)
    exact role.2.2 (equal.symm ▸ selected.2)
  refine ⟨(selection_size_zero_iff_absent (markedLevelVertices target) _).mpr noSingleton, ?_⟩
  rw [childRole]
  have one := selection_size_at_point (markedLevelVertices target) child (fun _ => True)
  simpa only [and_true, decide_true, bitValue] using one

/-- Entire original fixed-role flat level family, not a finite key prefix.
The root and actual intermediate levels reuse this exact native interface. -/
theorem selfcore_nonterminal_native_whole_level_count (original : MarkedStrongState.{u})
    (m : original.carrier) (marks : ∀ v, original.marks v → v = original.header ∨ v = m)
    {target : MarkedStrongState.{u}} (path : MarkedFatReturnPath original target)
    (child : MarkedLevelVertex target) (selected : markedLevelChildSlots target child)
    {ret : Option (MarkedLevelVertex target)} (returns : MarkedLevelNativeReturnSpec target ret) :
    finiteCardinality ⟨levelMarkedFlatGraphListing (markedLevelVertices target)
      (markedLevelLabel target target.header)
      (fun q => markedLevelSingletonMarks target q ∨ markedLevelChildSlots target q) ret⟩ =
      levelRefinedNativeTotal ((markedLevelVertices target).elements.length - 1) 0 1 ret.isSome := by
  have roles := selfcore_nonterminal_native_role_counts original m marks path child selected
  rw [marked_level_native_whole_family_count target returns, roles.1, roles.2]

/-- Every FULL child-degree/shot histogram and FULL return-Q query has the
native zero-singleton/one-child coefficient, including all impossible zeros. -/
theorem selfcore_nonterminal_native_full_child_Q_count (original : MarkedStrongState.{u})
    (m : original.carrier) (marks : ∀ v, original.marks v → v = original.header ∨ v = m)
    {target : MarkedStrongState.{u}} (path : MarkedFatReturnPath original target)
    (child : MarkedLevelVertex target) (selected : markedLevelChildSlots target child)
    {ret : Option (MarkedLevelVertex target)} (returns : MarkedLevelNativeReturnSpec target ret)
    (wanted : LevelBoundedDegreeShot ((markedLevelVertices target).elements.length - 1) → Nat)
    (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing (markedLevelVertices target)
      (markedLevelLabel target target.header)
      (fun q => markedLevelSingletonMarks target q ∨ markedLevelChildSlots target q) ret)
      (LevelMarkedFullChildReturnSelection (markedLevelVertices target) (markedLevelChildSlots target) ret
        (levelLiftFiniteChildHistogram ((markedLevelVertices target).elements.length - 1) wanted) returnIn)⟩ =
      levelRefinedNativeFullChildReturnMarginal ((markedLevelVertices target).elements.length - 1)
        0 1 ret.isSome wanted returnIn := by
  have roles := selfcore_nonterminal_native_role_counts original m marks path child selected
  rw [marked_level_native_FULL_child_Q_family_count target returns wanted returnIn, roles.1, roles.2]

/-- The actual terminal entry/ordinary-mark branches use the entire
zero-child native family, with exactly zero or one singleton mark. -/
theorem selfcore_terminal_native_whole_level_count (state : MarkedStrongState.{u})
    (m : state.carrier) (marked : state.marks m)
    (marks : ∀ v, state.marks v → v = state.header ∨ v = m)
    (node : OriginalTowerReturnNode state)
    (least : OriginalLeastFatMarkNode state m node.region node.entry.val)
    {ret : Option (MarkedLevelVertex (node.returnState state))}
    (returns : MarkedLevelNativeReturnSpec (node.returnState state) ret) :
    finiteCardinality ⟨levelMarkedFlatGraphListing (markedLevelVertices (node.returnState state))
      (markedLevelLabel (node.returnState state) (node.returnState state).header)
      (fun q => markedLevelSingletonMarks (node.returnState state) q ∨
        markedLevelChildSlots (node.returnState state) q) ret⟩ =
      levelRefinedNativeTotal ((markedLevelVertices (node.returnState state)).elements.length - 1)
        (if m = node.entry.val then 0 else 1) 0 ret.isSome := by
  have roles := selfcore_terminal_native_role_counts state m marked marks node least
  rw [marked_level_native_whole_family_count (node.returnState state) returns, roles.1, roles.2]

end ReducibleFlow.Formal

