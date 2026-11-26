module
public import MarkedLevelNativeTableInterfaces

@[expose] public section

/-! Entire original marked hierarchy conjunction in the literal native
marked-flat frame, with the actual physical return at EVERY nonroot node.
Both transformations use the same SCC-indexed canonical children. -/
namespace ReducibleFlow.Formal
universe u

inductive MarkedLevelNativeTreeConditions : (state : MarkedStrongState.{u}) →
    Option (MarkedLevelVertex state) → Prop where
  | node (state : MarkedStrongState.{u}) (ret : Option (MarkedLevelVertex state))
      (level : LevelMarkedFlatSpec (markedLevelRelation state) (markedLevelLabel state state.header)
        (fun q => markedLevelSingletonMarks state q ∨ markedLevelChildSlots state q) ret)
      (children : ∀ q, ∀ different : q ≠ markedLevelLabel state state.header,
        MarkedLevelFatChild state q →
          MarkedLevelNativeTreeConditions ((markedLevelChildBlock state q different).returnState state)
            (some (markedLevelLabel ((markedLevelChildBlock state q different).returnState state) none))) :
      MarkedLevelNativeTreeConditions state ret

theorem marked_level_tree_to_native_frames (state : MarkedStrongState.{u})
    (tree : MarkedLevelTreeConditions state) {ret : Option (MarkedLevelVertex state)}
    (returns : MarkedLevelNativeReturnSpec state ret) : MarkedLevelNativeTreeConditions state ret := by
  induction tree with
  | node state level children ih =>
    apply MarkedLevelNativeTreeConditions.node state ret ((marked_level_native_spec_iff state returns).mpr level)
    intro q different fat
    exact ih q different fat (markedLevelPhysicalReturnSpec state (markedLevelChildBlock state q different))

theorem marked_level_native_frames_to_tree (state : MarkedStrongState.{u})
    {ret : Option (MarkedLevelVertex state)} (tree : MarkedLevelNativeTreeConditions state ret) :
    MarkedLevelTreeConditions state := by
  induction tree with
  | node state ret level children ih =>
    apply MarkedLevelTreeConditions.node state ?_ ih
    intro q marked
    by_cases root : q = markedLevelLabel state state.header
    · exact root.symm ▸ marked_level_header_valid state
    · exact level.marked q ((marked_level_native_seeds_iff state q).mpr ⟨root, marked⟩)

theorem marked_level_tree_native_frame_iff (state : MarkedStrongState.{u})
    {ret : Option (MarkedLevelVertex state)} (returns : MarkedLevelNativeReturnSpec state ret) :
    MarkedLevelTreeConditions state ↔ MarkedLevelNativeTreeConditions state ret :=
  ⟨fun tree => marked_level_tree_to_native_frames state tree returns, marked_level_native_frames_to_tree state⟩

/-- Original level conjunction: arbitrary physical marks in the whole
strong h-valid graph iff every canonical marked-fat tree node satisfies
its actual singleton-mark/child-entry native level predicate. Root and
return conditions are DERIVED, and no tree depth or grammar is assumed. -/
theorem original_marked_level_native_tree_conjunction (state : MarkedStrongState.{u}) :
    state.AllMarksValid ↔ MarkedLevelNativeTreeConditions state none :=
  (marked_level_tree_conjunction_iff state).trans
    (marked_level_tree_native_frame_iff state (markedLevelRootReturnSpec state))

end ReducibleFlow.Formal

