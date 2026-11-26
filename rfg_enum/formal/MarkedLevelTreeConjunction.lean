module
public import MarkedLevelJointConjunction

@[expose] public section

/-! Complete finite marked return-level conjunction, on actual SCC
quotients and actual return relations at EVERY node. No grammar validity
or termination assumption is supplied. Recursion uses physical rank. -/
namespace ReducibleFlow.Formal
universe u

inductive MarkedLevelTreeConditions : MarkedStrongState.{u} → Prop where
  | node (state : MarkedStrongState.{u})
      (level : ∀ q, MarkedLevelRoots state q → T1T2Collapse (markedLevelRelation state) q)
      (children : ∀ q, ∀ different : q ≠ markedLevelLabel state state.header,
        MarkedLevelFatChild state q →
          MarkedLevelTreeConditions ((markedLevelChildBlock state q different).returnState state)) :
      MarkedLevelTreeConditions state

theorem marked_level_tree_joint_validity (state : MarkedStrongState.{u})
    (tree : MarkedLevelTreeConditions state) : state.AllMarksValid := by
  induction tree with
  | node state level children ih => exact (marked_level_joint_conjunction state).mpr ⟨level, ih⟩

/-- Genuine finite construction for every augmented return state. All
child ranks and header/strong certificates are derived by previous steps. -/
theorem marked_return_joint_validity_tree (state : MarkedStrongState.{u})
    (context : MarkedReturnContext state) (valid : state.AllMarksValid) : MarkedLevelTreeConditions state := by
  have build : ∀ n, ∀ state : MarkedStrongState.{u}, ∀ context : MarkedReturnContext state,
      state.vertices.elements.length - 1 ≤ n → state.AllMarksValid → MarkedLevelTreeConditions state := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro state context bounded all
      have split := (marked_level_joint_conjunction state).mp all
      apply MarkedLevelTreeConditions.node state split.1
      intro q different fat
      let block := markedLevelChildBlock state q different
      let child := block.returnState state
      have strict := marked_level_return_child_rank_lt state context q different fat
      have smaller : child.vertices.elements.length - 1 < n := Nat.lt_of_lt_of_le strict bounded
      exact ih (child.vertices.elements.length - 1) smaller child
        (markedPeelReturnContext state block) (Nat.le_refl _) (split.2 q different fat)
  exact build (state.vertices.elements.length - 1) state context (Nat.le_refl _) valid

/-- Entire original marked strong family, not a finite prefix of levels.
Only the first step starts without an artificial return vertex. -/
theorem marked_level_tree_conjunction_iff (state : MarkedStrongState.{u}) :
    state.AllMarksValid ↔ MarkedLevelTreeConditions state := by
  constructor
  · intro all
    have split := (marked_level_joint_conjunction state).mp all
    apply MarkedLevelTreeConditions.node state split.1
    intro q different fat
    exact marked_return_joint_validity_tree _
      (markedPeelReturnContext state (markedLevelChildBlock state q different)) (split.2 q different fat)
  · exact marked_level_tree_joint_validity state

end ReducibleFlow.Formal

