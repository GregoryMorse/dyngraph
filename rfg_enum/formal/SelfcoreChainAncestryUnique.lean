module
public import SelfcoreInnermostFatNode

@[expose] public section

/-! A genuine physical terminal node determines the complete adjacent
ancestor chain, including depth, regions, entries and recovered owners. -/
namespace ReducibleFlow.Formal
universe u
open Classical

theorem tower_ancestor_same_terminal_prefix (state : MarkedStrongState.{u}) {left right : Nat}
    (first : TowerPhysicalAncestorFrame state left) (second : TowerPhysicalAncestorFrame state right)
    (terminal : first.region left = second.region right) (i : Nat)
    (beforeFirst : i ≤ left) (beforeSecond : i ≤ right) :
    first.region i = second.region i ∧ first.header i = second.header i := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have flow : FlowOn state.relation (fun _ => True) state.header :=
    fun v _ => by simpa only [inside_true_eq] using state.strong state.header v
  induction i with
  | zero => exact ⟨first.initial.trans second.initial.symm, first.initialHeader.trans second.initialHeader.symm⟩
  | succ i ih =>
    have old := ih (by omega) (by omega)
    let v := first.header left
    have terminalFirst : first.region left v :=
      (tower_physical_header_stratum state first ⟨left, by omega⟩).1
    have terminalSecond : second.region right v := terminal ▸ terminalFirst
    have firstNext := tower_ancestor_frame_nested state first (i + 1) left beforeFirst (by omega) v terminalFirst
    have secondNext := tower_ancestor_frame_nested state second (i + 1) right beforeSecond (by omega) v terminalSecond
    have a : ChildRegion state.relation (first.region i) (first.header i) (first.representative i) v := by
      rw [first.nextRegion i (by omega)] at firstNext
      exact firstNext
    have b : ChildRegion state.relation (first.region i) (first.header i) (second.representative i) v := by
      rw [second.nextRegion i (by omega), ← old.1, ← old.2] at secondNext
      exact secondNext
    have equal : first.region (i + 1) = second.region (i + 1) := by
      rw [first.nextRegion i (by omega), second.nextRegion i (by omega), ← old.1, ← old.2]
      exact overlapping_children_eq a b
    have firstPath := tower_ancestor_frame_node state first (i + 1) beforeFirst
    have secondPath := tower_ancestor_frame_node state second (i + 1) beforeSecond
    rw [← equal] at secondPath
    exact ⟨equal, hierarchy_descent_header_unique hierarchy flow firstPath secondPath⟩

/-- There are no extra descent levels or alternate physical ancestor
paths ending at the same full original region. -/
theorem tower_ancestor_same_terminal_depth (state : MarkedStrongState.{u}) {left right : Nat}
    (first : TowerPhysicalAncestorFrame state left) (second : TowerPhysicalAncestorFrame state right)
    (terminal : first.region left = second.region right) : left = right := by
  have cannotBefore : ¬ left < right := by
    intro before
    have matched :=  tower_ancestor_same_terminal_prefix state first second terminal left (by omega) (by omega)
    have member : first.region left (first.header left) :=
      (tower_physical_header_stratum state first ⟨left, by omega⟩).1
    have sameMember : second.region right (second.header left) := matched.2 ▸ (terminal ▸ member)
    have child := tower_ancestor_frame_nested state second (left + 1) right (by omega) (by omega)
      (second.header left) sameMember
    rw [second.nextRegion left before] at child
    exact child.2.1 rfl
  have cannotAfter : ¬ right < left := by
    intro after
    have matched :=  tower_ancestor_same_terminal_prefix state first second terminal right (by omega) (by omega)
    have member : second.region right (second.header right) :=
      (tower_physical_header_stratum state second ⟨right, by omega⟩).1
    have sameMember : first.region left (first.header right) := matched.2.symm ▸ (terminal.symm ▸ member)
    have child := tower_ancestor_frame_nested state first (right + 1) left (by omega) (by omega)
      (first.header right) sameMember
    rw [first.nextRegion right after] at child
    exact child.2.1 rfl
  omega

theorem tower_ancestor_same_terminal_owners (state : MarkedStrongState.{u}) {depth : Nat}
    (first second : TowerPhysicalAncestorFrame state depth)
    (terminal : first.region depth = second.region depth) :
    towerPhysicalStratumOwner state first = towerPhysicalStratumOwner state second := by
  funext v
  apply Fin.ext
  have firstMember := (tower_physical_owner_region_iff state first v
    (towerPhysicalStratumOwner state first v).val (by omega)).mpr (by omega)
  have secondMember := (tower_physical_owner_region_iff state second v
    (towerPhysicalStratumOwner state second v).val (by omega)).mpr (by omega)
  have firstRegion := (tower_ancestor_same_terminal_prefix state first second terminal
    (towerPhysicalStratumOwner state first v).val (by omega) (by omega)).1
  have secondRegion := (tower_ancestor_same_terminal_prefix state first second terminal
    (towerPhysicalStratumOwner state second v).val (by omega) (by omega)).1
  have one := (tower_physical_owner_region_iff state second v _ (by omega)).mp (firstRegion ▸ firstMember)
  have two := (tower_physical_owner_region_iff state first v _ (by omega)).mp (secondRegion.symm ▸ secondMember)
  omega

/-- All data fields of the extracted independent label frame are unique:
ordinary pool owners, every designated entry and terminal mark position.
The preceding depth theorem handles independently chosen chain lengths. -/
theorem selfcore_actual_chain_label_data_unique (state : MarkedStrongState.{u}) {depth : Nat}
    (first second : TowerPhysicalAncestorFrame state (depth + 1))
    (terminal : first.region (depth + 1) = second.region (depth + 1))
    (m : state.carrier) (markFirst : first.region (depth + 1) m)
    (markSecond : second.region (depth + 1) m)
    (fatFirst : ∃ v, first.region (depth + 1) v ∧ v ≠ m)
    (fatSecond : ∃ v, second.region (depth + 1) v ∧ v ≠ m) :
    (selfcoreActualChainLabelFrame state first m markFirst fatFirst).owner =
      (selfcoreActualChainLabelFrame state second m markSecond fatSecond).owner ∧
    (selfcoreActualChainLabelFrame state first m markFirst fatFirst).entry =
      (selfcoreActualChainLabelFrame state second m markSecond fatSecond).entry ∧
    decide (first.header (depth + 1) = m) = decide (second.header (depth + 1) = m) := by
  classical
  refine ⟨tower_ancestor_same_terminal_owners state first second terminal, ?_, ?_⟩
  · funext i
    exact (tower_ancestor_same_terminal_prefix state first second terminal i.val (by omega) (by omega)).2
  · exact congrArg (fun v => decide (v = m))
      (tower_ancestor_same_terminal_prefix state first second terminal (depth + 1) (by omega) (by omega)).2

end ReducibleFlow.Formal

