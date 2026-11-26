module
public import StandaloneSelfcoreLift

@[expose] public section

/-! Actual adjacent SCC-deletion hierarchy frames, on original physical
vertices. Their ancestor layers partition the exterior of a subtree;
no layer correctness or minimum-exit signature is assumed. -/
namespace ReducibleFlow.Formal
universe u

structure TowerPhysicalAncestorFrame (state : MarkedStrongState.{u}) (depth : Nat) where
  region : Nat → state.carrier → Prop
  header : Nat → state.carrier
  representative : Nat → state.carrier
  initial : region 0 = fun _ => True
  initialHeader : header 0 = state.header
  proper : ∀ i, i < depth → region i (representative i) ∧ representative i ≠ header i
  nextRegion : ∀ i, i < depth → region (i + 1) = ChildRegion state.relation (region i) (header i) (representative i)
  nextEntry : ∀ i, i < depth → ChildRegion state.relation (region i) (header i) (representative i) (header (i + 1))
  nextHierarchy : ∀ i, i < depth → EntryHierarchy state.relation
    (ChildRegion state.relation (region i) (header i) (representative i)) (header (i + 1))

theorem tower_ancestor_frame_node (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (i : Nat) (bounded : i ≤ depth) :
    HierarchyDescent state.relation (fun _ => True) state.header (frame.region i) (frame.header i) := by
  induction i with
  | zero => rw [frame.initial, frame.initialHeader]; exact .self
  | succ i ih =>
    have before : i < depth := by omega
    have parent := ih (by omega)
    have next : HierarchyDescent state.relation (fun _ => True) state.header
        (ChildRegion state.relation (frame.region i) (frame.header i) (frame.representative i)) (frame.header (i + 1)) :=
      .child parent (frame.proper i before).1 (frame.proper i before).2 (frame.nextEntry i before) (frame.nextHierarchy i before)
    rw [← frame.nextRegion i before] at next
    exact next

theorem tower_ancestor_frame_nested (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (i j : Nat) (ordered : i ≤ j) (bounded : j ≤ depth)
    (v : state.carrier) (member : frame.region j v) : frame.region i v := by
  induction j generalizing i with
  | zero =>
    have same : i = 0 := by omega
    exact same.symm ▸ member
  | succ j ih =>
    by_cases same : i = j + 1
    · exact same.symm ▸ member
    · have earlier : i ≤ j := by omega
      have before : j < depth := by omega
      have parent : frame.region j v := by
        rw [frame.nextRegion j before] at member
        exact member.1
      exact ih i earlier (by omega) parent

def TowerPhysicalAncestorLayer (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (i : Fin depth) (v : state.carrier) : Prop :=
  frame.region i.val v ∧ ¬ frame.region (i.val + 1) v

/-- Complete physical exterior routing, including the depth-zero boundary. -/
theorem tower_ancestor_exterior_partition (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (j : Nat) (bounded : j ≤ depth) (v : state.carrier) :
    ¬ frame.region j v ↔ ∃ i : Fin j, frame.region i.val v ∧ ¬ frame.region (i.val + 1) v := by
  induction j with
  | zero => rw [frame.initial]; simp
  | succ j ih =>
    constructor
    · intro outside
      by_cases parent : frame.region j v
      · exact ⟨⟨j, by omega⟩, parent, outside⟩
      · obtain ⟨i, inside, next⟩ := (ih (by omega)).mp parent
        exact ⟨i.castSucc, inside, next⟩
    · rintro ⟨i, _, outside⟩ inside
      exact outside (tower_ancestor_frame_nested state frame (i.val + 1) (j + 1) (by omega) bounded v inside)

theorem tower_ancestor_layer_unique (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (i j : Fin depth) (v : state.carrier)
    (first : TowerPhysicalAncestorLayer state frame i v) (second : TowerPhysicalAncestorLayer state frame j v) : i = j := by
  have notBefore : ¬ i.val < j.val := by
    intro before
    exact first.2 (tower_ancestor_frame_nested state frame (i.val + 1) j.val (by omega) (by omega) v second.1)
  have notAfter : ¬ j.val < i.val := by
    intro after
    exact second.2 (tower_ancestor_frame_nested state frame (j.val + 1) i.val (by omega) (by omega) v first.1)
  exact Fin.ext (by omega)

end ReducibleFlow.Formal

