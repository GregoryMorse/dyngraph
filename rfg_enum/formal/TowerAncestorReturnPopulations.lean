module
public import TowerPhysicalMinimumExit

@[expose] public section

/-! Exact physical shooter classification through the literal return
augmentation operator. The finite populations are original child vertices;
collapsed target-slot degrees are kept separate. -/
namespace ReducibleFlow.Formal
universe u
open Classical

def towerAncestorReturnChild (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) :
    Option {a // frame.region d a} → Prop
  | none => False
  | some a => frame.region (d + 1) a.val

theorem tower_ancestor_return_exterior (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) (entry : {b // frame.region d b})
    (a : {b // frame.region d b}) :
    (∃ target, ¬ towerAncestorReturnChild state d frame target ∧
      returnRelation state.relation (frame.region d) entry (some a) target) ↔
      ∃ b, ¬ frame.region (d + 1) b ∧ state.relation a.val b := by
  constructor
  · rintro ⟨target, outside, edge⟩
    cases target with
    | none =>
      obtain ⟨b, above, edge⟩ := edge
      refine ⟨b, ?_, edge⟩
      intro child
      exact above (tower_ancestor_frame_nested state frame d (d + 1) (by omega) (by omega) b child)
    | some b => exact ⟨b.val, outside, edge⟩
  · rintro ⟨b, outside, edge⟩
    by_cases parent : frame.region d b
    · exact ⟨some ⟨b, parent⟩, outside, edge⟩
    · exact ⟨none, id, b, parent, edge⟩

/-- Free columns are precisely original sources whose minimum is above
this parent, not merely an assumed histogram flag. -/
theorem tower_ancestor_return_free (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) (entry : {b // frame.region d b})
    (a : {b // frame.region d b}) :
    (∃ i, towerPhysicalMinimumExit state frame a.val = some i ∧ i.val < d) ↔
      returnRelation state.relation (frame.region d) entry (some a) none :=
  tower_physical_minimum_prefix state frame a.val d (by omega)

/-- Mandatory columns must exit this child but must not shoot the fresh
parent return. This is exactly the last minimum, including d=0. -/
theorem tower_ancestor_return_mandatory (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) (entry : {b // frame.region d b})
    (a : {b // frame.region d b}) :
    towerPhysicalMinimumExit state frame a.val = some ⟨d, by omega⟩ ↔
      (∃ target, ¬ towerAncestorReturnChild state d frame target ∧
        returnRelation state.relation (frame.region d) entry (some a) target) ∧
      ¬ returnRelation state.relation (frame.region d) entry (some a) none := by
  rw [tower_physical_minimum_settled, tower_ancestor_return_exterior]
  rfl

noncomputable def towerAncestorPhysicalChildren (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) : FiniteListing {a // frame.region (d + 1) a} :=
  subtypeListing state.vertices _

def towerAncestorParentSource (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) (a : {b // frame.region (d + 1) b}) :
    {b // frame.region d b} :=
  ⟨a.val, tower_ancestor_frame_nested state frame d (d + 1) (by omega) (by omega) a.val a.property⟩

/-- Whole finite above population equals the actual return-shooting column
population, without a bound on graph size or histogram coordinates. -/
theorem tower_ancestor_free_population (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) (entry : {b // frame.region d b}) :
    selectionSize (towerAncestorPhysicalChildren state d frame).elements
      (fun a => ∃ i, towerPhysicalMinimumExit state frame a.val = some i ∧ i.val < d) =
    selectionSize (towerAncestorPhysicalChildren state d frame).elements
      (fun a => returnRelation state.relation (frame.region d) entry
        (some (towerAncestorParentSource state d frame a)) none) := by
  apply congrArg (selectionSize (towerAncestorPhysicalChildren state d frame).elements)
  funext a
  exact propext (tower_ancestor_return_free state d frame entry (towerAncestorParentSource state d frame a))

/-- Whole finite settled population equals mandatory physical columns of the
literal augmented parent. It does not count collapsed targets or native Q. -/
theorem tower_ancestor_mandatory_population (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) (entry : {b // frame.region d b}) :
    selectionSize (towerAncestorPhysicalChildren state d frame).elements
      (fun a => towerPhysicalMinimumExit state frame a.val = some ⟨d, by omega⟩) =
    selectionSize (towerAncestorPhysicalChildren state d frame).elements
      (fun a => (∃ target, ¬ towerAncestorReturnChild state d frame target ∧
        returnRelation state.relation (frame.region d) entry
          (some (towerAncestorParentSource state d frame a)) target) ∧
        ¬ returnRelation state.relation (frame.region d) entry
          (some (towerAncestorParentSource state d frame a)) none) := by
  apply congrArg (selectionSize (towerAncestorPhysicalChildren state d frame).elements)
  funext a
  exact propext (tower_ancestor_return_mandatory state d frame entry (towerAncestorParentSource state d frame a))

end ReducibleFlow.Formal

