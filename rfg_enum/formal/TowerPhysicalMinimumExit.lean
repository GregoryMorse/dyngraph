module
public import TowerPhysicalAncestorLayers
public import FirstExitLayer
public import LevelExitChainDegrees

@[expose] public section

/-! Minimum exits are extracted from original arcs, rather than supplied as
histogram hypotheses. Physical shells are not collapsed target-slot counts. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def towerPhysicalLayerHit (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (a : state.carrier) (i : Fin depth) : Bool :=
  decide (∃ b, TowerPhysicalAncestorLayer state frame i b ∧ state.relation a b)

noncomputable def towerPhysicalMinimumExit (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (a : state.carrier) : Option (Fin depth) :=
  firstExitLayer depth (towerPhysicalLayerHit state frame a)

noncomputable def towerPhysicalExitChain (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) :
    LevelExitChain state.carrier depth (fun i => {b // TowerPhysicalAncestorLayer state frame i b}) where
  edges a _ b := state.relation a b.val
  minimum := towerPhysicalMinimumExit state frame
  empty := by
    intro a absent i b edge
    have noHit := (first_exit_layer_none depth _).mp absent i
    have hit : towerPhysicalLayerHit state frame a i = true := by
      simp only [towerPhysicalLayerHit, decide_eq_true_eq]
      exact ⟨b.val, b.property, edge⟩
    rw [hit] at noHit
    cases noHit
  settled := by
    intro a i found
    have hit := (first_exit_layer_some depth _ i found).1
    simp only [towerPhysicalLayerHit, decide_eq_true_eq] at hit
    obtain ⟨b, layer, edge⟩ := hit
    exact ⟨⟨b, layer⟩, edge⟩
  earlier := by
    intro a j found i before b edge
    have noHit := (first_exit_layer_some depth _ j found).2 i before
    have hit : towerPhysicalLayerHit state frame a i = true := by
      simp only [towerPhysicalLayerHit, decide_eq_true_eq]
      exact ⟨b.val, b.property, edge⟩
    rw [hit] at noHit
    cases noHit

theorem tower_physical_minimum_none (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (a : state.carrier) :
    towerPhysicalMinimumExit state frame a = none ↔
      ∀ b, ¬ frame.region depth b → ¬ state.relation a b := by
  constructor
  · intro absent b outside edge
    obtain ⟨i, layer⟩ := (tower_ancestor_exterior_partition state frame depth (by omega) b).mp outside
    exact (towerPhysicalExitChain state frame).empty a absent i ⟨b, layer⟩ edge
  · intro absent
    apply (first_exit_layer_none depth _).mpr
    intro i
    simp only [towerPhysicalLayerHit, decide_eq_false_iff_not]
    rintro ⟨b, layer, edge⟩
    have outside := (tower_ancestor_exterior_partition state frame depth (by omega) b).mpr ⟨i, layer⟩
    exact absent b outside edge

/-- Every prefix of the signature is exactly the original exterior of that
ancestor. This includes empty depth and arbitrary original physical sources. -/
theorem tower_physical_minimum_prefix (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (a : state.carrier)
    (j : Nat) (bounded : j ≤ depth) :
    (∃ i, towerPhysicalMinimumExit state frame a = some i ∧ i.val < j) ↔
      ∃ b, ¬ frame.region j b ∧ state.relation a b := by
  constructor
  · rintro ⟨i, found, before⟩
    obtain ⟨b, edge⟩ := (towerPhysicalExitChain state frame).settled a i found
    refine ⟨b.val, ?_, edge⟩
    exact (tower_ancestor_exterior_partition state frame j bounded b.val).mpr
      ⟨⟨i.val, before⟩, b.property⟩
  · rintro ⟨b, outside, edge⟩
    obtain ⟨k, layer⟩ := (tower_ancestor_exterior_partition state frame j bounded b).mp outside
    let i : Fin depth := ⟨k.val, by omega⟩
    have member : TowerPhysicalAncestorLayer state frame i b := layer
    cases found : towerPhysicalMinimumExit state frame a with
    | none =>
      exact False.elim ((towerPhysicalExitChain state frame).empty a found i ⟨b, member⟩ edge)
    | some m =>
      have ordered : m.val ≤ i.val := by
        by_cases ordered : m.val ≤ i.val
        · exact ordered
        · exact False.elim ((towerPhysicalExitChain state frame).earlier a m found i (by omega) ⟨b, member⟩ edge)
      exact ⟨m, rfl, by have before := k.isLt; change m.val ≤ k.val at ordered; omega⟩

/-- At the current parent boundary, the last minimum is exactly a settled
physical shooter: an exterior child arc and no arc above the parent. -/
theorem tower_physical_minimum_settled (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) (a : state.carrier) :
    towerPhysicalMinimumExit state frame a = some ⟨d, by omega⟩ ↔
      (∃ b, ¬ frame.region (d + 1) b ∧ state.relation a b) ∧
      ¬ (∃ b, ¬ frame.region d b ∧ state.relation a b) := by
  constructor
  · intro found
    constructor
    · exact (tower_physical_minimum_prefix state frame a (d + 1) (by omega)).mp
        ⟨⟨d, by omega⟩, found, by omega⟩
    · intro above
      obtain ⟨i, other, before⟩ := (tower_physical_minimum_prefix state frame a d (by omega)).mpr above
      have same := Option.some.inj (found.symm.trans other)
      have values := congrArg Fin.val same
      simp only at values
      omega
  · rintro ⟨outside, noAbove⟩
    obtain ⟨i, found, _⟩ := (tower_physical_minimum_prefix state frame a (d + 1) (by omega)).mpr outside
    have notEarlier : ¬ i.val < d := by
      intro earlier
      exact noAbove ((tower_physical_minimum_prefix state frame a d (by omega)).mp ⟨i, found, earlier⟩)
    have same : i = ⟨d, by omega⟩ := Fin.ext (by change i.val = d; have bounded := i.isLt; omega)
    exact found.trans (congrArg some same)

end ReducibleFlow.Formal

