module
public import TowerAncestorReturnPopulations
public import BipartiteColumnPolynomialCoefficients

@[expose] public section

/-! The actual minimum-exit histogram prefix, on the entire physical child
listing, equals the fresh-return shooting population of the augmented parent. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def towerAncestorHistogram (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) (i : Fin (d + 1)) : Nat :=
  selectionSize (towerAncestorPhysicalChildren state d frame).elements
    (fun a => towerPhysicalMinimumExit state frame a.val = some i)

theorem tower_ancestor_histogram_prefix (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) :
    ((finListing d).elements.map (fun i => towerAncestorHistogram state d frame i.castSucc)).sum =
    selectionSize (towerAncestorPhysicalChildren state d frame).elements
      (fun a => ∃ i, towerPhysicalMinimumExit state frame a.val = some i ∧ i.val < d) := by
  classical
  let vertices := (towerAncestorPhysicalChildren state d frame).elements
  let hit := fun (a : {b // frame.region (d + 1) b}) (i : Fin d) => towerPhysicalMinimumExit state frame a.val = some i.castSucc
  have pointwise : ∀ a, ((finListing d).elements.map (fun i => if hit a i then 1 else 0)).sum =
      if ∃ i, towerPhysicalMinimumExit state frame a.val = some i ∧ i.val < d then 1 else 0 := by
    intro a
    dsimp only [hit]
    cases found : towerPhysicalMinimumExit state frame a.val with
    | none => simp [sum_map_zero_weights]
    | some k =>
      by_cases before : k.val < d
      · let i : Fin d := ⟨k.val, before⟩
        have same : i.castSucc = k := Fin.ext rfl
        have pred : (fun j : Fin d => if some k = some j.castSucc then 1 else 0) =
            (fun j => if j = i then 1 else 0) := by
          funext j
          have iffSame : some k = some j.castSucc ↔ j = i := by
            constructor
            · intro eq
              have val := congrArg Fin.val (Option.some.inj eq)
              exact Fin.ext val.symm
            · intro eq
              exact congrArg some (same.symm.trans (congrArg Fin.castSucc eq.symm))
          simp only [iffSame]
        rw [pred, sum_map_single_weight (finListing d).nodup i ((finListing d).complete i) 1]
        simp only [Option.some.injEq]
        simp [before]
      · have absent : ∀ j : Fin d, ¬ some k = some j.castSucc := by
          intro j eq
          have values := congrArg Fin.val (Option.some.inj eq)
          have bound := j.isLt
          simp only [Fin.val_castSucc] at values
          omega
        have zeros : (fun j : Fin d => if some k = some j.castSucc then 1 else 0) = fun _ => 0 := by
          funext j
          rw [ite_eq_right (absent j)]
        rw [zeros, sum_map_zero_weights]
        simp [before]
  calc
    _ = ((finListing d).elements.map (fun i => (vertices.map (fun a => if hit a i then 1 else 0)).sum)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      calc
        _ = _ := bipartite_selection_degree_sum vertices (fun a => hit a i)
        _ = _ := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro a _
          by_cases chosen : hit a i <;> simp [chosen]
    _ = (vertices.map (fun a => ((finListing d).elements.map (fun i => if hit a i then 1 else 0)).sum)).sum :=
      sum_map_exchange (finListing d).elements vertices _
    _ = (vertices.map (fun a => if ∃ i, towerPhysicalMinimumExit state frame a.val = some i ∧ i.val < d then 1 else 0)).sum :=
      congrArg List.sum (List.map_congr_left (fun a _ => pointwise a))
    _ = _ := by
      rw [bipartite_selection_degree_sum]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      by_cases chosen : ∃ i, towerPhysicalMinimumExit state frame a.val = some i ∧ i.val < d <;> simp [chosen]

theorem tower_ancestor_histogram_return_columns (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) (entry : {b // frame.region d b}) :
    ((finListing d).elements.map (fun i => towerAncestorHistogram state d frame i.castSucc)).sum =
    selectionSize (towerAncestorPhysicalChildren state d frame).elements
      (fun a => returnRelation state.relation (frame.region d) entry
        (some (towerAncestorParentSource state d frame a)) none) :=
  (tower_ancestor_histogram_prefix state d frame).trans (tower_ancestor_free_population state d frame entry)

theorem tower_ancestor_histogram_settled_columns (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) (entry : {b // frame.region d b}) :
    towerAncestorHistogram state d frame ⟨d, by omega⟩ =
    selectionSize (towerAncestorPhysicalChildren state d frame).elements
      (fun a => (∃ target, ¬ towerAncestorReturnChild state d frame target ∧
        returnRelation state.relation (frame.region d) entry
          (some (towerAncestorParentSource state d frame a)) target) ∧
        ¬ returnRelation state.relation (frame.region d) entry
          (some (towerAncestorParentSource state d frame a)) none) :=
  tower_ancestor_mandatory_population state d frame entry

end ReducibleFlow.Formal

