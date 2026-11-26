module
public import FlatMarkedReturnAvoidanceFirstDegree
public import FlatMarkedCanonicalTerminalJointCount

@[expose] public section

/-! The canonical terminal graph plus ALL restored onlyR bits, ALL forbidden
rows and actual first mark degree form one complete uniquely counted population. -/
namespace ReducibleFlow.Formal
universe u
open Classical

public theorem firstDegreeOneCoordinateFiber
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) (positive : 0<c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    (forbidden : V → Prop)
    (terminalLabels : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel ((k,g)::rest) allocation.tag v)
    (terminal : (flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation (fun _ => False)).Terminal) :
    finiteCardinality ⟨subtypeListing (flatMarkedRecursiveCodeListing ((k,g)::rest) c vertices h allocation)
      (fun code => ((flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation (fun _ => False)).terminal code=terminal ∧
        (flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation forbidden).avoids code) ∧
        selectionSize vertices.elements (fun v =>
          ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code).val
            (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark v)=t)⟩ =
      flatMarkedRecursiveAvoidanceFirstDegreeNative k g rest c (selectionSize vertices.elements forbidden) t := by
  let labels := flatMarkedTerminalCoordinateLabels ((k,g)::rest) c vertices h allocation forbidden (fun _ => False)
  have same : (fun code => (flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation (fun _ => False)).terminal code=terminal ∧
      (flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation forbidden).avoids code) =
      (fun code => (flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation forbidden).terminal code=labels.backward terminal ∧
        (flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation forbidden).avoids code) := by
    funext code
    apply propext
    constructor
    · rintro ⟨getter,rows⟩
      refine ⟨?_,rows⟩
      apply label_iso_injective labels
      rw [labels.right_inverse,flat_marked_terminal_coordinate_labels_ACTUAL_getter]
      exact getter
    · rintro ⟨getter,rows⟩
      refine ⟨?_,rows⟩
      rw [← flat_marked_terminal_coordinate_labels_ACTUAL_getter ((k,g)::rest) c vertices h allocation forbidden (fun _ => False) code]
      change labels.forward ((flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation forbidden).terminal code)=terminal
      rw [getter,labels.right_inverse]
  have wholeSame : (fun code =>
      ((flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation (fun _ => False)).terminal code=terminal ∧
        (flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation forbidden).avoids code) ∧
        selectionSize vertices.elements (fun v => ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code).val
          (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark v)=t) =
      (fun code =>
      ((flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation forbidden).terminal code=labels.backward terminal ∧
        (flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation forbidden).avoids code) ∧
        selectionSize vertices.elements (fun v => ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code).val
          (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark v)=t) := by
    funext code
    exact congrArg (fun predicate => predicate ∧ selectionSize vertices.elements
      (fun v => ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code).val
        (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark v)=t) (congrFun same code)
  rw [wholeSame]
  exact flat_marked_recursive_row_avoidance_WHOLE_terminal_FIRST_degree_fiber k g rest c t positive vertices h allocation
    forbidden terminalLabels (labels.backward terminal)

noncomputable def flatMarkedCanonicalTerminalFirstDegreeJointListing
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    (forbidden : V → Prop) {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none=(flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor core.1.val.val r a} → Prop) :=
  subtypeListing (flatMarkedRecursiveCodeListing ((k,g)::rest) c vertices h allocation)
    (fun code => (∃ bits : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a},
      (flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation (fun _ => False)).terminal code =
        flatMarkedActualCompletedTerminalPayload ((k,g)::rest) c vertices h allocation (fun _ => False) interiors labels roots r core bits.val ∧
      (flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation forbidden).avoids code) ∧
      selectionSize vertices.elements (fun v =>
        ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code).val
          (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark v)=t)

public theorem firstDegreeBitsInjective
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none=(flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) {first second : FlatMarkedOnlyRBits core.1.val.val r}
    (same : flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core first =
      flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core second) : first=second := by
  funext a
  apply propext
  have one := (flat_marked_actual_completed_terminal_payload_return_bits_FULL_q kg c vertices h allocation
    (fun _ => False) interiors labels roots r core first).2.1 a
  have two := (flat_marked_actual_completed_terminal_payload_return_bits_FULL_q kg c vertices h allocation
    (fun _ => False) interiors labels roots r core second).2.1 a
  rw [same] at one
  exact ⟨fun bit => Classical.byContradiction (fun off => (one.mp (two.mpr off)) bit),
    fun bit => Classical.byContradiction (fun off => (two.mp (one.mpr off)) bit)⟩

public theorem firstDegreeSigmaSubtypeExt {A B : Type u} {P : A → B → Prop}
    {first second : (a : A) × {b // P a b}} (one : first.1=second.1) (two : first.2.val=second.2.val) : first=second := by
  cases first with
  | mk a b => cases second with
    | mk x y =>
      dsimp only at one two
      cases one
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext two))

theorem flat_marked_canonical_terminal_joint_WHOLE_FIRST_degree_native_count
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) (positive : 0<c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    (forbidden : V → Prop)
    (terminalLabels : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel ((k,g)::rest) allocation.tag v)
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none=(flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor core.1.val.val r a} → Prop) :
    finiteCardinality ⟨flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation forbidden
      interiors labels roots r core selected⟩ =
      2^(graphMonopolyCount interiors core.1.val.val r -
        selectionSize (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)).elements selected) *
      flatMarkedRecursiveAvoidanceFirstDegreeNative k g rest c (selectionSize vertices.elements forbidden) t := by
  let bits := avoidingPredicateListing (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)) selected
  let frame := flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation (fun _ => False)
  let rows := flatMarkedRecursiveRowAvoidance ((k,g)::rest) c vertices h allocation forbidden
  let payload := flatMarkedActualCompletedTerminalPayload ((k,g)::rest) c vertices h allocation (fun _ => False) interiors labels roots r core
  let degree := fun code : (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).Code =>
    selectionSize vertices.elements (fun v =>
      ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code).val
        (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark v)=t
  let fibers := fun bit : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a} =>
    subtypeListing (flatMarkedRecursiveCodeListing ((k,g)::rest) c vertices h allocation)
      (fun code => (frame.terminal code=payload bit.val ∧ rows.avoids code) ∧ degree code)
  let total := sigmaListing bits fibers
  let whole := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation forbidden interiors labels roots r core selected
  have count : finiteCardinality ⟨whole⟩ = finiteCardinality ⟨total⟩ := by
    let forward := fun value : (bit : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a}) ×
        {code // (frame.terminal code=payload bit.val ∧ rows.avoids code) ∧ degree code} =>
      (⟨value.2.val,⟨value.1,value.2.property.1⟩,value.2.property.2⟩ :
        {code // (∃ bit : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a},
          frame.terminal code=payload bit.val ∧ rows.avoids code) ∧ degree code})
    let backward := fun value : {code // (∃ bit : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a},
        frame.terminal code=payload bit.val ∧ rows.avoids code) ∧ degree code} =>
      (⟨Classical.choose value.property.1,⟨value.val,Classical.choose_spec value.property.1,value.property.2⟩⟩ :
        (bit : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a}) ×
          {code // (frame.terminal code=payload bit.val ∧ rows.avoids code) ∧ degree code})
    apply (cardinality_bijection ⟨total⟩ ⟨whole⟩ forward backward ?_ ?_).symm
    · intro value
      have samePayload : payload (backward (forward value)).1.val=payload value.1.val :=
        (backward (forward value)).2.property.1.1.symm.trans value.2.property.1.1
      have sameBits : (backward (forward value)).1=value.1 := Subtype.ext
        (firstDegreeBitsInjective ((k,g)::rest) c vertices h allocation interiors labels roots r core samePayload)
      exact firstDegreeSigmaSubtypeExt sameBits rfl
    · intro value
      rfl
  rw [count,cardinality_sigma bits (fun bit => ⟨fibers bit⟩) ⟨total⟩]
  have each : ∀ bit, finiteCardinality ⟨fibers bit⟩ =
      flatMarkedRecursiveAvoidanceFirstDegreeNative k g rest c (selectionSize vertices.elements forbidden) t := by
    intro bit
    exact firstDegreeOneCoordinateFiber k g rest c t positive vertices h allocation forbidden terminalLabels (payload bit.val)
  have constant := List.map_congr_left (l := bits.elements) (fun bit member => each bit)
  rw [constant,sum_map_constant,← cardinality_from_listing ⟨bits⟩ bits,
    flat_marked_onlyR_selected_bits_off_count interiors core.1.val.val r selected]

end ReducibleFlow.Formal

