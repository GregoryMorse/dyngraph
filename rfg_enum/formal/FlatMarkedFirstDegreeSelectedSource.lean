module
public import FlatMarkedCanonicalTerminalFirstDegree
public import StandaloneValidHeaderFMMSkipConeNative
public import StandaloneValidHeaderFMMExclusionProduct

@[expose] public section

/-! Exact excluded/signed skipcone0 factors for the complete first-degree
population and its ACTUAL selected-unsaved intersections. -/
namespace ReducibleFlow.Formal
universe u
open Classical

public abbrev firstDegreeSourceListingCarrier {A : Type u} (_ : FiniteListing A) := A

theorem standalone_valid_header_fmm_excluded_skip_first_degree_native
    (k g : Nat) (rest : List (Nat × Nat)) (c excluded t : Nat) (bounded : excluded≤c) :
    standaloneValidHeaderFMMShellSource ((k,g)::rest) c (-(excluded:Int)) true *
      (flatMarkedConePortalNative (1+k) t).toNat =
        flatMarkedRecursiveAvoidanceFirstDegreeNative k g rest c excluded t := by
  have shifted : standaloneValidHeaderFMMShellSource ((k,g)::rest) c (-(excluded:Int)) true =
      standaloneValidHeaderFMMShellSource ((k,g)::rest) (c-excluded) 0 true := by
    unfold standaloneValidHeaderFMMShellSource
    rw [standalone_valid_header_fmm_shell_loop_exact,standalone_valid_header_fmm_shell_loop_exact,
      standalone_valid_header_fmm_excluded_shell_product _ c excluded bounded true 0]
  rw [shifted,standalone_valid_header_fmm_skip_first_shell_product,
    standalone_valid_header_fmm_excluded_reverse_native rest c excluded bounded]
  have pool : c-excluded+(rest.map Prod.snd).sum = c+(rest.map Prod.snd).sum-excluded := by omega
  rw [pool]
  unfold flatMarkedRecursiveAvoidanceFirstDegreeNative
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem flat_marked_canonical_first_degree_selected_footprint_WHOLE_source_count
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) (positive : 0<c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none=(flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor core.1.val.val r a} → Prop) :
    let j := selectionSize (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)).elements selected
    finiteCardinality ⟨flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint ((k,g)::rest) c vertices h allocation labels r core selected)
      interiors labels roots r core selected⟩ =
      2^(graphMonopolyCount interiors core.1.val.val r-j) *
        standaloneValidHeaderFMMShellSource ((k,g)::rest) c (-1-(j:Int)) true *
          (flatMarkedConePortalNative (1+k) t).toNat := by
  let kg := (k,g)::rest
  let forbidden := flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core selected
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  let f : Other → V := fun a => frame.physical (labels.forward (some a))
  have inj : ∀ {a b}, f a=f b → a=b := by
    intro a b same
    exact Option.some.inj (label_iso_injective labels (frame.physical_injective same))
  have terminal : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel kg allocation.tag v := by
    rintro v (same | ⟨a,same,chosen⟩)
    · exact same.symm ▸ flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation
        (fun _ => False) (labels.forward (some r))
    · exact same ▸ flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation
        (fun _ => False) (labels.forward (some a.val))
  have size : selectionSize vertices.elements forbidden =
      1+selectionSize (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)).elements selected :=
    flat_marked_injected_return_selected_footprint_size interiors vertices f inj core.1.val.val r core.1.property selected
  have budget := flat_marked_terminal_forbidden_budget kg c positive vertices h allocation forbidden terminal
  have native := standalone_valid_header_fmm_excluded_skip_first_degree_native k g rest c
    (selectionSize vertices.elements forbidden) t budget
  have delta : -(selectionSize vertices.elements forbidden:Int) =
      -1-(selectionSize (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)).elements selected:Int) := by
    rw [size,Int.natCast_add]
    omega
  rw [flat_marked_canonical_terminal_joint_WHOLE_FIRST_degree_native_count k g rest c t positive vertices h allocation
    forbidden terminal interiors labels roots r core selected,← native,delta]
  simp only [Nat.mul_assoc]

theorem flat_marked_canonical_FIRST_degree_ACTUAL_selected_unsaved_intersection_source_count
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) (positive : 0<c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none=(flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor core.1.val.val r a} → Prop) :
    let kg := (k,g)::rest
    let population := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False)
    let events := subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)
    let j := selectionSize events.elements selected
    finiteCardinality ⟨selectedEventListing population events
      (fun code => flatMarkedCanonicalUnsavedEvent kg c vertices h allocation labels r core code.val) selected⟩ =
      2^(graphMonopolyCount interiors core.1.val.val r-j) *
        standaloneValidHeaderFMMShellSource kg c (-1-(j:Int)) true * (flatMarkedConePortalNative (1+k) t).toNat := by
  let kg := (k,g)::rest
  let population := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
    (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
    interiors labels roots r core (fun _ => False)
  let events := subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)
  let hit := fun code : {code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code //
    (∃ bits : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, False → ¬ bits a},
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
        flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits.val ∧
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
        (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))).avoids code) ∧
    selectionSize vertices.elements (fun v => ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
      (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v)=t} =>
      flatMarkedCanonicalUnsavedEvent kg c vertices h allocation labels r core code.val
  let intersections := selectedEventListing population events hit selected
  let joint := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
    (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core selected)
    interiors labels roots r core selected
  have counts : finiteCardinality ⟨intersections⟩ = finiteCardinality ⟨joint⟩ := by
    let forward := fun value : {code : {code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code //
      (∃ bits : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, False → ¬ bits a},
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
          flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits.val ∧
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
          (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))).avoids code) ∧
        selectionSize vertices.elements (fun v => ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
          (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v)=t} //
      SelectionHit events.elements (hit code) selected} =>
        (⟨value.val.val,(flat_marked_canonical_selected_unsaved_intersection_BOTH_conditions kg c vertices h allocation
          interiors labels roots r core selected value.val.val).mp
          ⟨value.val.property.1,fun a chosen => value.property a (events.complete a) chosen⟩,value.val.property.2⟩ :
          {code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code //
            (∃ bits : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a},
              (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
                flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits.val ∧
              (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
                (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core selected)).avoids code) ∧
              selectionSize vertices.elements (fun v => ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
                (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v)=t})
    let backward := fun value : {code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code //
      (∃ bits : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a},
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
          flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits.val ∧
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
          (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core selected)).avoids code) ∧
        selectionSize vertices.elements (fun v => ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
          (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v)=t} =>
      let facts := (flat_marked_canonical_selected_unsaved_intersection_BOTH_conditions kg c vertices h allocation
        interiors labels roots r core selected value.val).mpr value.property.1
      (⟨⟨value.val,facts.1,value.property.2⟩,fun a _ chosen => facts.2 a chosen⟩ :
        {code : {code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code //
          (∃ bits : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, False → ¬ bits a},
            (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
              flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits.val ∧
            (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
              (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))).avoids code) ∧
            selectionSize vertices.elements (fun v => ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
              (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v)=t} // SelectionHit events.elements (hit code) selected})
    exact cardinality_bijection ⟨intersections⟩ ⟨joint⟩ forward backward (fun _ => rfl) (fun _ => rfl)
  exact counts.trans (flat_marked_canonical_first_degree_selected_footprint_WHOLE_source_count
    k g rest c t positive vertices h allocation interiors labels roots r core selected)

theorem flat_marked_canonical_FIRST_degree_ACTUAL_unsaved_avoidance_signed_subset_source_count
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) :
    let population := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint ((k,g)::rest) c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False)
    let events := subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)
    let hit := fun (code : firstDegreeSourceListingCarrier population) => flatMarkedCanonicalUnsavedEvent ((k,g)::rest) c vertices h allocation labels r core code.val
    (finiteCardinality ⟨subtypeListing population (fun code => ¬ SomeHit events.elements (hit code))⟩ : Int) =
      ((predicateCandidates events.elements).map (fun selected =>
        let j := selectionSize events.elements selected
        AlternatingSign j *
          ((2 ^ (graphMonopolyCount interiors core.1.val.val r - j) *
            standaloneValidHeaderFMMShellSource ((k,g)::rest) c (-1 - (j : Int)) true * (flatMarkedConePortalNative (1+k) t).toNat : Nat) : Int))).sum := by
  let population := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
    (flatMarkedCanonicalReturnSelectedFootprint ((k,g)::rest) c vertices h allocation labels r core (fun _ => False))
    interiors labels roots r core (fun _ => False)
  let events := subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)
  let hit := fun (code : firstDegreeSourceListingCarrier population) => flatMarkedCanonicalUnsavedEvent ((k,g)::rest) c vertices h allocation labels r core code.val
  have sieve := selected_event_avoidance_count population events hit
  apply sieve.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [flat_marked_canonical_FIRST_degree_ACTUAL_selected_unsaved_intersection_source_count k g rest c t positive vertices h allocation
    interiors labels roots r core selected]

theorem flat_marked_canonical_FIRST_degree_ACTUAL_unsaved_avoidance_signed_binomial_source_count
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) :
    let population := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint ((k,g)::rest) c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False)
    let events := subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)
    let ro := graphMonopolyCount interiors core.1.val.val r
    let hit := fun code => flatMarkedCanonicalUnsavedEvent ((k,g)::rest) c vertices h allocation labels r core code.val
    (finiteCardinality ⟨subtypeListing population (fun code => ¬ SomeHit events.elements (hit code))⟩ : Int) =
      IntPrefixSum (ro + 1) (fun j => (Binomial ro j : Int) * AlternatingSign j *
        ((2 ^ (ro - j) * standaloneValidHeaderFMMShellSource ((k,g)::rest) c (-1 - (j : Int)) true * (flatMarkedConePortalNative (1+k) t).toNat : Nat) : Int)) := by
  let events := subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)
  let ro := graphMonopolyCount interiors core.1.val.val r
  have grouped := subset_integer_size_sum events
    (fun j => AlternatingSign j * ((2 ^ (ro - j) *
      standaloneValidHeaderFMMShellSource ((k,g)::rest) c (-1 - (j : Int)) true * (flatMarkedConePortalNative (1+k) t).toNat : Nat) : Int))
  have size : events.elements.length = ro :=
    selection_size_listing interiors (OnlyOutputNeighbor core.1.val.val r)
  rw [size] at grouped
  have actual := flat_marked_canonical_FIRST_degree_ACTUAL_unsaved_avoidance_signed_subset_source_count k g rest c t positive vertices h allocation
    interiors labels roots r core
  exact actual.trans (grouped.trans (congrArg (IntPrefixSum (ro + 1))
    (funext (fun j => (Int.mul_assoc (Binomial ro j : Int) (AlternatingSign j) _).symm))))


end ReducibleFlow.Formal

