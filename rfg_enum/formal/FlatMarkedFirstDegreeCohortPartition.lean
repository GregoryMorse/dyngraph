module
public import FlatMarkedFirstDegreeCoreObservation
public import FlatMarkedCoreReturnCohortPartition

@[expose] public section

/-! Exact first-degree refinement of the literal return-core extraction/assembly partition. -/
namespace ReducibleFlow.Formal
universe u
open Classical
public abbrev firstPartitionCarrier {A : Type u} (_ : FiniteListing A) := A

theorem flat_marked_core_return_FIRST_degree_WHOLE_literal_weighted_partition
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) 
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (weight : (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).Code → Int) :
    let kg := (k,g)::rest
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    let degree := fun code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code =>
      selectionSize vertices.elements (fun v => ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
        (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v)
    ((subtypeListing (flatMarkedLiteralCoreReturnListing kg c vertices h allocation labels r)
      (fun code => degree code.val=t)).elements.map (fun code => weight code.val.val)).sum =
      ((flatMarkedReturnCoreCodeListing interiors r).elements.map (fun core =>
        let population := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
          (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
          interiors labels roots r core (fun _ => False)
        ((subtypeListing population (fun code => Strong (inducedRelation
          ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val).val
          (fun v => v ≠ frame.physical (labels.forward (some r)))))).elements.map
            (fun code => weight code.val.val)).sum)).sum := by
  let kg := (k,g)::rest
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  let degree := fun code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code =>
    selectionSize vertices.elements (fun v => ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
      (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v)
  let literal := flatMarkedLiteralCoreReturnListing kg c vertices h allocation labels r
  have restricted := weighted_subtype_sum_integer literal (fun code => degree code.val=t)
    (fun code => weight code.val)
  have partition := flat_marked_core_return_WHOLE_literal_code_weighted_partition kg c vertices h allocation
    interiors labels roots r (fun code => if degree code=t then weight code else 0)
  apply (restricted.trans partition).trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro core _
  let oldPopulation := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
    (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
    interiors labels roots r core (fun _ => False)
  let oldStrong := flatMarkedCoreReturnStrongCohortListing kg c vertices h allocation interiors labels roots r core
  let refinedOld := subtypeListing oldStrong (fun code => degree code.val.val=t)
  let population := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
    (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
    interiors labels roots r core (fun _ => False)
  let strong := subtypeListing population (fun code => Strong (inducedRelation
    ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val).val
    (fun v => v ≠ frame.physical (labels.forward (some r)))))
  let iso : LabelIso (firstPartitionCarrier refinedOld) (firstPartitionCarrier strong) := {
    forward := fun code => ⟨⟨code.val.val.val, code.val.val.property, code.property⟩, code.val.property⟩
    backward := fun code => ⟨⟨⟨code.val.val, code.val.property.1⟩, code.property⟩, code.val.property.2⟩
    left_inverse := fun code => by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; rfl
    right_inverse := fun code => by apply Subtype.ext; apply Subtype.ext; rfl }
  have moved := weighted_sum_relabel_integer refinedOld strong iso
    (fun code => weight code.val.val.val) (fun code => weight code.val.val) (fun _ => rfl)
  have filtered := weighted_subtype_sum_integer oldStrong (fun code => degree code.val.val=t)
    (fun code => weight code.val.val)
  exact filtered.symm.trans moved

theorem standalone_valid_header_fmm_FSP1_FIRST_degree_WHOLE_literal_return_count
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) (positive : 0 < c)
    {CacheOther V : Type} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    {Other : Type} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache) (observe : Nat → Nat → Int) :
    let kg := (k,g)::rest
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    let degree := fun code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code =>
      selectionSize vertices.elements (fun v => ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
        (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v)
    weightedTableObservation (standaloneValidHeaderFMMReturnCoreQuery c cache).1
      (fun key => observe key.1 t * standaloneValidHeaderFMMReturnCompletionSource ((k,g)::rest) c key.2 true *
        (flatMarkedConePortalNative (1+k) t).toNat) =
      ((subtypeListing (flatMarkedLiteralCoreReturnListing kg c vertices h allocation labels r)
        (fun code => degree code.val=t)).elements.map (fun code =>
          observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val.val).val
            (frame.physical (labels.forward (some r)))) (degree code.val.val))).sum := by
  let kg := (k,g)::rest
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  let degree := fun code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code =>
    selectionSize vertices.elements (fun v => ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
      (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v)
  have table := standalone_valid_header_fmm_FSP1_FIRST_degree_WHOLE_physical_core_cohorts
    k g rest c t positive vertices h allocation interiors labels roots r cache cacheValid observe
  have partition := flat_marked_core_return_FIRST_degree_WHOLE_literal_weighted_partition
    k g rest c t vertices h allocation interiors labels roots r
    (fun code => observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
      (frame.physical (labels.forward (some r)))) (degree code))
  exact table.trans partition.symm

theorem flat_marked_first_mark_terminal_interior_return_g_zero
    (k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    (r : V) (terminal : FlatMarkedTerminalFrameLabel ((k,g)::rest) allocation.tag r)
    (different : r ≠ h)
    (code : (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).Code) :
    ¬ ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code).val
      (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark r := by
  intro edge
  have source := flat_marked_recursive_terminal_interior_incoming_source_terminal ((k,g)::rest) c vertices h allocation
    r terminal different code _ edge
  have tagged := (flat_marked_recursive_frame_first_portal vertices h k g c rest allocation _).mpr rfl
  rcases source with absent | last
  · rw [tagged] at absent
    cases absent
  · rw [tagged] at last
    have zero := Option.some.inj last
    simp only [List.length_cons] at zero
    omega

theorem flat_marked_actual_terminal_core_return_first_mark_g_zero
    (k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    {Other : Type u} (_interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other)
    (code : (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).Code) :
    let frame := flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)
    ¬ ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code).val
      (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark
      (frame.physical (labels.forward (some r))) := by
  let frame := flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)
  have different : frame.physical (labels.forward (some r)) ≠ h := by
    intro same
    have atEntry := frame.physical_injective (same.trans frame.physical_entry.symm)
    have impossible := label_iso_injective labels (atEntry.trans roots.symm)
    cases impossible
  exact flat_marked_first_mark_terminal_interior_return_g_zero k g rest c vertices h allocation _
    (flat_marked_actual_terminal_core_physical_labels ((k,g)::rest) c vertices h allocation
      (fun _ => False) (labels.forward (some r))) different code

end ReducibleFlow.Formal

