module
public import FlatMarkedFirstDegreeRemainingStrong
public import StandaloneValidHeaderFMMIsCoreRows

@[expose] public section

/-! FULL physical return q and first-mark T observations for the literal completion cohorts. -/
namespace ReducibleFlow.Formal
universe u
public abbrev firstCoreObservationCarrier {A : Type u} (_ : FiniteListing A) := A

theorem standalone_valid_header_fmm_skip_completion_FIRST_degree_physical_FULL_q_T_observation
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) (observe : Nat → Nat → Int) :
    let frame := flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)
    let population := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint ((k,g)::rest) c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False)
    let strong := subtypeListing population (fun code =>
      Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code.val).val
        (fun v => v ≠ frame.physical (labels.forward (some r)))))
    (strong.elements.map (fun code => observe (graphInDegree vertices
      ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code.val.val).val
        (frame.physical (labels.forward (some r)))) (selectionSize vertices.elements (fun v =>
      ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code.val.val).val
        (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark v)))).sum =
      observe (flatMarkedReturnCoreCodeKey interiors r core).1 t *
        standaloneValidHeaderFMMReturnCompletionSource ((k,g)::rest) c (flatMarkedReturnCoreCodeKey interiors r core).2 true * (flatMarkedConePortalNative (1+k) t).toNat := by
  let frame := flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)
  let population := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
    (flatMarkedCanonicalReturnSelectedFootprint ((k,g)::rest) c vertices h allocation labels r core (fun _ => False))
    interiors labels roots r core (fun _ => False)
  let strong := subtypeListing population (fun code =>
    Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code.val).val
      (fun v => v ≠ frame.physical (labels.forward (some r)))))
  have keys : ∀ code : firstCoreObservationCarrier strong, graphInDegree vertices
      ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code.val.val).val
        (frame.physical (labels.forward (some r))) = (flatMarkedReturnCoreCodeKey interiors r core).1 := by
    intro code
    obtain ⟨bits, getter, _⟩ := code.val.property.1
    exact flat_marked_canonical_WHOLE_return_FULL_q_FSP1_key ((k,g)::rest) c vertices h allocation interiors labels roots r core bits.val
      code.val.val getter
  have constant : (strong.elements.map (fun code => observe (graphInDegree vertices
      ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code.val.val).val
        (frame.physical (labels.forward (some r)))) (selectionSize vertices.elements (fun v =>
      ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code.val.val).val
        (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark v)))) =
      strong.elements.map (fun _ => observe (flatMarkedReturnCoreCodeKey interiors r core).1 t) :=
    List.map_congr_left (fun code _ => by rw [keys code, code.val.property.2])
  have summed := congrArg List.sum constant
  have count := standalone_valid_header_fmm_skip_completion_FIRST_degree_WHOLE_remaining_Strong_count k g rest c t positive
    vertices h allocation interiors labels roots r core
  have result := summed.trans ((finite_listing_constant_integer strong _).trans
    (congrArg (fun value => observe (flatMarkedReturnCoreCodeKey interiors r core).1 t * value) count.symm))
  exact result.trans (Int.mul_assoc _ _ _).symm

theorem standalone_valid_header_fmm_FSP1_FIRST_degree_WHOLE_physical_core_cohorts
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat) (positive : 0 < c)
    {CacheOther V : Type} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    {Other : Type} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache) (observe : Nat → Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMReturnCoreQuery c cache).1
      (fun key => observe key.1 t * standaloneValidHeaderFMMReturnCompletionSource ((k,g)::rest) c key.2 true *
        (flatMarkedConePortalNative (1+k) t).toNat) =
      ((flatMarkedReturnCoreCodeListing interiors r).elements.map (fun core =>
        let frame := flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)
    let population := flatMarkedCanonicalTerminalFirstDegreeJointListing k g rest c t vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint ((k,g)::rest) c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False)
    let strong := subtypeListing population (fun code =>
      Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code.val).val
        (fun v => v ≠ frame.physical (labels.forward (some r)))))
    (strong.elements.map (fun code => observe (graphInDegree vertices
      ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code.val.val).val
        (frame.physical (labels.forward (some r)))) (selectionSize vertices.elements (fun v =>
      ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code.val.val).val
        (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark v)))).sum)).sum := by
  let frame := flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)
  have population := bijection_listing_length (optionListing interiors) frame.vertices
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [option_listing_size, flat_marked_actual_terminal_core_population ((k,g)::rest) c positive vertices h allocation (fun _ => False)] at population
  have size : interiors.elements.length = c-1 := by omega
  let weight := fun key : Nat × Nat => observe key.1 t *
    standaloneValidHeaderFMMReturnCompletionSource ((k,g)::rest) c key.2 true *
      (flatMarkedConePortalNative (1+k) t).toNat
  have table := standalone_valid_header_fmm_return_core_query_original_dag_weight c interiors r size cache cacheValid weight
  have codes := flat_marked_return_core_code_weighted_count interiors r c size weight
  apply (table.trans codes.symm).trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro core _
  exact (standalone_valid_header_fmm_skip_completion_FIRST_degree_physical_FULL_q_T_observation
    k g rest c t positive vertices h allocation interiors labels roots r core observe).symm

end ReducibleFlow.Formal

