module
public import FlatMarkedTerminalPhysicalExhaustion
public import FlatMarkedWholeProfileNativeCount

@[expose] public section

/-! Whole original profile graphs with physical return in the canonical terminal
core. BOTH graph/code maps retain return-only-entry, remaining Strong and FULL q. -/
namespace ReducibleFlow.Formal
universe u
open Classical

public abbrev fmmReturnListingCarrier {A : Type u} (_ : FiniteListing A) := A

def FlatMarkedPhysicalReturnClauses {V : Type u} (h r : V) (graph : FlatStrongGraph V h) : Prop :=
  (∀ b, graph.val r b → b = h) ∧ Strong (inducedRelation graph.val (fun v => v ≠ r))

noncomputable def FlatMarkedCanonicalTerminalReturnProfile {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (kg : List (Nat × Nat)) (c : Nat)
    (graph : FlatMarkedWholeProfileGraph vertices h x kg c) : Prop :=
  (flatMarkedWholeGraphToCode vertices h x kg c graph).val.1.tag r = some (3 * kg.length) ∧
    FlatMarkedPhysicalReturnClauses h r graph.val

noncomputable def flatMarkedOriginalReturnProfileGraphListing {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (kg : List (Nat × Nat)) (c : Nat) :=
  subtypeListing (flatMarkedWholeProfileGraphListing vertices h x kg c)
    (FlatMarkedCanonicalTerminalReturnProfile vertices h x r kg c)

noncomputable def flatMarkedOriginalReturnAllocationCodeListing {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (core : 2 ≤ c) :=
  sigmaListing (flatMarkedCoreReturnFixedAllocationListing vertices h x r hx hr xr kg nonempty c core)
    (fun allocation => subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation.val)
      (fun code => FlatMarkedPhysicalReturnClauses h r
        ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code)))

noncomputable def flatMarkedOriginalReturnProfileLabels {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (k g : Nat) (rest : List (Nat × Nat)) (c : Nat) (core : 2 ≤ c) :
    LabelIso (fmmReturnListingCarrier (flatMarkedOriginalReturnProfileGraphListing vertices h x r ((k,g)::rest) c))
      (fmmReturnListingCarrier (flatMarkedOriginalReturnAllocationCodeListing vertices h x r hx hr xr ((k,g)::rest)
        (by simp) c core)) := by
  let kg := (k,g)::rest
  let base := flatMarkedWholeProfileCodeLabels vertices h x kg c (by omega)
  let P := FlatMarkedCanonicalTerminalReturnProfile vertices h x r kg c
  let Q := fun code : FlatMarkedWholeMarkedCode vertices h x kg c =>
    code.val.1.tag r = some (3 * kg.length) ∧ FlatMarkedPhysicalReturnClauses h r (flatMarkedWholeFrameGraph code.val)
  let restricted := markedSubtypeLabels base P Q (fun graph => by
    have same : flatMarkedWholeFrameGraph (base.forward graph).val = graph.val :=
      congrArg Subtype.val (base.left_inverse graph)
    change (base.forward graph).val.1.tag r = some (3 * kg.length) ∧
      FlatMarkedPhysicalReturnClauses h r (flatMarkedWholeFrameGraph (base.forward graph).val) ↔
      (base.forward graph).val.1.tag r = some (3 * kg.length) ∧ FlatMarkedPhysicalReturnClauses h r graph.val
    rw [same])
  let forward := fun value : {code : FlatMarkedWholeMarkedCode vertices h x kg c // Q code} =>
    (⟨⟨value.val.val.1, (fun v => by
      have portal := flat_marked_recursive_frame_first_portal vertices h k g c rest value.val.val.1 v
      have mark := value.val.property
      change (flatMarkedRecursiveFrameInterpreter kg c vertices h value.val.val.1).mark = x at mark
      rw [mark] at portal
      exact portal), value.property.1⟩, ⟨value.val.val.2, value.property.2⟩⟩ :
      fmmReturnListingCarrier (flatMarkedOriginalReturnAllocationCodeListing vertices h x r hx hr xr kg (by simp [kg]) c core))
  let backward := fun value : fmmReturnListingCarrier
      (flatMarkedOriginalReturnAllocationCodeListing vertices h x r hx hr xr kg (by simp [kg]) c core) =>
    (⟨⟨⟨value.1.val, value.2.val⟩, by
      have portal := flat_marked_recursive_frame_first_portal vertices h k g c rest value.1.val
      exact (value.1.property.1 _).mp ((portal _).mpr rfl)⟩, value.1.property.2, value.2.property⟩ :
      {code : FlatMarkedWholeMarkedCode vertices h x kg c // Q code})
  let codes : LabelIso {code : FlatMarkedWholeMarkedCode vertices h x kg c // Q code}
      (fmmReturnListingCarrier (flatMarkedOriginalReturnAllocationCodeListing vertices h x r hx hr xr kg (by simp [kg]) c core)) :=
    ⟨forward, backward, fun _ => rfl, fun _ => rfl⟩
  exact restricted.trans codes

theorem flat_marked_original_return_profile_labels_graph_preserved {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (k g : Nat) (rest : List (Nat × Nat)) (c : Nat) (core : 2 ≤ c)
    (graph : fmmReturnListingCarrier (flatMarkedOriginalReturnProfileGraphListing vertices h x r ((k,g)::rest) c)) :
    let code := (flatMarkedOriginalReturnProfileLabels vertices h x r hx hr xr k g rest c core).forward graph
    (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h code.1.val).assemble code.2.val = graph.val.val := by
  exact congrArg Subtype.val (flat_marked_whole_graph_code_graph vertices h x ((k,g)::rest) c (by omega) graph.val)

theorem flat_marked_original_return_profile_graph_weighted_count
    {V : Type} (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (k g : Nat) (rest : List (Nat × Nat)) (c : Nat) (core : 2 ≤ c) (observe : Nat → Int) :
    ((flatMarkedOriginalReturnProfileGraphListing vertices h x r ((k,g)::rest) c).elements.map
      (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum =
      ((flatMarkedCoreReturnFixedAllocationListing vertices h x r hx hr xr ((k,g)::rest) (by simp) c core).elements.map
        (fun allocation => flatMarkedOriginalCoreReturnObservation ((k,g)::rest) c vertices h x r allocation observe)).sum := by
  let kg := (k,g)::rest
  let allocations := flatMarkedCoreReturnFixedAllocationListing vertices h x r hx hr xr kg (by simp [kg]) c core
  let codes := fun allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r kg c =>
    subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation.val)
      (fun code => FlatMarkedPhysicalReturnClauses h r
        ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code))
  let graphs := flatMarkedOriginalReturnProfileGraphListing vertices h x r kg c
  let labels := flatMarkedOriginalReturnProfileLabels vertices h x r hx hr xr k g rest c core
  let weight := fun value : (allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r kg c) ×
      fmmReturnListingCarrier (codes allocation) => observe (graphInDegree vertices
        ((flatMarkedRecursiveFrameInterpreter kg c vertices h value.1.val).assemble value.2.val).val r)
  have moved := weighted_sum_relabel_integer graphs (sigmaListing allocations codes) labels
    (fun graph => observe (graphInDegree vertices graph.val.val.val r)) weight (fun graph =>
      congrArg (fun E : FlatStrongGraph V h => observe (graphInDegree vertices E.val r))
        (flat_marked_original_return_profile_labels_graph_preserved vertices h x r hx hr xr k g rest c core graph).symm)
  have nested := weighted_sigma_sum_integer allocations codes weight
  have inner : (allocations.elements.map (fun allocation =>
      ((codes allocation).elements.map (fun code => weight ⟨allocation, code⟩)).sum)).sum =
      (allocations.elements.map (fun allocation => flatMarkedOriginalCoreReturnObservation kg c vertices h x r allocation observe)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro allocation _
    dsimp only [codes, weight]
    have filtered := weighted_subtype_sum_integer (flatMarkedRecursiveCodeListing kg c vertices h allocation.val)
      (fun code => FlatMarkedPhysicalReturnClauses h r ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code))
      (fun code => observe (graphInDegree vertices
        ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val r))
    refine filtered.trans ?_
    unfold flatMarkedOriginalCoreReturnObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro code _
    by_cases clauses : FlatMarkedPhysicalReturnClauses h r
        ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code)
    · have actual := clauses
      unfold FlatMarkedPhysicalReturnClauses at actual
      simp only [ite_eq_left clauses, ite_eq_left actual]
    · have actual := clauses
      unfold FlatMarkedPhysicalReturnClauses at actual
      simp only [ite_eq_right clauses, ite_eq_right actual]

  exact moved.trans (nested.trans inner)

theorem standalone_valid_header_fmm_Is_core_rows_WHOLE_original_profile_graph_models
    {CacheOther V : Type} (k g : Nat) (rest : List (Nat × Nat)) (c mult : Nat) (core : 2 ≤ c)
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (shape : FlatMarkedLiteralShape vertices.elements.length ((k,g)::rest) c)
    (labelsNative : flatMarkedLabelsNative (vertices.elements.length - 3)
      (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c) = some mult)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache)
    (table : FiniteWeightedTable Nat) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsCoreRowsQuery ((k,g)::rest) c mult
      (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).1 observe =
      weightedTableObservation table observe +
        ((flatMarkedOriginalReturnProfileGraphListing vertices h x r ((k,g)::rest) c).elements.map
          (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMIsCoreRowsQuery ((k,g)::rest) c mult
        (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).2 := by
  have rows := standalone_valid_header_fmm_Is_core_rows_WHOLE_original_allocations_models
    ((k,g)::rest) c mult core vertices h x r hx hr xr shape labelsNative cache cacheValid table state valid observe
  have graphs := flat_marked_original_return_profile_graph_weighted_count vertices h x r hx hr xr k g rest c core observe
  exact ⟨rows.1.trans (congrArg (fun total => weightedTableObservation table observe + total) graphs.symm), rows.2⟩

end ReducibleFlow.Formal

