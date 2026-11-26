module
public import FlatMarkedLastConeRecursiveCount
public import FlatMarkedOriginalReturnProfileGraphs

@[expose] public section

/-! Literal original profile graphs with return in the last cone interior:
BOTH graph/code maps and whole physical fixed-role label sum. -/
namespace ReducibleFlow.Formal
universe u
open Classical

public abbrev lastGraphListingCarrier {A : Type u} (_ : FiniteListing A) := A

public theorem lastOriginalFirstPortal {V : Type u} (vertices : FiniteListing V) (h : V)
    (front : List (Nat × Nat)) (k g c : Nat)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups (front ++ [(k,g)]) c)) (v : V) :
    allocation.tag v = some 0 ↔ v = (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation).mark := by
  cases front with
  | nil => exact flat_marked_recursive_frame_first_portal vertices h k g c [] allocation v
  | cons first rest => exact flat_marked_recursive_frame_first_portal vertices h first.1 first.2 c (rest ++ [(k,g)]) allocation v

noncomputable def FlatMarkedCanonicalLastConeReturnProfile {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (front : List (Nat × Nat)) (k g c : Nat)
    (graph : FlatMarkedWholeProfileGraph vertices h x (front ++ [(k,g)]) c) : Prop :=
  (flatMarkedWholeGraphToCode vertices h x (front ++ [(k,g)]) c graph).val.1.tag r = some (3 * front.length + 1) ∧
    FlatMarkedPhysicalReturnClauses h r graph.val

noncomputable def flatMarkedOriginalLastConeProfileGraphListing {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (front : List (Nat × Nat)) (k g c : Nat) :=
  subtypeListing (flatMarkedWholeProfileGraphListing vertices h x (front ++ [(k,g)]) c)
    (FlatMarkedCanonicalLastConeReturnProfile vertices h x r front k g c)

noncomputable def flatMarkedOriginalLastConeAllocationCodeListing {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (interior : 1 ≤ k) :=
  sigmaListing (flatMarkedLastConeFixedAllocationListing vertices h x r hx hr xr front k g c interior)
    (fun allocation => subtypeListing (flatMarkedRecursiveCodeListing (front ++ [(k,g)]) c vertices h allocation.val)
      (fun code => FlatMarkedPhysicalReturnClauses h r
        ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).assemble code)))

noncomputable def flatMarkedOriginalLastConeProfileLabels {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (positive : 0 < c) (interior : 1 ≤ k) :
    LabelIso (lastGraphListingCarrier (flatMarkedOriginalLastConeProfileGraphListing vertices h x r front k g c))
      (lastGraphListingCarrier (flatMarkedOriginalLastConeAllocationCodeListing vertices h x r hx hr xr front k g c interior)) := by
  let kg := front ++ [(k,g)]
  let base := flatMarkedWholeProfileCodeLabels vertices h x kg c positive
  let P := FlatMarkedCanonicalLastConeReturnProfile vertices h x r front k g c
  let Q := fun code : FlatMarkedWholeMarkedCode vertices h x kg c =>
    code.val.1.tag r = some (3 * front.length + 1) ∧ FlatMarkedPhysicalReturnClauses h r (flatMarkedWholeFrameGraph code.val)
  let restricted := markedSubtypeLabels base P Q (fun graph => by
    have same : flatMarkedWholeFrameGraph (base.forward graph).val = graph.val :=
      congrArg Subtype.val (base.left_inverse graph)
    change (base.forward graph).val.1.tag r = some (3 * front.length + 1) ∧
      FlatMarkedPhysicalReturnClauses h r (flatMarkedWholeFrameGraph (base.forward graph).val) ↔
      (base.forward graph).val.1.tag r = some (3 * front.length + 1) ∧ FlatMarkedPhysicalReturnClauses h r graph.val
    rw [same])
  let forward := fun value : {code : FlatMarkedWholeMarkedCode vertices h x kg c // Q code} =>
    (⟨⟨value.val.val.1,(fun v => by
      have portal := lastOriginalFirstPortal vertices h front k g c value.val.val.1 v
      have mark := value.val.property
      change (flatMarkedRecursiveFrameInterpreter kg c vertices h value.val.val.1).mark = x at mark
      rw [mark] at portal
      exact portal),value.property.1⟩,⟨value.val.val.2,value.property.2⟩⟩ :
      lastGraphListingCarrier (flatMarkedOriginalLastConeAllocationCodeListing vertices h x r hx hr xr front k g c interior))
  let backward := fun value : lastGraphListingCarrier
      (flatMarkedOriginalLastConeAllocationCodeListing vertices h x r hx hr xr front k g c interior) =>
    (⟨⟨⟨value.1.val,value.2.val⟩,by
      have portal := lastOriginalFirstPortal vertices h front k g c value.1.val
      exact (value.1.property.1 _).mp ((portal _).mpr rfl)⟩,value.1.property.2,value.2.property⟩ :
      {code : FlatMarkedWholeMarkedCode vertices h x kg c // Q code})
  let codes : LabelIso {code : FlatMarkedWholeMarkedCode vertices h x kg c // Q code}
      (lastGraphListingCarrier (flatMarkedOriginalLastConeAllocationCodeListing vertices h x r hx hr xr front k g c interior)) :=
    ⟨forward,backward,fun _ => rfl,fun _ => rfl⟩
  exact restricted.trans codes

theorem flat_marked_original_last_cone_profile_labels_graph_preserved {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (positive : 0 < c) (interior : 1 ≤ k)
    (graph : lastGraphListingCarrier (flatMarkedOriginalLastConeProfileGraphListing vertices h x r front k g c)) :
    let code := (flatMarkedOriginalLastConeProfileLabels vertices h x r hx hr xr front k g c positive interior).forward graph
    (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h code.1.val).assemble code.2.val = graph.val.val :=
  congrArg Subtype.val (flat_marked_whole_graph_code_graph vertices h x (front ++ [(k,g)]) c positive graph.val)

public theorem originalLastConstantSum {A : Type u} (items : List A) (value : Int) :
    (items.map (fun _ => value)).sum = (items.length : Int) * value := by
  induction items with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Int.natCast_zero,Int.zero_mul]
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,ih,Int.add_mul,Int.one_mul]
    exact Int.add_comm _ _

theorem standalone_valid_header_fmm_last_cone_WHOLE_original_profile_graph_native_count
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (interior : 1 ≤ k)
    (shape : FlatMarkedLiteralShape vertices.elements.length (front ++ [(k,g)]) c)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : Nat → Int) :
    ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r front k g c).elements.map
      (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum =
    ((flatMarkedLabelsNative (vertices.elements.length - 3) (flatMarkedLastConeLabelGroups front k g c)).getD 0 : Int) *
      ((flatMarkedLastConeAncestorNative front k g c : Int) *
        ((FlatStrongNumber c : Int) * (flatMarkedLimboNative g c * (2 ^ c - (if g = 0 then 1 else 0)) : Nat) *
          weightedTableObservation (standaloneValidHeaderFMMP2Query (1 + k) cache).1 observe)) := by
  let kg := front ++ [(k,g)]
  let allocations := flatMarkedLastConeFixedAllocationListing vertices h x r hx hr xr front k g c interior
  let codes := fun allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c =>
    subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation.val)
      (fun code => FlatMarkedPhysicalReturnClauses h r ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code))
  let weight := fun value : (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c) ×
      {code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).Code //
        FlatMarkedPhysicalReturnClauses h r ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code)} =>
    observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h value.1.val).assemble value.2.val).val r)
  let coefficient := (flatMarkedLastConeAncestorNative front k g c : Int) *
    ((FlatStrongNumber c : Int) * (flatMarkedLimboNative g c * (2 ^ c - (if g = 0 then 1 else 0)) : Nat) *
      weightedTableObservation (standaloneValidHeaderFMMP2Query (1 + k) cache).1 observe)
  have graphs := weighted_sum_relabel_integer
    (flatMarkedOriginalLastConeProfileGraphListing vertices h x r front k g c)
    (flatMarkedOriginalLastConeAllocationCodeListing vertices h x r hx hr xr front k g c interior)
    (flatMarkedOriginalLastConeProfileLabels vertices h x r hx hr xr front k g c shape.2.1 interior)
    (fun graph => observe (graphInDegree vertices graph.val.val.val r)) weight (fun graph => by
      have same := flat_marked_original_last_cone_profile_labels_graph_preserved vertices h x r hx hr xr
        front k g c shape.2.1 interior graph
      exact congrArg (fun E : FlatStrongGraph V h => observe (graphInDegree vertices E.val r)) same.symm)
  have sigmaSum := weighted_sigma_sum_integer allocations codes weight
  have each : ∀ allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c,
      ((codes allocation).elements.map (fun code => weight ⟨allocation,code⟩)).sum = coefficient := by
    intro allocation
    have selected := weighted_subtype_sum_integer (flatMarkedRecursiveCodeListing kg c vertices h allocation.val)
      (fun code => FlatMarkedPhysicalReturnClauses h r ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code))
      (fun code => observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val r))
    have actual := standalone_valid_header_fmm_actual_last_cone_WHOLE_recursive_saved_native_count
      front k g c shape.2.1 interior vertices h r allocation.val allocation.property.2 cache valid observe
    have masks := congrArg List.sum (List.map_congr_left
      (l := (flatMarkedRecursiveCodeListing kg c vertices h allocation.val).elements)
      (f := fun code => if FlatMarkedPhysicalReturnClauses h r
          ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code) then
        observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val r) else 0)
      (g := fun code => if (∀ b, ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val r b → b = h) ∧
          Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val (fun v => v ≠ r)) then
        observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val r) else 0)
      (fun code _ => by
        by_cases live : (∀ b, ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val r b → b = h) ∧
          Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation.val).assemble code).val (fun v => v ≠ r))
        · simp only [FlatMarkedPhysicalReturnClauses,live]
        · simp only [FlatMarkedPhysicalReturnClauses,live,ite_false]))
    exact selected.trans (masks.trans actual)
  have uniform := congrArg List.sum (List.map_congr_left (l := allocations.elements) (fun allocation _ => each allocation))
  have labelCount := flat_marked_last_cone_original_fixed_allocation_native_count vertices h x r hx hr xr front k g c interior shape
  have cardinality : allocations.elements.length =
      (flatMarkedLabelsNative (vertices.elements.length - 3) (flatMarkedLastConeLabelGroups front k g c)).getD 0 := by
    rw [labelCount,Option.getD_some]
    exact (cardinality_from_listing ⟨allocations⟩ allocations).symm
  exact graphs.trans (sigmaSum.trans (by rw [uniform,originalLastConstantSum,cardinality]))

end ReducibleFlow.Formal

