module
public import FlatMarkedLastConeSavedParentCount

@[expose] public section

/-! Complete actual saved recursive code-fiber FULL-q count, with ALL ancestor
choices. The independent last-shell P2 count is the recursion base. -/
namespace ReducibleFlow.Formal
universe u
open Classical

public noncomputable def portPrivate_FlatMarkedLastConeRecursiveCount_savedGraphObservation {V : Type u} (vertices : FiniteListing V)
    (E : V → V → Prop) (h r : V) (observe : Nat → Int) : Int :=
  if (∀ b, E r b → b = h) ∧ Strong (inducedRelation E (fun v => v ≠ r))
    then observe (graphInDegree vertices E r) else 0

public def portPrivate_FlatMarkedLastConeRecursiveCount_savedObservationInducedIso {A B : Type u} {E : A → A → Prop} {F : B → B → Prop}
    (iso : GraphIso E F) (r : A) :
    GraphIso (inducedRelation E (fun a => a ≠ r)) (inducedRelation F (fun b => b ≠ iso.forward r)) where
  forward a := ⟨iso.forward a.val,fun same => a.property (iso_injective iso same)⟩
  backward b := ⟨iso.backward b.val,fun same => b.property (by
    have hit := congrArg iso.forward same
    rw [iso.right_inverse] at hit
    exact hit)⟩
  left_inverse a := Subtype.ext (iso.left_inverse a.val)
  right_inverse b := Subtype.ext (iso.right_inverse b.val)
  edge_iff a b := iso.edge_iff a.val b.val

public theorem portPrivate_FlatMarkedLastConeRecursiveCount_savedGraphObservationIso {A B : Type u} (source : FiniteListing A) (target : FiniteListing B)
    {E : A → A → Prop} {F : B → B → Prop} (iso : GraphIso E F) (h r : A) (observe : Nat → Int) :
    portPrivate_FlatMarkedLastConeRecursiveCount_savedGraphObservation source E h r observe = portPrivate_FlatMarkedLastConeRecursiveCount_savedGraphObservation target F (iso.forward h) (iso.forward r) observe := by
  have only : (∀ b, E r b → b = h) ↔ (∀ b, F (iso.forward r) b → b = iso.forward h) := by
    constructor
    · intro original b edge
      have lifted := (iso.edge_iff r (iso.backward b)).mpr (by rw [iso.right_inverse]; exact edge)
      have same := congrArg iso.forward (original _ lifted)
      rw [iso.right_inverse] at same
      exact same
    · intro relabeled b edge
      exact iso_injective iso (relabeled _ ((iso.edge_iff r b).mp edge))
  let restricted := portPrivate_FlatMarkedLastConeRecursiveCount_savedObservationInducedIso iso r
  have strong : Strong (inducedRelation E (fun v => v ≠ r)) ↔ Strong (inducedRelation F (fun v => v ≠ iso.forward r)) :=
    ⟨graph_iso_strong restricted,graph_iso_strong restricted.symm⟩
  let labels : LabelIso A B := ⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
  have degree : graphInDegree source E r = graphInDegree target F (iso.forward r) :=
    selection_size_marked_relabel source target labels (fun a => E a r) (fun b => F b (iso.forward r))
      (fun a => (iso.edge_iff a r).symm)
  unfold portPrivate_FlatMarkedLastConeRecursiveCount_savedGraphObservation
  rw [← only,← strong,← degree]

public theorem portPrivate_FlatMarkedLastConeRecursiveCount_savedInterpreterSumTransport {V : Type u} {h : V}
    {first second : FlatMarkedFrameInterpreter V h} (same : first = second)
    (source : FiniteListing first.Code) (target : FiniteListing second.Code)
    (weight : FlatStrongGraph V h → Int) :
    (source.elements.map (fun code => weight (first.assemble code))).sum =
      (target.elements.map (fun code => weight (second.assemble code))).sum := by
  cases same
  exact weighted_sum_relabel_integer source target ⟨id,id,fun _ => rfl,fun _ => rfl⟩ _ _ (fun _ => rfl)

public theorem singleSavedFullListingCount {V Other : Type} (vertices : FiniteListing V) (h r : V)
    (k g c : Nat) (positive : 0 < c) (interior : 1 ≤ k)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c))
    (tagged : allocation.tag r = some 1)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : Nat → Int) :
    ((flatMarkedRecursiveCodeListing [(k,g)] c vertices h allocation).elements.map (fun code =>
      portPrivate_FlatMarkedLastConeRecursiveCount_savedGraphObservation vertices ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code).val h r observe)).sum =
      (FlatStrongNumber c : Int) * (flatMarkedLimboNative g c * (2 ^ c - (if g = 0 then 1 else 0)) : Nat) *
        weightedTableObservation (standaloneValidHeaderFMMP2Query (1 + k) cache).1 observe := by
  let point : FlatMarkedAllocationCone allocation.tag := ⟨r,Or.inr tagged⟩
  have different : flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation) ≠ point := by
    intro same
    have hit := congrArg (fun v => allocation.tag v.val) same
    have portal := (flat_marked_single_frame_portal_tag allocation (flatMarkedSingleFramePortal allocation)).mpr rfl
    rw [portal,tagged] at hit
    cases hit
  let model := flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation
  let full := flatMarkedRecursiveCodeListing [(k,g)] c vertices h allocation
  let allowed := fun code : model.Code =>
    (∀ b, (model.assemble code).val r b → b = h) ∧ Strong (inducedRelation (model.assemble code).val (fun v => v ≠ r))
  let weight := fun code : model.Code => observe (graphInDegree vertices (model.assemble code).val r)
  have restricted := weighted_subtype_sum_integer full allowed weight
  have relabeled := weighted_sum_relabel_integer (subtypeListing full allowed)
    (flatMarkedActualSingleSavedCodeListing vertices h k g c allocation point different)
    ⟨id,id,fun _ => rfl,fun _ => rfl⟩ (fun code => weight code.val)
    (fun code => weight code.val) (fun _ => rfl)
  exact restricted.symm.trans (relabeled.trans
    (standalone_valid_header_fmm_actual_single_shell_saved_WHOLE_native_count vertices h k g c positive interior
      allocation point different cache valid observe))

def flatMarkedLastConeAncestorNative (front : List (Nat × Nat)) (k g c : Nat) : Nat :=
  match front with
  | [] => 1
  | (a,b) :: rest => flatMarkedFixedCoreShellNative (1 + a) b (c + ((rest ++ [(k,g)]).map Prod.snd).sum) *
      flatMarkedLastConeAncestorNative rest k g c

theorem standalone_valid_header_fmm_actual_last_cone_WHOLE_recursive_saved_native_count
    (front : List (Nat × Nat)) (k g c : Nat) (positive : 0 < c) (interior : 1 ≤ k)
    {V Other : Type} (vertices : FiniteListing V) (h r : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups (front ++ [(k,g)]) c))
    (tagged : allocation.tag r = some (3 * front.length + 1))
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : Nat → Int) :
    ((flatMarkedRecursiveCodeListing (front ++ [(k,g)]) c vertices h allocation).elements.map (fun code =>
      if (∀ b, ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation).assemble code).val r b → b = h) ∧
          Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation).assemble code).val
            (fun v => v ≠ r)) then
        observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation).assemble code).val r)
      else 0)).sum =
    (flatMarkedLastConeAncestorNative front k g c : Int) *
      ((FlatStrongNumber c : Int) * (flatMarkedLimboNative g c * (2 ^ c - (if g = 0 then 1 else 0)) : Nat) *
        weightedTableObservation (standaloneValidHeaderFMMP2Query (1 + k) cache).1 observe) := by
  induction front generalizing V with
  | nil =>
    have localCount := singleSavedFullListingCount vertices h r k g c positive interior allocation
      (by simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add] using tagged) cache valid observe
    exact localCount.trans (by rw [flatMarkedLastConeAncestorNative.eq_def,Int.natCast_one,Int.one_mul])
  | cons pair rest ih =>
    rcases pair with ⟨a,b⟩
    simp only [List.cons_append] at *
    let groups := flatMarkedRootLabelGroups (rest ++ [(k,g)]) c
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (a :: b :: groups) allocation
    let x := Classical.choose chosen
    have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h a b groups allocation
    let child := flatMarkedRecursiveFrameInterpreter (rest ++ [(k,g)]) c cores entry tailAllocation
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark)
        (flatMarkedFramePortal allocation firstPortal)
    let expanded := flatMarkedRecursiveFrameInterpreter.eq_def ((a,b) :: (rest ++ [(k,g)])) c vertices h allocation
    have member : allocation.tag r = none ∨ ∃ n, allocation.tag r = some (n + 3) :=
      Or.inr ⟨3 * rest.length + 1,by simpa only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using tagged⟩
    let point : FlatMarkedAllocationCore allocation.tag := ⟨r,member⟩
    have childTag : tailAllocation.tag point = some (3 * rest.length + 1) := by
      change (allocation.tag r).map (fun n => n - 3) = some (3 * rest.length + 1)
      rw [tagged]
      simp only [Option.map_some,List.length_cons]
      congr 1
    have childPortalExists : ∃ y, ∀ v, tailAllocation.tag v = some 0 ↔ v = y := by
      cases rest with
      | nil =>
        have chosen := flat_marked_independent_allocation_singleton_portal cores entry (k :: g :: [c - 1]) tailAllocation
        exact ⟨Classical.choose chosen,(Classical.choose_spec chosen).2.2⟩
      | cons first more =>
        have chosen := flat_marked_independent_allocation_singleton_portal cores entry
          (first.1 :: first.2 :: flatMarkedRootLabelGroups (more ++ [(k,g)]) c) tailAllocation
        exact ⟨Classical.choose chosen,(Classical.choose_spec chosen).2.2⟩
    let y := Classical.choose childPortalExists
    have childPortal : ∀ v, tailAllocation.tag v = some 0 ↔ v = y := Classical.choose_spec childPortalExists
    let childFixed : FlatMarkedLastConeFixedAllocation cores entry y point rest k g c :=
      ⟨tailAllocation,childPortal,childTag⟩
    let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
    let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
    let portal := flatMarkedFramePortal allocation firstPortal
    let childListing := flatMarkedRecursiveCodeListing (rest ++ [(k,g)]) c cores entry tailAllocation
    let rows := fun code : child.Code => flatMarkedShellFactorListing cones limbos
      (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex (child.assemble code).val entry) child.mark p)) portal
    let weight := fun code : Code => portPrivate_FlatMarkedLastConeRecursiveCount_savedGraphObservation vertices
      (flatMarkedPhysicalFrameGraph vertices
        (flatMarkedFactorToFixedShell (child.assemble code.1) (child.valid code.1) code.2).val).val h r observe
    let childWeight := fun code : child.Code => portPrivate_FlatMarkedLastConeRecursiveCount_savedGraphObservation cores (child.assemble code).val entry point observe
    let nativeFactor := flatMarkedFixedCoreShellNative (1 + a) b (c + ((rest ++ [(k,g)]).map Prod.snd).sum)
    have moved := portPrivate_FlatMarkedLastConeRecursiveCount_savedInterpreterSumTransport expanded
      (flatMarkedRecursiveCodeListing ((a,b) :: (rest ++ [(k,g)])) c vertices h allocation)
      (sigmaListing childListing rows) (fun graph => portPrivate_FlatMarkedLastConeRecursiveCount_savedGraphObservation vertices graph.val h r observe)
    have all := weighted_sigma_sum_integer childListing rows weight
    have coneSize : cones.elements.length = 1 + a :=
      flat_marked_independent_frame_cone_population vertices h x a b groups allocation firstPortal
    have limboSize : limbos.elements.length = b :=
      flat_marked_independent_frame_limbo_population vertices h a b groups allocation
    have each : ∀ code : child.Code,
        ((rows code).elements.map (fun factor => weight ⟨code,factor⟩)).sum = (nativeFactor : Int) * childWeight code := by
      intro code
      have matching := congrArg List.sum (List.map_congr_left (l := (rows code).elements)
        (f := fun factor => weight ⟨code,factor⟩)
        (g := fun factor => portPrivate_FlatMarkedLastConeRecursiveCount_savedGraphObservation (sumListing cones (sumListing limbos cores))
          (flatMarkedShellRelation (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val)
          (.inr (.inr entry)) (.inr (.inr point)) observe)
        (fun factor _ => (portPrivate_FlatMarkedLastConeRecursiveCount_savedGraphObservationIso (sumListing cones (sumListing limbos cores)) vertices
          (flatMarkedPhysicalFrameGraphIso (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val)
          (.inr (.inr entry)) (.inr (.inr point)) observe).symm))
      have counted := standalone_valid_header_fmm_actual_parent_WHOLE_saved_factor_sum
        rest k g c positive cores cones limbos entry y point childFixed code portal observe
      rw [coneSize,limboSize] at counted
      exact matching.trans counted
    have inner := congrArg List.sum (List.map_congr_left (l := childListing.elements) (fun code _ => each code))
    have childCount := ih cores entry point tailAllocation childTag
    have combined : ((sigmaListing childListing rows).elements.map weight).sum =
        (nativeFactor : Int) *
          ((flatMarkedLastConeAncestorNative rest k g c : Int) *
            ((FlatStrongNumber c : Int) * (flatMarkedLimboNative g c * (2 ^ c - (if g = 0 then 1 else 0)) : Nat) *
              weightedTableObservation (standaloneValidHeaderFMMP2Query (1 + k) cache).1 observe)) := by
      rw [all,inner,sum_map_mul_left_integer]
      exact congrArg (fun total => (nativeFactor : Int) * total) childCount
    change _ = (flatMarkedLastConeAncestorNative ((a,b) :: rest) k g c : Int) * _
    rw [flatMarkedLastConeAncestorNative.eq_def,Int.natCast_mul,Int.mul_assoc]
    exact moved.trans combined

end ReducibleFlow.Formal

