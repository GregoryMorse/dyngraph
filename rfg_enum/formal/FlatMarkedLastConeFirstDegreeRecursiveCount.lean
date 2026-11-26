module
public import FlatMarkedLastConeFirstDegreeFactor
public import FlatMarkedLastConeRecursiveCount

@[expose] public section

/-! WHOLE physical multi-shell last-cone saved count at actual first-mark degree. -/
namespace ReducibleFlow.Formal
universe u
open Classical

public noncomputable def portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedGraphObservation {V : Type u} (vertices : FiniteListing V)
    (E : V → V → Prop) (h r : V) (observe : Nat → Int) : Int :=
  if (∀ b, E r b → b = h) ∧ Strong (inducedRelation E (fun v => v ≠ r))
    then observe (graphInDegree vertices E r) else 0

public def portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedObservationInducedIso {A B : Type u} {E : A → A → Prop} {F : B → B → Prop}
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

public theorem portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedGraphObservationIso {A B : Type u} (source : FiniteListing A) (target : FiniteListing B)
    {E : A → A → Prop} {F : B → B → Prop} (iso : GraphIso E F) (h r : A) (observe : Nat → Int) :
    portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedGraphObservation source E h r observe = portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedGraphObservation target F (iso.forward h) (iso.forward r) observe := by
  have only : (∀ b, E r b → b = h) ↔ (∀ b, F (iso.forward r) b → b = iso.forward h) := by
    constructor
    · intro original b edge
      have lifted := (iso.edge_iff r (iso.backward b)).mpr (by rw [iso.right_inverse]; exact edge)
      have same := congrArg iso.forward (original _ lifted)
      rw [iso.right_inverse] at same
      exact same
    · intro relabeled b edge
      exact iso_injective iso (relabeled _ ((iso.edge_iff r b).mp edge))
  let restricted := portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedObservationInducedIso iso r
  have strong : Strong (inducedRelation E (fun v => v ≠ r)) ↔ Strong (inducedRelation F (fun v => v ≠ iso.forward r)) :=
    ⟨graph_iso_strong restricted,graph_iso_strong restricted.symm⟩
  let labels : LabelIso A B := ⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
  have degree : graphInDegree source E r = graphInDegree target F (iso.forward r) :=
    selection_size_marked_relabel source target labels (fun a => E a r) (fun b => F b (iso.forward r))
      (fun a => (iso.edge_iff a r).symm)
  unfold portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedGraphObservation
  rw [← only,← strong,← degree]

public theorem portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedInterpreterSumTransport {V : Type u} {h : V}
    {first second : FlatMarkedFrameInterpreter V h} (same : first = second)
    (source : FiniteListing first.Code) (target : FiniteListing second.Code)
    (weight : FlatStrongGraph V h → Int) :
    (source.elements.map (fun code => weight (first.assemble code))).sum =
      (target.elements.map (fun code => weight (second.assemble code))).sum := by
  cases same
  exact weighted_sum_relabel_integer source target ⟨id,id,fun _ => rfl,fun _ => rfl⟩ _ _ (fun _ => rfl)


theorem standalone_valid_header_fmm_actual_last_cone_FIRST_degree_WHOLE_recursive_saved_native_count
    (a b : Nat) (rest : List (Nat × Nat)) (k g c t : Nat) (positive : 0 < c) (interior : 1 ≤ k)
    {V Other : Type} (vertices : FiniteListing V) (h r : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups (((a,b)::rest) ++ [(k,g)]) c))
    (tagged : allocation.tag r = some (3 * ((a,b)::rest).length + 1))
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : Nat → Int) :
    ((flatMarkedRecursiveCodeListing (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).elements.map (fun code =>
      if selectionSize vertices.elements (fun v =>
          ((flatMarkedRecursiveFrameInterpreter (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).assemble code).val
            (flatMarkedRecursiveFrameInterpreter (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).mark v)=t then
        if (∀ dest, ((flatMarkedRecursiveFrameInterpreter (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).assemble code).val r dest → dest = h) ∧
          Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).assemble code).val
            (fun v => v ≠ r)) then
        observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).assemble code).val r)
        else 0
      else 0)).sum =
    ((flatMarkedConePortalNative (1+a) t).toNat *
      flatMarkedLimboNative b (c+((rest++[(k,g)]).map Prod.snd).sum) *
        (2^(c+((rest++[(k,g)]).map Prod.snd).sum)-if b=0 then 1 else 0) : Nat) *
      (flatMarkedLastConeAncestorNative rest k g c : Int) *
      ((FlatStrongNumber c : Int) * (flatMarkedLimboNative g c * (2 ^ c - (if g = 0 then 1 else 0)) : Nat) *
        weightedTableObservation (standaloneValidHeaderFMMP2Query (1 + k) cache).1 observe) := by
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
  let weight := fun code : Code =>
      let graph := flatMarkedPhysicalFrameGraph vertices
        (flatMarkedFactorToFixedShell (child.assemble code.1) (child.valid code.1) code.2).val
      if selectionSize vertices.elements (fun v => graph.val x v)=t then
        portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedGraphObservation vertices graph.val h r observe else 0
  let childWeight := fun code : child.Code => portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedGraphObservation cores (child.assemble code).val entry point observe
  let nativeFactor := (flatMarkedConePortalNative (1+a) t).toNat *
      flatMarkedLimboNative b (c+((rest++[(k,g)]).map Prod.snd).sum) *
        (2^(c+((rest++[(k,g)]).map Prod.snd).sum)-if b=0 then 1 else 0)
  have moved := portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedInterpreterSumTransport expanded
    (flatMarkedRecursiveCodeListing ((a,b) :: (rest ++ [(k,g)])) c vertices h allocation)
    (sigmaListing childListing rows) (fun graph => if selectionSize vertices.elements (fun v => graph.val x v)=t then
        portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedGraphObservation vertices graph.val h r observe else 0)
  have all := weighted_sigma_sum_integer childListing rows weight
  have coneSize : cones.elements.length = 1 + a :=
    flat_marked_independent_frame_cone_population vertices h x a b groups allocation firstPortal
  have limboSize : limbos.elements.length = b :=
    flat_marked_independent_frame_limbo_population vertices h a b groups allocation
  have each : ∀ code : child.Code,
        ((rows code).elements.map (fun factor => weight ⟨code,factor⟩)).sum = (nativeFactor : Int) * childWeight code := by
      intro code
      let taggedWeight := fun factor : FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
          (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble code) child.mark) portal =>
        portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedGraphObservation (sumListing cones (sumListing limbos cores))
          (flatMarkedShellRelation (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val)
          (.inr (.inr entry)) (.inr (.inr point)) observe
      have matching := congrArg List.sum (List.map_congr_left (l := (rows code).elements)
        (f := fun factor => weight ⟨code,factor⟩)
        (g := fun factor => if flatMarkedConePortalDegree cones portal factor.1=t then taggedWeight factor else 0)
        (fun factor _ => by
          have degree := flat_marked_physical_frame_actual_portal_degree vertices
            (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val
          have same := (portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedGraphObservationIso (sumListing cones (sumListing limbos cores)) vertices
            (flatMarkedPhysicalFrameGraphIso (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val)
            (.inr (.inr entry)) (.inr (.inr point)) observe).symm
          change (if selectionSize vertices.elements (fun v =>
            (flatMarkedPhysicalFrameGraph vertices (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val).val x v)=t then
            portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedGraphObservation vertices (flatMarkedPhysicalFrameGraph vertices
              (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val).val h r observe else 0)=_
          have observed : portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedGraphObservation vertices
            (flatMarkedPhysicalFrameGraph vertices (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val).val h r observe =
              taggedWeight factor := same
          rw [degree,observed]
          rfl))
      have filtered := weighted_subtype_sum_integer (rows code)
        (fun factor => flatMarkedConePortalDegree cones portal factor.1=t) taggedWeight
      have counted := standalone_valid_header_fmm_actual_parent_FIRST_degree_WHOLE_saved_factor_sum
        rest k g c t positive cores cones limbos entry y point childFixed code portal observe
      rw [coneSize,limboSize] at counted
      exact matching.trans (filtered.symm.trans counted)
  have inner := congrArg List.sum (List.map_congr_left (l := childListing.elements) (fun code _ => each code))
  have childCount := standalone_valid_header_fmm_actual_last_cone_WHOLE_recursive_saved_native_count
      rest k g c positive interior cores entry point tailAllocation childTag cache valid observe
  have combined : ((sigmaListing childListing rows).elements.map weight).sum =
      (nativeFactor : Int) *
        ((flatMarkedLastConeAncestorNative rest k g c : Int) *
          ((FlatStrongNumber c : Int) * (flatMarkedLimboNative g c * (2 ^ c - (if g = 0 then 1 else 0)) : Nat) *
            weightedTableObservation (standaloneValidHeaderFMMP2Query (1 + k) cache).1 observe)) := by
    rw [all,inner,sum_map_mul_left_integer]
    exact congrArg (fun total => (nativeFactor : Int) * total) childCount
  have mark : (flatMarkedRecursiveFrameInterpreter ((a,b)::(rest++[(k,g)])) c vertices h allocation).mark=x :=
      (firstPortal _).mp ((flat_marked_recursive_frame_first_portal vertices h a b c (rest++[(k,g)]) allocation _).mpr rfl)
  have markSum := congrArg (fun markVertex : V =>
    ((flatMarkedRecursiveCodeListing ((a,b)::(rest++[(k,g)])) c vertices h allocation).elements.map (fun code =>
      if selectionSize vertices.elements (fun v =>
        ((flatMarkedRecursiveFrameInterpreter ((a,b)::(rest++[(k,g)])) c vertices h allocation).assemble code).val markVertex v)=t then
          portPrivate_FlatMarkedLastConeFirstDegreeRecursiveCount_savedGraphObservation vertices
            ((flatMarkedRecursiveFrameInterpreter ((a,b)::(rest++[(k,g)])) c vertices h allocation).assemble code).val h r observe
      else 0)).sum) mark
  exact markSum.trans ((moved.trans combined).trans (by simp only [nativeFactor,Int.mul_assoc]))
end ReducibleFlow.Formal

