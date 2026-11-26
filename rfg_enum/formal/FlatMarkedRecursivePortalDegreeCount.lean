module
public import FlatMarkedShellPortalDegree

@[expose] public section

/-! Whole independent recursive frame fibers refined by their ACTUAL assembled
mark outdegree. The degree is recovered from the first physical cone factor;
all child-code, limbo and pool-hit choices remain the original complete fibers. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def flatMarkedRecursiveFirstDegreeNative (k g : Nat) (rest : List (Nat × Nat))
    (c j : Nat) : Nat :=
  flatMarkedRecursiveNativeProduct rest c * (flatMarkedConePortalNative (1 + k) j).toNat *
    flatMarkedLimboNative g (c + (rest.map Prod.snd).sum) *
      (2 ^ (c + (rest.map Prod.snd).sum) - if g = 0 then 1 else 0)

theorem flat_marked_recursive_actual_degree_whole_fiber (k g : Nat) (rest : List (Nat × Nat))
    (c j : Nat) (positive : 0 < c) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k, g) :: rest) c))
    (finite : Nonempty (FiniteListing {code : (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation).Code //
      selectionSize vertices.elements (fun v =>
        ((flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation).assemble code).val
          (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation).mark v) = j})) :
    finiteCardinality finite = flatMarkedRecursiveFirstDegreeNative k g rest c j := by
  let remaining := flatMarkedRootLabelGroups rest c
  let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: remaining) allocation
  let x := Classical.choose chosen
  have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
  let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
  let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
  let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
  let entry := flatMarkedFrameEntry allocation
  let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
  let child := flatMarkedRecursiveFrameInterpreter rest c cores entry tailAllocation
  let childListing := flatMarkedRecursiveCodeListing rest c cores entry tailAllocation
  let portal := flatMarkedFramePortal allocation firstPortal
  let factors := fun code : child.Code => flatMarkedShellFactorListing cones limbos
    (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex (child.assemble code).val entry) child.mark p)) portal
  let rows := fun code : child.Code => subtypeListing (factors code)
    (fun factor => flatMarkedConePortalDegree cones portal factor.1 = j)
  have coneSize : cones.elements.length = 1 + k :=
    flat_marked_independent_frame_cone_population vertices h x k g remaining allocation firstPortal
  have limboSize : limbos.elements.length = g :=
    flat_marked_independent_frame_limbo_population vertices h k g remaining allocation
  have rowCount : ∀ code : child.Code, finiteCardinality ⟨rows code⟩ =
      (flatMarkedConePortalNative (1 + k) j).toNat * flatMarkedLimboNative g (c + (rest.map Prod.snd).sum) *
        (2 ^ (c + (rest.map Prod.snd).sum) - if g = 0 then 1 else 0) := by
    intro code
    have pool := flat_marked_recursive_code_exact_pool rest c positive cores entry tailAllocation code
    have counted := flat_marked_physical_shell_portal_degree_native_count cones limbos
      (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex (child.assemble code).val entry) child.mark p)) portal j
    rw [coneSize, limboSize] at counted
    change finiteCardinality ⟨rows code⟩ = _ at counted
    have poolSize : (subtypeListing cores (fun p => p = entry ∨ ¬ Reach
        (deleteVertex (child.assemble code).val entry) child.mark p)).elements.length =
        c + (rest.map Prod.snd).sum := pool
    rw [poolSize] at counted
    exact counted
  let Code := (code : child.Code) × FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
    (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble code) child.mark) portal
  let shell := fun code : Code => (flatMarkedFactorToFixedShell (child.assemble code.1) (child.valid code.1) code.2).val
  have degree : ∀ code : Code, selectionSize vertices.elements
      (fun v => (flatMarkedPhysicalFrameGraph vertices (shell code)).val x v) =
      flatMarkedConePortalDegree cones portal code.2.1 := by
    intro code
    exact flat_marked_physical_frame_actual_portal_degree vertices (shell code)
  revert finite
  rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation]
  intro finite
  let labels : LabelIso
      {code : Code // selectionSize vertices.elements
        (fun v => (flatMarkedPhysicalFrameGraph vertices (shell code)).val x v) = j}
      ((code : child.Code) × {factor : FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble code) child.mark) portal //
          flatMarkedConePortalDegree cones portal factor.1 = j}) := {
    forward := fun code => ⟨code.val.1, ⟨code.val.2, (degree code.val).symm.trans code.property⟩⟩
    backward := fun code => ⟨⟨code.1, code.2.val⟩, (degree ⟨code.1, code.2.val⟩).trans code.2.property⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  rw [cardinality_bijection finite ⟨sigmaListing childListing rows⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse, cardinality_sigma childListing (fun code => ⟨rows code⟩)]
  have constant : (childListing.elements.map (fun code => finiteCardinality ⟨rows code⟩)).sum =
      (childListing.elements.map (fun _ => (flatMarkedConePortalNative (1 + k) j).toNat *
        flatMarkedLimboNative g (c + (rest.map Prod.snd).sum) *
          (2 ^ (c + (rest.map Prod.snd).sum) - if g = 0 then 1 else 0))).sum := by
    apply congrArg List.sum
    exact List.map_congr_left (fun code _ => rowCount code)
  rw [constant, sum_map_constant, ← cardinality_from_listing ⟨childListing⟩ childListing,
    flat_marked_recursive_native_whole_fiber rest c positive cores entry tailAllocation ⟨childListing⟩]
  simp only [flatMarkedRecursiveFirstDegreeNative, Nat.mul_assoc]

abbrev FlatMarkedWholeDegreeProfileGraph {V : Type u} (vertices : FiniteListing V)
    (h x : V) (kg : List (Nat × Nat)) (c j : Nat) :=
  {graph : FlatMarkedWholeProfileGraph vertices h x kg c //
    selectionSize vertices.elements (fun v => graph.val.val x v) = j}

abbrev FlatMarkedWholeDegreeMarkedCode {V : Type u} (vertices : FiniteListing V)
    (h x : V) (kg : List (Nat × Nat)) (c j : Nat) :=
  {code : FlatMarkedWholeMarkedCode vertices h x kg c //
    selectionSize vertices.elements (fun v => (flatMarkedWholeFrameGraph code.val).val x v) = j}

noncomputable def flatMarkedWholeProfileDegreeCodeLabels {V : Type u} (vertices : FiniteListing V)
    (h x : V) (kg : List (Nat × Nat)) (c j : Nat) (positive : 0 < c) :
    LabelIso (FlatMarkedWholeDegreeProfileGraph vertices h x kg c j)
      (FlatMarkedWholeDegreeMarkedCode vertices h x kg c j) := by
  let labels := flatMarkedWholeProfileCodeLabels vertices h x kg c positive
  refine markedSubtypeLabels labels
    (fun graph => selectionSize vertices.elements (fun v => graph.val.val x v) = j)
    (fun code => selectionSize vertices.elements (fun v => (flatMarkedWholeFrameGraph code.val).val x v) = j) ?_
  intro graph
  have inverse := congrArg Subtype.val (labels.left_inverse graph)
  change flatMarkedWholeFrameGraph (labels.forward graph).val = graph.val at inverse
  rw [inverse]

theorem flat_marked_WHOLE_original_degree_profile_code_count {V : Type u} (vertices : FiniteListing V)
    (h x : V) (kg : List (Nat × Nat)) (c j : Nat) (positive : 0 < c)
    (graphs : Nonempty (FiniteListing (FlatMarkedWholeDegreeProfileGraph vertices h x kg c j)))
    (codes : Nonempty (FiniteListing (FlatMarkedWholeDegreeMarkedCode vertices h x kg c j))) :
    finiteCardinality graphs = finiteCardinality codes := by
  let labels := flatMarkedWholeProfileDegreeCodeLabels vertices h x kg c j positive
  exact cardinality_bijection graphs codes labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal

