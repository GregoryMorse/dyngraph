module
public import SelfcoreWholeChainCanonicalHierarchyRecovery
public import SelfcoreInnermostFatNode
public import HierarchyDescentsRebase

@[expose] public section

/-! The literal terminal body is flat, and its source fat-size restriction
makes the recovered WHOLE-chain node the ORIGINAL least marked-fat region. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreNativeChainOriginalBodyMarkedState {parts : Nat}
    (state : SelfcoreNativeChainState parts) : MarkedStrongState :=
  ⟨state.carrier,state.vertices,(fun a b => state.returned.graph.val (some a) (some b)),
    state.point,(fun a => a=state.mark),state.returned.bodyStrong,
    (finite_collapse_iff_hu state.vertices.elements state.vertices.complete (state.returned.bodyStrong state.point)).mpr
      (selfcore_genuine_return_body_original_header_HU state.point state.returned)⟩

theorem selfcore_literal_FS_terminal_body_flat {C : Type} (parts : Nat)
    (vertices : FiniteListing C) (point : C) (graph : FlatStrongGraph C point)
    (selected : C → Prop) (nonempty : ∃ a,selected a) (assignment : {a : C // selected a} → Fin parts) :
  let state := selfcoreLiteralFSChainStart parts vertices point graph selected nonempty assignment
  Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point) :=
  graph.property.2.1

theorem selfcore_literal_Is_terminal_body_flat {Q : Type} (parts : Nat)
    (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (vertices : FiniteListing Q) (primitive : FlatMarkedWholeIsGraph Q h child r)
    (assignment : {a : Q // primitive.val.val.val a r} → Fin parts) :
  let state := selfcoreLiteralIsChainStart parts h child r childDifferent returnDifferent returnNotChild vertices primitive assignment
  Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point) :=
  level_marked_return_old_flat (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)

theorem selfcore_WHOLE_chain_decoded_body_internal_flat
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state)
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point)) :
  let final := selfcoreLiteralNativeChainProduce levels state code
  let region := fun v => ∃ a : state.carrier,selfcoreWholeChainOriginalDecode levels state code v=some a
  Acyclic (deleteVertex (inside (fun a b => final.returned.graph.val (some a) (some b)) region)
    (selfcoreWholeChainOriginalEmbedding levels state code state.point)) := by
  intro final region
  let iso := selfcoreWholeChainOriginalBodyGraphIso levels state code
  let root := iso.forward state.point
  have nativeFlat := graph_iso_acyclic (iso.deleted state.point) flat
  intro a b edge path
  let na : {v // region v} := ⟨a,edge.2.2.1⟩
  let nb : {v // region v} := ⟨b,edge.2.2.2.1⟩
  have nativeEdge : deleteVertex (inducedRelation (fun a b => final.returned.graph.val (some a) (some b)) region)
      root na nb :=
    ⟨fun same => edge.1 (congrArg Subtype.val same),
     fun same => edge.2.1 (congrArg Subtype.val same),edge.2.2.2.2⟩
  exact nativeFlat na nb nativeEdge ((deleted_reach_induced_iff root nb na).mpr path)

theorem selfcore_WHOLE_chain_literal_flat_fat_terminal_ORIGINAL_least_node
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state)
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (fat : ∃ a : state.carrier,a≠state.mark) :
  let final := selfcoreLiteralNativeChainProduce levels state code
  OriginalLeastFatMarkNode (selfcoreNativeChainOriginalBodyMarkedState final) final.mark
    (fun v => ∃ a : state.carrier,selfcoreWholeChainOriginalDecode levels state code v=some a)
    (selfcoreWholeChainOriginalEmbedding levels state code state.point) := by
  intro final
  let E := fun a b => final.returned.graph.val (some a) (some b)
  let region := fun v => ∃ a : state.carrier,selfcoreWholeChainOriginalDecode levels state code v=some a
  let entry := selfcoreWholeChainOriginalEmbedding levels state code state.point
  let iso := selfcoreWholeChainOriginalBodyGraphIso levels state code
  have markEq := (selfcore_WHOLE_chain_original_mark_forward_and_inverse levels state code).1
  have marked : region final.mark := ⟨state.mark,(selfcore_WHOLE_chain_original_mark_forward_and_inverse levels state code).2⟩
  have fatRegion : ∃ v,region v ∧ v≠final.mark := by
    obtain ⟨a,different⟩ := fat
    refine ⟨selfcoreWholeChainOriginalEmbedding levels state code a,
      ⟨a,selfcore_WHOLE_chain_original_decode_embedding levels state code a⟩,?_⟩
    intro same
    have equal := same.trans markEq.symm
    exact different (iso_injective iso (Subtype.ext equal))
  have canonical := selfcore_WHOLE_chain_decoded_original_body_CANONICAL_hierarchy_node levels state code
  have hierarchy := selfcore_genuine_return_body_original_hierarchy final.vertices final.point final.returned
  have flow : FlowOn E (fun _ => True) final.point := by
    intro a _; change Reach (inside E (fun _ => True)) final.point a
    rw [inside_true_eq]; exact final.returned.bodyStrong final.point a
  have entryIn : region entry := (iso.forward state.point).property
  have regionFlat := selfcore_WHOLE_chain_decoded_body_internal_flat levels state code flat
  refine ⟨canonical,marked,fatRegion,?_⟩
  intro U f other contains fatU
  rcases hierarchy_descents_laminar hierarchy flow canonical other with subset | subset | disjoint
  · exact subset
  · have localDescent := hierarchy_descents_rebase hierarchy flow canonical other subset
    rcases descent_top_or_outside localDescent with ⟨whole,_⟩ | outside
    · exact fun a member => whole.symm ▸ member
    · have singleton := selfcore_flat_hierarchy_ALL_proper_regions_singleton entryIn regionFlat localDescent outside
      obtain ⟨v,member,different⟩ := fatU
      have first : v=f := by rw [singleton] at member; exact member
      have second : final.mark=f := by rw [singleton] at contains; exact contains
      exact False.elim (different (first.trans second.symm))
  · exact False.elim (disjoint final.mark marked contains)

public theorem sourceFat {C : Type} (vertices : FiniteListing C) (point : C)
    (large : 2≤vertices.elements.length) : ∃ a : C,a≠point := by
  cases same : vertices.elements with
  | nil => simp [same] at large
  | cons a tail =>
    cases tailEq : tail with
    | nil => simp [same,tailEq] at large
    | cons b rest =>
      have nodup := vertices.nodup
      rw [same,tailEq] at nodup
      have different : a≠b := by
        intro equal
        exact (List.pairwise_cons.mp nodup).1 b List.mem_cons_self equal
      by_cases atPoint : a=point
      · exact ⟨b,fun equal => different (atPoint.trans equal.symm)⟩
      · exact ⟨a,atPoint⟩

theorem selfcore_literal_FS_WHOLE_chain_ORIGINAL_terminal_least_fat_node
    {C : Type} (levels : List SelfcoreLiteralMLevel) (vertices : FiniteListing C) (point : C)
    (graph : FlatStrongGraph C point) (selected : C → Prop) (nonempty : ∃ a,selected a)
    (assignment : {a : C // selected a} → Fin (levels.length+1)) (large : 2≤vertices.elements.length)
    (code : SelfcoreLiteralNativeChainCode levels
      (selfcoreLiteralFSChainStart (levels.length+1) vertices point graph selected nonempty assignment)) :
  let state := selfcoreLiteralFSChainStart (levels.length+1) vertices point graph selected nonempty assignment
  let final := selfcoreLiteralNativeChainProduce levels state code
  OriginalLeastFatMarkNode (selfcoreNativeChainOriginalBodyMarkedState final) final.mark
    (fun v => ∃ a : state.carrier,selfcoreWholeChainOriginalDecode levels state code v=some a)
    (selfcoreWholeChainOriginalEmbedding levels state code state.point) :=
  selfcore_WHOLE_chain_literal_flat_fat_terminal_ORIGINAL_least_node levels _ code
    (selfcore_literal_FS_terminal_body_flat (levels.length+1) vertices point graph selected nonempty assignment)
    (sourceFat vertices point large)

theorem selfcore_literal_Is_WHOLE_chain_ORIGINAL_terminal_least_fat_node
    {Q : Type} (levels : List SelfcoreLiteralMLevel) (h child r : Q)
    (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (vertices : FiniteListing Q) (primitive : FlatMarkedWholeIsGraph Q h child r)
    (assignment : {a : Q // primitive.val.val.val a r} → Fin (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels
      (selfcoreLiteralIsChainStart (levels.length+1) h child r childDifferent returnDifferent returnNotChild vertices primitive assignment)) :
  let state := selfcoreLiteralIsChainStart (levels.length+1) h child r childDifferent returnDifferent returnNotChild vertices primitive assignment
  let final := selfcoreLiteralNativeChainProduce levels state code
  OriginalLeastFatMarkNode (selfcoreNativeChainOriginalBodyMarkedState final) final.mark
    (fun v => ∃ a : state.carrier,selfcoreWholeChainOriginalDecode levels state code v=some a)
    (selfcoreWholeChainOriginalEmbedding levels state code state.point) := by
  apply selfcore_WHOLE_chain_literal_flat_fat_terminal_ORIGINAL_least_node levels _ code
    (selfcore_literal_Is_terminal_body_flat (levels.length+1) h child r childDifferent returnDifferent returnNotChild vertices primitive assignment)
  refine ⟨⟨h,returnDifferent⟩,?_⟩
  intro same
  exact childDifferent (congrArg Subtype.val same).symm

end ReducibleFlow.Formal

