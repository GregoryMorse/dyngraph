module
public import NativeHierarchyDescentAmbientLift

@[expose] public section

/-! Canonical hierarchy extraction through the COMPLETE actual native chain.
Original nodes, physical entries and marked-body regions are recovered in
ambient graphs, not merely in graph-isomorphic standalone carriers. -/
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_literal_chain_advance_ALL_original_hierarchy_nodes_lift
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (T : state.carrier → Prop) (e : state.carrier)
    (descent : HierarchyDescent (fun a b => state.returned.graph.val (some a) (some b))
      (fun _ => True) state.point T e) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let embed := selfcoreLiteralNativeChainOldEmbedding level remaining state choice
  HierarchyDescent (fun a b => next.returned.graph.val (some a) (some b)) (fun _ => True) next.point
    (fun v => ∃ a : state.carrier,T a ∧ v=embed a) (embed e) := by
  intro next embed
  let E := fun a b => next.returned.graph.val (some a) (some b)
  let region := ChildRegion E (fun _ => True) next.point (embed state.point)
  let iso := selfcoreLiteralNativeChainCanonicalChildGraphIso level remaining state choice
  let vertices := subtypeListing next.vertices region
  have strong : Strong (inducedRelation E region) := by
    intro a b
    have path := (iso_reach_iff iso).mp (state.returned.bodyStrong (iso.backward a) (iso.backward b))
    simpa only [iso.right_inverse] using path
  have oldHU := selfcore_genuine_return_body_original_header_HU state.point state.returned
  let old : MarkedStrongState := ⟨state.carrier,state.vertices,
    (fun a b => state.returned.graph.val (some a) (some b)),state.point,(fun _ => False),
    state.returned.bodyStrong,(finite_collapse_iff_hu state.vertices.elements state.vertices.complete
      (state.returned.bodyStrong state.point)).mpr oldHU⟩
  let childState : MarkedStrongState := ⟨{v // region v},vertices,inducedRelation E region,
    iso.forward state.point,(fun _ => False),strong,
    (finite_collapse_iff_hu vertices.elements vertices.complete (strong (iso.forward state.point))).mpr
      ((iso_hu_iff iso).mp oldHU)⟩
  have native := marked_core_hierarchy_descent_relabel old childState iso rfl T e descent
  have top := selfcore_literal_native_chain_advance_canonical_child_ORIGINAL_hierarchy_node level remaining state choice
  have hierarchy := selfcore_genuine_return_body_original_hierarchy next.vertices next.point next.returned
  have childHierarchy : EntryHierarchy E region (iso.forward state.point).val := descent_hierarchy hierarchy top
  have childFlow : FlowOn E region (iso.forward state.point).val :=
    descent_flow (fun a _ => by
      change Reach (inside E (fun _ => True)) next.point a
      rw [inside_true_eq]
      exact next.returned.bodyStrong next.point a) top
  have lifted := original_native_subtype_hierarchy_descent_ambient_lift (iso.forward state.point)
    childHierarchy childFlow (fun a => T (iso.backward a)) (iso.forward e) native
  have joined := descent_trans top lifted
  have image : nativeHierarchyRegionImage region (fun a => T (iso.backward a))=
      (fun v => ∃ a : state.carrier,T a ∧ v=embed a) := by
    funext v
    apply propext
    constructor
    · rintro ⟨member,inside⟩
      exact ⟨iso.backward ⟨v,member⟩,inside,
        (congrArg Subtype.val (iso.right_inverse ⟨v,member⟩)).symm⟩
    · rintro ⟨a,inside,same⟩
      subst v
      refine ⟨(iso.forward a).property,?_⟩
      change T (iso.backward (iso.forward a))
      simpa only [iso.left_inverse] using inside
  rw [image] at joined
  exact joined

theorem selfcore_WHOLE_chain_ALL_original_hierarchy_nodes_lift
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (T : state.carrier → Prop) (e : state.carrier)
    (descent : HierarchyDescent (fun a b => state.returned.graph.val (some a) (some b))
      (fun _ => True) state.point T e) :
    HierarchyDescent
      (fun a b => (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) (some b))
      (fun _ => True) (selfcoreLiteralNativeChainProduce levels state code).point
      (fun v => ∃ a : state.carrier,T a ∧ v=selfcoreWholeChainOriginalEmbedding levels state code a)
      (selfcoreWholeChainOriginalEmbedding levels state code e) := by
  induction levels with
  | nil =>
    have image : (fun v => ∃ a : state.carrier,T a ∧ v=selfcoreWholeChainOriginalEmbedding [] state code a)=T := by
      funext v
      exact propext ⟨fun ⟨a,inside,same⟩ => same ▸ inside,fun inside => ⟨v,inside,rfl⟩⟩
    rw [image]
    exact descent
  | cons level remaining ih =>
    let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
    let embed := selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst
    have first := selfcore_literal_chain_advance_ALL_original_hierarchy_nodes_lift level remaining state code.fst T e descent
    have result := ih next code.snd (fun v => ∃ a : state.carrier,T a ∧ v=embed a) (embed e) first
    have image :
        (fun v => ∃ b : next.carrier,(∃ a : state.carrier,T a ∧ b=embed a) ∧
          v=selfcoreWholeChainOriginalEmbedding remaining next code.snd b)=
        (fun v => ∃ a : state.carrier,T a ∧ v=selfcoreWholeChainOriginalEmbedding (level::remaining) state code a) := by
      funext v
      apply propext
      constructor
      · rintro ⟨b,⟨a,inside,same⟩,placed⟩
        subst b
        exact ⟨a,inside,placed⟩
      · rintro ⟨a,inside,placed⟩
        exact ⟨embed a,⟨a,inside,rfl⟩,placed⟩
    rw [image] at result
    exact result

theorem selfcore_WHOLE_chain_decoded_original_body_CANONICAL_hierarchy_node
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) :
    HierarchyDescent
      (fun a b => (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) (some b))
      (fun _ => True) (selfcoreLiteralNativeChainProduce levels state code).point
      (fun v => ∃ a : state.carrier,selfcoreWholeChainOriginalDecode levels state code v=some a)
      (selfcoreWholeChainOriginalEmbedding levels state code state.point) := by
  have recovered := selfcore_WHOLE_chain_ALL_original_hierarchy_nodes_lift levels state code (fun _ => True) state.point .self
  have image :
      (fun v => ∃ a : state.carrier,True ∧ v=selfcoreWholeChainOriginalEmbedding levels state code a)=
      (fun v => ∃ a : state.carrier,selfcoreWholeChainOriginalDecode levels state code v=some a) := by
    funext v
    apply propext
    constructor
    · rintro ⟨a,_,same⟩
      exact ⟨a,(selfcore_WHOLE_chain_original_decode_exact_inverse levels state code v a).mpr same⟩
    · rintro ⟨a,decoded⟩
      exact ⟨a,trivial,(selfcore_WHOLE_chain_original_decode_exact_inverse levels state code v a).mp decoded⟩
  rw [image] at recovered
  exact recovered

end ReducibleFlow.Formal

