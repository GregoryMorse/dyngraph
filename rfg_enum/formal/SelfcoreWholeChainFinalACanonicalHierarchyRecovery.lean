module
public import SelfcoreCountedACanonicalChildRecovery

@[expose] public section

/-! ALL original body nodes embed into the actual final A graph. The complete
native-chain terminal region is a canonical node of the whole physical graph. -/
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_counted_A_ALL_original_body_hierarchy_nodes_lift
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True))
    (T : C → Prop) (e : C)
    (descent : HierarchyDescent (fun a b => returned.graph.val (some a) (some b)) (fun _ => True) point T e) :
  let graph := selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix
  HierarchyDescent graph.val (fun _ => True) (selfcoreNativeOneChildEntry child point h)
    (fun v => ∃ a : C,T a ∧ v=Sum.inr a) (Sum.inr e) := by
  intro graph
  let E := graph.val
  let region := ChildRegion E (fun _ => True) (selfcoreNativeOneChildEntry child point h) (Sum.inr point)
  let iso := selfcoreCountedACanonicalChildGraphIso h child targets body point primitive returned different matrix
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  let nativeVertices := subtypeListing vertices region
  have strong : Strong (inducedRelation E region) := graph_iso_strong iso returned.bodyStrong
  have oldHU := selfcore_genuine_return_body_original_header_HU point returned
  let old : MarkedStrongState := ⟨C,body,(fun a b => returned.graph.val (some a) (some b)),point,(fun _ => False),
    returned.bodyStrong,(finite_collapse_iff_hu body.elements body.complete (returned.bodyStrong point)).mpr oldHU⟩
  let childState : MarkedStrongState := ⟨{v // region v},nativeVertices,inducedRelation E region,
    iso.forward point,(fun _ => False),strong,
    (finite_collapse_iff_hu nativeVertices.elements nativeVertices.complete (strong (iso.forward point))).mpr
      ((iso_hu_iff iso).mp oldHU)⟩
  have native := marked_core_hierarchy_descent_relabel old childState iso rfl T e descent
  have top := selfcore_counted_A_actual_canonical_child_ORIGINAL_hierarchy_node h child targets body point primitive returned different matrix
  have hierarchy := (hierarchy_characterization vertices.elements vertices.complete
    (graph.property.1 (selfcoreNativeOneChildEntry child point h))).mp graph.property.2.2
  have childHierarchy : EntryHierarchy E region (iso.forward point).val := descent_hierarchy hierarchy top
  have childFlow : FlowOn E region (iso.forward point).val :=
    descent_flow (fun a _ => by
      change Reach (inside E (fun _ => True)) (selfcoreNativeOneChildEntry child point h) a
      rw [inside_true_eq]; exact graph.property.1 _ a) top
  have lifted := original_native_subtype_hierarchy_descent_ambient_lift (iso.forward point)
    childHierarchy childFlow (fun a => T (iso.backward a)) (iso.forward e) native
  have joined := descent_trans top lifted
  have image : nativeHierarchyRegionImage region (fun a => T (iso.backward a))=
      (fun v => ∃ a : C,T a ∧ v=Sum.inr a) := by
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

theorem selfcore_literal_WHOLE_chain_final_A_decoded_original_body_CANONICAL_node
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) :
  let final := selfcoreLiteralNativeChainProduce levels state code
  let graph := selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix
  HierarchyDescent graph.val (fun _ => True) (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) final.point ⟨0,by omega⟩)
    (fun v => match v with | .inl _ => False | .inr a => ∃ old : state.carrier,selfcoreWholeChainOriginalDecode levels state code a=some old)
    (Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code state.point)) := by
  intro final graph
  have different : (⟨1,by omega⟩ : Fin (size+2))≠⟨0,by omega⟩ := by
    intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  have recovered := selfcore_counted_A_ALL_original_body_hierarchy_nodes_lift
    (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix
    (fun a => ∃ old : state.carrier,selfcoreWholeChainOriginalDecode levels state code a=some old)
    (selfcoreWholeChainOriginalEmbedding levels state code state.point)
    (selfcore_WHOLE_chain_decoded_original_body_CANONICAL_hierarchy_node levels state code)
  have image :
      (fun v : SelfcoreNativeOneChildCarrier (Fin (size+2)) ⟨1,by omega⟩ final.carrier =>
        ∃ a : final.carrier,(∃ old : state.carrier,selfcoreWholeChainOriginalDecode levels state code a=some old) ∧ v=Sum.inr a)=
      (fun v => match v with | .inl _ => False | .inr a => ∃ old : state.carrier,selfcoreWholeChainOriginalDecode levels state code a=some old) := by
    funext v
    cases v with
    | inl q =>
      apply propext
      constructor
      · rintro ⟨a,_,same⟩; cases same
      · exact False.elim
    | inr a =>
      apply propext
      constructor
      · rintro ⟨b,decoded,same⟩
        exact (Sum.inr.inj same).symm ▸ decoded
      · intro decoded; exact ⟨a,decoded,rfl⟩
  rw [image] at recovered
  exact recovered

theorem selfcore_counted_A_original_region_internal_flat
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True))
    (T : C → Prop) (e : C) (entryIn : T e)
    (flat : Acyclic (deleteVertex (inside (fun a b => returned.graph.val (some a) (some b)) T) e)) :
  let graph := selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix
  Acyclic (deleteVertex (inside graph.val (fun v => ∃ a : C,T a ∧ v=Sum.inr a)) (Sum.inr e)) := by
  intro graph
  let image := fun v : SelfcoreNativeOneChildCarrier Q child C => ∃ a : C,T a ∧ v=Sum.inr a
  let labels : LabelIso {a : C // T a} {v : SelfcoreNativeOneChildCarrier Q child C // image v} := {
    forward := fun a => ⟨Sum.inr a.val,⟨a.val,a.property,rfl⟩⟩
    backward := fun v => ⟨v.property.choose,v.property.choose_spec.1⟩
    left_inverse := fun a => by
      apply Subtype.ext
      have selected := (show image (Sum.inr a.val) from ⟨a.val,a.property,rfl⟩).choose_spec.2
      exact (Sum.inr.inj selected).symm
    right_inverse := fun v => Subtype.ext v.property.choose_spec.2.symm }
  let bodyIso := selfcoreCountedACanonicalChildGraphIso h child targets body point primitive returned different matrix
  let regionIso : GraphIso (inducedRelation (fun a b => returned.graph.val (some a) (some b)) T)
      (inducedRelation graph.val image) := {
    forward := labels.forward
    backward := labels.backward
    left_inverse := labels.left_inverse
    right_inverse := labels.right_inverse
    edge_iff := fun a b => bodyIso.edge_iff a.val b.val }
  let oldRoot : {a : C // T a} := ⟨e,entryIn⟩
  have oldNativeFlat : Acyclic (deleteVertex (inducedRelation (fun a b => returned.graph.val (some a) (some b)) T) oldRoot) := by
    have edges : ∀ a b,deleteVertex (inducedRelation (fun a b => returned.graph.val (some a) (some b)) T) oldRoot a b →
        deleteVertex (inside (fun a b => returned.graph.val (some a) (some b)) T) e a.val b.val := by
      intro a b edge
      exact ⟨fun same => edge.1 (Subtype.ext same),fun same => edge.2.1 (Subtype.ext same),a.property,b.property,edge.2.2⟩
    intro a b edge path
    exact flat a.val b.val (edges a b edge) (reach_map Subtype.val edges path)
  have nativeFlat := graph_iso_acyclic (regionIso.deleted oldRoot) oldNativeFlat
  let root := regionIso.forward oldRoot
  intro a b edge path
  let na : {v // image v} := ⟨a,edge.2.2.1⟩
  let nb : {v // image v} := ⟨b,edge.2.2.2.1⟩
  have nativeEdge : deleteVertex (inducedRelation graph.val image) root na nb :=
    ⟨fun same => edge.1 (congrArg Subtype.val same),
     fun same => edge.2.1 (congrArg Subtype.val same),edge.2.2.2.2⟩
  exact nativeFlat na nb nativeEdge ((deleted_reach_induced_iff root nb na).mpr path)

noncomputable def selfcoreCountedAOriginalMarkedState
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) (mark : C) : MarkedStrongState :=
  let graph := selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix
  ⟨SelfcoreNativeOneChildCarrier Q child C,sumListing (subtypeListing targets (fun q => q≠child)) body,
    graph.val,selfcoreNativeOneChildEntry child point h,(fun v => v=Sum.inr mark),graph.property.1,graph.property.2.2⟩

theorem selfcore_counted_A_original_flat_fat_region_is_least_marked_node
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True))
    (T : C → Prop) (e mark : C)
    (descent : HierarchyDescent (fun a b => returned.graph.val (some a) (some b)) (fun _ => True) point T e)
    (flat : Acyclic (deleteVertex (inside (fun a b => returned.graph.val (some a) (some b)) T) e))
    (marked : T mark) (fat : ∃ a : C,T a ∧ a≠mark) :
    OriginalLeastFatMarkNode (selfcoreCountedAOriginalMarkedState h child targets body point primitive returned different matrix mark) (Sum.inr mark)
      (fun v => ∃ a : C,T a ∧ v=Sum.inr a) (Sum.inr e) := by
  let graph := selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix
  let image := fun v : SelfcoreNativeOneChildCarrier Q child C => ∃ a : C,T a ∧ v=Sum.inr a
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  have canonical := selfcore_counted_A_ALL_original_body_hierarchy_nodes_lift h child targets body point primitive returned different matrix T e descent
  have oldHierarchy := selfcore_genuine_return_body_original_hierarchy body point returned
  have oldEntry := descent_header_in oldHierarchy descent
  have hierarchy := (hierarchy_characterization vertices.elements vertices.complete (graph.property.1 _)).mp graph.property.2.2
  have flow : FlowOn graph.val (fun _ => True) (selfcoreNativeOneChildEntry child point h) := by
    intro a _; simpa only [inside_true_eq] using graph.property.1 (selfcoreNativeOneChildEntry child point h) a
  have markedImage : image (Sum.inr mark) := ⟨mark,marked,rfl⟩
  have fatImage : ∃ v,image v ∧ v≠Sum.inr mark := by
    obtain ⟨a,member,different⟩ := fat
    exact ⟨Sum.inr a,⟨a,member,rfl⟩,fun same => different (Sum.inr.inj same)⟩
  have entryImage : image (Sum.inr e) := ⟨e,oldEntry,rfl⟩
  have imageFlat := selfcore_counted_A_original_region_internal_flat h child targets body point primitive returned different matrix T e oldEntry flat
  refine ⟨canonical,markedImage,fatImage,?_⟩
  intro U f other contains fatU
  rcases hierarchy_descents_laminar hierarchy flow canonical other with subset | subset | disjoint
  · exact subset
  · have localDescent := hierarchy_descents_rebase hierarchy flow canonical other subset
    rcases descent_top_or_outside localDescent with ⟨whole,_⟩ | outside
    · exact fun a member => whole.symm ▸ member
    · have singleton := selfcore_flat_hierarchy_ALL_proper_regions_singleton entryImage imageFlat localDescent outside
      obtain ⟨v,member,different⟩ := fatU
      have first : v=f := by rw [singleton] at member; exact member
      have second : (Sum.inr mark : SelfcoreNativeOneChildCarrier Q child C)=f := by rw [singleton] at contains; exact contains
      exact False.elim (different (first.trans second.symm))
  · exact False.elim (disjoint (Sum.inr mark) markedImage contains)

theorem selfcore_literal_FS_WHOLE_chain_final_A_ORIGINAL_least_fat_terminal
    {C : Type} (levels : List SelfcoreLiteralMLevel) (vertices : FiniteListing C) (point : C)
    (terminal : FlatStrongGraph C point) (selected : C → Prop) (nonempty : ∃ a,selected a)
    (assignment : {a : C // selected a} → Fin (levels.length+1)) (large : 2≤vertices.elements.length)
    (code : SelfcoreLiteralNativeChainCode levels (selfcoreLiteralFSChainStart (levels.length+1) vertices point terminal selected nonempty assignment))
    (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels (selfcoreLiteralFSChainStart (levels.length+1) vertices point terminal selected nonempty assignment) code).carrier //
        (selfcoreLiteralNativeChainProduce levels (selfcoreLiteralFSChainStart (levels.length+1) vertices point terminal selected nonempty assignment) code).returned.graph.val (some a) none} (fun _ => True)) :
  let state := selfcoreLiteralFSChainStart (levels.length+1) vertices point terminal selected nonempty assignment
  let final := selfcoreLiteralNativeChainProduce levels state code
  let different : (⟨1,by omega⟩ : Fin (size+2))≠⟨0,by omega⟩ := by
    intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  OriginalLeastFatMarkNode
    (selfcoreCountedAOriginalMarkedState ⟨0,by omega⟩ ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point
      primitive final.returned different matrix final.mark) (Sum.inr final.mark)
    (fun v => ∃ a : final.carrier,(∃ old : state.carrier,selfcoreWholeChainOriginalDecode levels state code a=some old) ∧ v=Sum.inr a)
    (Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code state.point)) := by
  intro state final different
  have least := selfcore_literal_FS_WHOLE_chain_ORIGINAL_terminal_least_fat_node
    levels vertices point terminal selected nonempty assignment large code
  have flat := selfcore_WHOLE_chain_decoded_body_internal_flat levels state code
    (selfcore_literal_FS_terminal_body_flat (levels.length+1) vertices point terminal selected nonempty assignment)
  exact selfcore_counted_A_original_flat_fat_region_is_least_marked_node
    (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix
    (fun a => ∃ old : state.carrier,selfcoreWholeChainOriginalDecode levels state code a=some old)
    (selfcoreWholeChainOriginalEmbedding levels state code state.point) final.mark
    least.1 flat least.2.1 least.2.2.1

theorem selfcore_literal_Is_WHOLE_chain_final_A_ORIGINAL_least_fat_terminal
    {Q : Type} (levels : List SelfcoreLiteralMLevel) (h child r : Q)
    (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (vertices : FiniteListing Q) (terminal : FlatMarkedWholeIsGraph Q h child r)
    (assignment : {a : Q // terminal.val.val.val a r} → Fin (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels (selfcoreLiteralIsChainStart (levels.length+1) h child r childDifferent returnDifferent returnNotChild vertices terminal assignment))
    (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels (selfcoreLiteralIsChainStart (levels.length+1) h child r childDifferent returnDifferent returnNotChild vertices terminal assignment) code).carrier //
        (selfcoreLiteralNativeChainProduce levels (selfcoreLiteralIsChainStart (levels.length+1) h child r childDifferent returnDifferent returnNotChild vertices terminal assignment) code).returned.graph.val (some a) none} (fun _ => True)) :
  let state := selfcoreLiteralIsChainStart (levels.length+1) h child r childDifferent returnDifferent returnNotChild vertices terminal assignment
  let final := selfcoreLiteralNativeChainProduce levels state code
  let different : (⟨1,by omega⟩ : Fin (size+2))≠⟨0,by omega⟩ := by
    intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  OriginalLeastFatMarkNode
    (selfcoreCountedAOriginalMarkedState ⟨0,by omega⟩ ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point
      primitive final.returned different matrix final.mark) (Sum.inr final.mark)
    (fun v => ∃ a : final.carrier,(∃ old : state.carrier,selfcoreWholeChainOriginalDecode levels state code a=some old) ∧ v=Sum.inr a)
    (Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code state.point)) := by
  intro state final different
  have least := selfcore_literal_Is_WHOLE_chain_ORIGINAL_terminal_least_fat_node
    levels h child r childDifferent returnDifferent returnNotChild vertices terminal assignment code
  have flat := selfcore_WHOLE_chain_decoded_body_internal_flat levels state code
    (selfcore_literal_Is_terminal_body_flat (levels.length+1) h child r childDifferent returnDifferent returnNotChild vertices terminal assignment)
  exact selfcore_counted_A_original_flat_fat_region_is_least_marked_node
    (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point
    primitive final.returned different matrix
    (fun a => ∃ old : state.carrier,selfcoreWholeChainOriginalDecode levels state code a=some old)
    (selfcoreWholeChainOriginalEmbedding levels state code state.point) final.mark
    least.1 flat least.2.1 least.2.2.1

end ReducibleFlow.Formal

