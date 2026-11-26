module
public import SelfcoreOriginalOuterACompleteChain
public import StandaloneValidHeaderSelfcoreAlphabetCache

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_original_NO_marked_fat_child_ALL_level_cells_singleton
    (state : MarkedStrongState.{0}) (shape : CoreSelfcoreShape state)
    (noneFat : ∀ q,¬ MarkedLevelFatChild state q) :
    ∀ q a,markedLevelLabel state a=q → a=markedLevelEntry state q := by
  intro q a member
  by_cases root : q=markedLevelLabel state state.header
  · exact ((marked_level_root_fiber state a).mp (member.trans root)).trans
      (root ▸ marked_level_entry_root state).symm
  by_cases marked : ∃ x,state.marks x ∧ markedLevelLabel state x=q
  · by_cases equal : a=markedLevelEntry state q
    · exact equal
    · exact False.elim (noneFat q ⟨⟨a,markedLevelEntry state q,member,(marked_level_entry_spec state q).1,equal⟩,marked⟩)
  · have clean : ∀ b,markedLevelLabel state b=q → ¬ state.marks b :=
      fun b hit markedB => marked ⟨b,markedB,hit⟩
    obtain ⟨e,singleton⟩ := shape (fun b => markedLevelLabel state b=q) (markedLevelEntry state q)
      (marked_level_child_original_descent state q root) (fun hit => root hit.symm) clean
    have aEq := (Iff.of_eq (congrFun singleton a)).mp member
    have entryEq := (Iff.of_eq (congrFun singleton (markedLevelEntry state q))).mp (marked_level_entry_spec state q).1
    exact aEq.trans entryEq.symm

theorem selfcore_original_direct_FLAT_iff_NO_marked_fat_child
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (shape : CoreSelfcoreShape state) :
    Acyclic (deleteVertex state.relation state.header) ↔ ∀ q,¬ MarkedLevelFatChild state q := by
  constructor
  · intro flat q fat
    obtain ⟨a,b,atA,atB,different⟩ := fat.1
    exact different (acyclic_same_scc_eq flat (component_eq_iff.mp (atA.trans atB.symm)))
  · intro noneFat a b edge back
    have same : markedLevelLabel state a=markedLevelLabel state b :=
      component_eq_iff.mpr ⟨Reach.tail Reach.refl edge,back⟩
    have singleton := selfcore_original_NO_marked_fat_child_ALL_level_cells_singleton state shape noneFat
    have equal := (singleton (markedLevelLabel state b) a same).trans (singleton (markedLevelLabel state b) b rfl).symm
    exact loopless a (equal.symm ▸ edge.2.2)

noncomputable def selfcoreOriginalTwoMarkGraphState {V : Type} (vertices : FiniteListing V)
    (h m : V) (graph : StrongRootedGraph V h) : MarkedStrongState :=
  ⟨V,vertices,graph.val,h,(fun a => a=h ∨ a=m),graph.property.1,graph.property.2.2⟩

abbrev SelfcoreOriginalDirectFlatGraph {V : Type} (vertices : FiniteListing V) (h m : V) :=
  {graph : StrongRootedGraph V h // T1T2Collapse graph.val m ∧
    CoreSelfcoreShape (selfcoreOriginalTwoMarkGraphState vertices h m graph) ∧
    ∀ q,¬ MarkedLevelFatChild (selfcoreOriginalTwoMarkGraphState vertices h m graph) q}

noncomputable def selfcoreOriginalDirectFlatLabels {V : Type} (vertices : FiniteListing V) (h m : V) :
    LabelIso (SelfcoreOriginalDirectFlatGraph vertices h m) (FlatMarkedWholeValidGraph V h m) where
  forward := fun graph =>
    ⟨⟨graph.val.val,graph.val.property.1,
      (selfcore_original_direct_FLAT_iff_NO_marked_fat_child
        (selfcoreOriginalTwoMarkGraphState vertices h m graph.val) graph.val.property.2.1 graph.property.2.1).mpr graph.property.2.2,
      graph.val.property.2.1⟩,graph.property.1⟩
  backward := fun flat =>
    let graph : StrongRootedGraph V h := ⟨flat.val.val,flat.val.property.1,flat.val.property.2.2,
      (finite_collapse_iff_hu vertices.elements vertices.complete (flat.val.property.1 h)).mpr (flat_root_hu flat.val.property.2.1)⟩
    let core := selfcore_native_flat_graph_original_core_shape vertices h graph flat.val.property.2.1 (fun a => a=h ∨ a=m)
    ⟨graph,flat.property,core,
      (selfcore_original_direct_FLAT_iff_NO_marked_fat_child (selfcoreOriginalTwoMarkGraphState vertices h m graph)
        graph.property.2.1 core).mp flat.val.property.2.1⟩
  left_inverse := by intro graph; apply Subtype.ext; apply Subtype.ext; rfl
  right_inverse := by intro graph; apply Subtype.ext; apply Subtype.ext; rfl

theorem selfcore_original_direct_flat_BOTH_literal_graph_inverse_maps {V : Type}
    (vertices : FiniteListing V) (h m : V) :
    (∀ graph,(selfcoreOriginalDirectFlatLabels vertices h m).backward
      ((selfcoreOriginalDirectFlatLabels vertices h m).forward graph)=graph) ∧
    (∀ graph,(selfcoreOriginalDirectFlatLabels vertices h m).forward
      ((selfcoreOriginalDirectFlatLabels vertices h m).backward graph)=graph) :=
  ⟨(selfcoreOriginalDirectFlatLabels vertices h m).left_inverse,
    (selfcoreOriginalDirectFlatLabels vertices h m).right_inverse⟩

theorem selfcore_original_direct_flat_literal_ALL_graph_cells {V : Type}
    (vertices : FiniteListing V) (h m : V)
    (graph : SelfcoreOriginalDirectFlatGraph vertices h m) (a b : V) :
    ((selfcoreOriginalDirectFlatLabels vertices h m).forward graph).val.val a b ↔ graph.val.val a b := Iff.rfl

noncomputable def selfcoreOriginalDirectFlatGraphListing {V : Type} (vertices : FiniteListing V) (h m : V) :=
  listingViaLabels (selfcoreOriginalDirectFlatLabels vertices h m) (flatMarkedWholeValidGraphListing vertices h m)

theorem selfcore_original_direct_flat_WHOLE_literal_graph_count {V : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) :
    finiteCardinality ⟨selfcoreOriginalDirectFlatGraphListing vertices h m⟩=
      flatMarkedWholeShapeNative vertices.elements.length := by
  let labels := selfcoreOriginalDirectFlatLabels vertices h m
  rw [cardinality_bijection _ ⟨flatMarkedWholeValidGraphListing vertices h m⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse]
  exact flat_marked_WHOLE_original_native_shape_sum vertices different

theorem selfcore_original_direct_flat_actual_FL_query_WHOLE_count_and_cache
    {V Other : Type} (vertices : FiniteListing V) {h m : V} (different : m≠h)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    (standaloneValidHeaderFMMSharedMarkedQuery vertices.elements.length cache).1=
      finiteCardinality ⟨selfcoreOriginalDirectFlatGraphListing vertices h m⟩ ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMSharedMarkedQuery vertices.elements.length cache).2 := by
  have original := standalone_valid_header_selfcore_FL_WHOLE_original_and_SM_models vertices different cache valid
  refine ⟨original.1.trans ?_,original.2⟩
  exact (flat_marked_WHOLE_original_native_shape_sum vertices different).trans
    (selfcore_original_direct_flat_WHOLE_literal_graph_count vertices different).symm

end ReducibleFlow.Formal

