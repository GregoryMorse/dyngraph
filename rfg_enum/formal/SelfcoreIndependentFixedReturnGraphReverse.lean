module
public import SelfcoreWholeChainGraphInjectivity

@[expose] public section

/-! Independent original fixed-return graph fibers, specified by literal
single-entry/quotient conditions, original return relations and physical
ancestor shots. No existence of a code is a membership condition. -/
namespace ReducibleFlow.Formal
open Classical
universe u v

noncomputable def SelfcoreIndependentFixedReturnGraph {V : Type u} {Q : Type v}
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) : Type u :=
  {graph : SingleEntryInflationGraph outer label entry //
    (∀ q,returnRelation graph.val (fun a => label a=q) ⟨entry q,entryIn q⟩=(frame.returns q).graph.val) ∧
    (∀ q (a : SelfcoreTowerCell label q) r,ret=some r →
      (graph.val a.val (entry r) ∧ q≠r ↔ frame.above q a))}

noncomputable def selfcoreIndependentFixedReturnGraphSources {V : Type u} {Q : Type v}
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret)
    (graph : SelfcoreIndependentFixedReturnGraph frame) : SelfcoreTowerFixedExitSources frame := by
  let data := singleEntryInflationGraphToData entryIn graph.val
  refine {
    outgoing := fun _ a r => data.outgoing a.val r
    supported := fun _ a _ edge => a.property ▸ data.outgoing_supported _ _ edge
    covered := ?_
    returned := ?_
    eligible := ?_ }
  · intro q r arc
    obtain ⟨a,member,edge⟩ := data.outgoing_covered q r arc
    exact ⟨⟨a,member⟩,edge⟩
  · intro q a r returned
    have physical := graph.property.2 q a r returned
    change (label a.val≠r ∧ graph.val.val a.val (entry r)) ↔ _
    rw [a.property]
    exact and_comm.trans physical
  · intro q a
    have relation := congrFun (congrFun (graph.property.1 q) (some a)) none
    have physical : (∃ r,data.outgoing a.val r) ↔
        returnRelation graph.val.val (fun a => label a=q) ⟨entry q,entryIn q⟩ (some a) none := by
      constructor
      · rintro ⟨r,different,edge⟩
        refine ⟨entry r,?_,edge⟩
        intro member
        exact different (a.property.trans (member.symm.trans (entryIn r)))
      · rintro ⟨b,outside,edge⟩
        have different : label a.val≠label b := fun same => outside (same.symm.trans a.property)
        have target := graph.val.property.2.2.2.1 a.val b edge different
        exact ⟨label b,different,target ▸ edge⟩
    exact physical.trans (Iff.of_eq relation)

noncomputable def selfcoreIndependentFixedReturnGraphExtract {V : Type u} {Q : Type v}
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret)
    (graph : SelfcoreIndependentFixedReturnGraph frame) : SelfcoreTowerExitMatrices frame :=
  selfcoreTowerFixedSourcesToMatrices frame (selfcoreIndependentFixedReturnGraphSources frame graph)

noncomputable def selfcoreIndependentFixedReturnGraphAssemble {V : Type u} {Q : Type v}
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (loopless : Loopless outer)
    (matrices : SelfcoreTowerExitMatrices frame) : SelfcoreIndependentFixedReturnGraph frame := by
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn (selfcoreTowerExitMatricesToReturnChoices frame matrices)
  refine ⟨singleEntryInflationDataToGraph entryIn loopless data,?_,?_⟩
  · exact selfcore_independent_tower_ALL_return_graphs_physical_recovery vertices entryIn frame matrices loopless
  · intro q a r returned
    have physical := selfcore_independent_tower_ALL_outgoing_physical_recovery vertices entryIn frame matrices loopless q a r
    exact physical.trans ((selfcoreTowerMatricesToFixedSources frame matrices).returned q a r returned)

theorem selfcore_independent_fixed_return_graph_extract_assemble_original {V : Type u} {Q : Type v}
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (loopless : Loopless outer)
    (graph : SelfcoreIndependentFixedReturnGraph frame) :
  selfcoreIndependentFixedReturnGraphAssemble vertices entryIn frame loopless
    (selfcoreIndependentFixedReturnGraphExtract frame graph)=graph := by
  let original := singleEntryInflationGraphToData entryIn graph.val
  let sources := selfcoreIndependentFixedReturnGraphSources frame graph
  let matrices := selfcoreIndependentFixedReturnGraphExtract frame graph
  let choices := selfcoreTowerExitMatricesToReturnChoices frame matrices
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn choices
  have sourceRecovered := selfcore_tower_fixed_source_data_roundtrip frame sources
  have dataRecovered : data=original := by
    apply single_entry_inflation_data_ext
    · funext a b
      apply propext
      constructor
      · rintro ⟨q,first,second,edge⟩
        have physical := congrFun (congrFun (graph.property.1 q) (some ⟨a,first⟩)) (some ⟨b,second⟩)
        exact ⟨first.trans second.symm,(Iff.of_eq physical).mpr edge⟩
      · rintro ⟨same,edge⟩
        have physical := congrFun (congrFun (graph.property.1 (label a)) (some ⟨a,rfl⟩)) (some ⟨b,same.symm⟩)
        exact ⟨label a,rfl,same.symm,(Iff.of_eq physical).mp edge⟩
    · funext a r
      apply propext
      have cell := selfcore_tower_matrix_choices_outgoing_cell_exact frame matrices (label a) ⟨a,rfl⟩ r
      have exactSource := congrArg (fun source => source.outgoing (label a) ⟨a,rfl⟩ r) sourceRecovered
      exact cell.trans (Iff.of_eq exactSource)
  have originalRecovered := single_entry_inflation_graph_roundtrip entryIn loopless graph.val
  have relations := (congrArg singleEntryInflationRelation dataRecovered).trans (congrArg Subtype.val originalRecovered)
  exact Subtype.ext (Subtype.ext relations)

theorem selfcore_independent_fixed_return_graph_assemble_extract_matrices {V : Type u} {Q : Type v}
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (loopless : Loopless outer)
    (matrices : SelfcoreTowerExitMatrices frame) :
  selfcoreIndependentFixedReturnGraphExtract frame
    (selfcoreIndependentFixedReturnGraphAssemble vertices entryIn frame loopless matrices)=matrices := by
  funext q
  apply Subtype.ext
  funext row target
  apply propext
  have different : q≠target.val := by
    intro same
    have arc := target.property.1
    rw [← same] at arc
    exact loopless q arc
  have physical := selfcore_independent_tower_ALL_matrix_cells_physical_recovery vertices entryIn frame matrices loopless q row target
  change (label row.val.val≠target.val ∧
    selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices row.val.val (entry target.val)) ↔ _
  rw [row.val.property]
  exact ⟨fun edge => physical.mp edge.2,fun edge => ⟨different,physical.mpr edge⟩⟩

noncomputable def selfcoreIndependentFixedReturnGraphLabels {V : Type u} {Q : Type v}
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (loopless : Loopless outer) :
  LabelIso (SelfcoreIndependentFixedReturnGraph frame) (SelfcoreTowerExitMatrices frame) where
  forward := selfcoreIndependentFixedReturnGraphExtract frame
  backward := selfcoreIndependentFixedReturnGraphAssemble vertices entryIn frame loopless
  left_inverse := selfcore_independent_fixed_return_graph_extract_assemble_original vertices entryIn frame loopless
  right_inverse := selfcore_independent_fixed_return_graph_assemble_extract_matrices vertices entryIn frame loopless

noncomputable def selfcoreIndependentFixedReturnGraphListing {V : Type u} {Q : Type v}
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q) {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (loopless : Loopless outer) :
  FiniteListing (SelfcoreIndependentFixedReturnGraph frame) :=
  listingViaLabels (selfcoreIndependentFixedReturnGraphLabels vertices entryIn frame loopless)
    (selfcoreTowerWholeMatrixListing vertices targets frame)

theorem selfcore_independent_fixed_return_GRAPH_WHOLE_original_count_actual_lift_product {V : Type u} {Q : Type v}
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q) {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (loopless : Loopless outer) :
  (finiteCardinality ⟨selfcoreIndependentFixedReturnGraphListing vertices targets entryIn frame loopless⟩ : Int)=
    (targets.elements.map (fun q => standaloneValidHeaderSelfcoreLift
      (selfcoreTowerExitTargetListing targets outer ret q).elements.length
      (subtypeListing (selfcoreTowerExitRowListing vertices frame q) (fun a => frame.above q a.val)).elements.length
      (subtypeListing (selfcoreTowerExitRowListing vertices frame q) (fun a => ¬ frame.above q a.val)).elements.length)).prod := by
  let graphLabels := selfcoreIndependentFixedReturnGraphLabels vertices entryIn frame loopless
  let sourceLabels := selfcoreTowerFixedExitSourceLabels frame
  have graphCount := cardinality_bijection ⟨selfcoreIndependentFixedReturnGraphListing vertices targets entryIn frame loopless⟩
    ⟨selfcoreTowerWholeMatrixListing vertices targets frame⟩ graphLabels.forward graphLabels.backward
    graphLabels.left_inverse graphLabels.right_inverse
  have sourceCount := cardinality_bijection ⟨selfcoreTowerFixedExitSourceListing vertices targets frame⟩
    ⟨selfcoreTowerWholeMatrixListing vertices targets frame⟩ sourceLabels.forward sourceLabels.backward
    sourceLabels.left_inverse sourceLabels.right_inverse
  have counts := graphCount.trans sourceCount.symm
  exact (congrArg (fun n : Nat => (n : Int)) counts).trans
    (selfcore_tower_WHOLE_fixed_return_source_fiber_actual_lift_product vertices targets frame)

noncomputable def selfcoreOriginalCanonicalLevelFixedReturnGraph
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (first second : MarkedLevelVertex state) (different : first≠second)
    (ret : Option (MarkedLevelVertex state)) :
  SelfcoreIndependentFixedReturnGraph (selfcoreActualTowerReturnFrame state loopless first second different ret) := by
  refine ⟨markedTowerLevelGraph state loopless,(fun _ => rfl),?_⟩
  intro q a r returned
  change (state.relation a.val (markedLevelEntry state r) ∧ q≠r) ↔
    ∃ s,ret=some s ∧ (markedTowerLevelData state loopless).outgoing a.val s
  constructor
  · rintro ⟨edge,outside⟩
    refine ⟨r,returned,?_⟩
    exact ⟨(fun equal => outside (a.property.symm.trans equal)),edge⟩
  · rintro ⟨s,same,outside,edge⟩
    have equal := Option.some.inj (same.symm.trans returned)
    cases equal
    exact ⟨edge,(fun equal => outside (a.property.trans equal))⟩

theorem selfcore_original_canonical_level_fixed_return_extract_assemble_ALL_graph_edges
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (first second : MarkedLevelVertex state) (different : first≠second)
    (ret : Option (MarkedLevelVertex state)) :
  let frame := selfcoreActualTowerReturnFrame state loopless first second different ret
  let graph := selfcoreOriginalCanonicalLevelFixedReturnGraph state loopless first second different ret
  (selfcoreIndependentFixedReturnGraphAssemble state.vertices
      (fun q => (marked_level_entry_spec state q).1) frame (marked_level_relation_loopless state)
      (selfcoreIndependentFixedReturnGraphExtract frame graph)).val.val=state.relation := by
  intro frame graph
  exact congrArg (fun original => original.val.val)
    (selfcore_independent_fixed_return_graph_extract_assemble_original state.vertices
      (fun q => (marked_level_entry_spec state q).1) frame (marked_level_relation_loopless state) graph)

end ReducibleFlow.Formal

