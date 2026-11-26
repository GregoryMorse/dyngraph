module
public import SelfcoreActualTowerReturnFrame

@[expose] public section

/-! Independent matrices recover from actual assembled physical arcs.
Return graphs and deleted-header component labels recover without assuming
an assembled hierarchy or its marked validity. -/
namespace ReducibleFlow.Formal
universe u v
variable {V : Type u} {Q : Type v}

noncomputable def selfcoreTowerMatrixAssembledRelation
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame) : V → V → Prop :=
  singleEntryInflationRelation (selfcoreTowerReturnChoicesToInflationData vertices entryIn
    (selfcoreTowerExitMatricesToReturnChoices frame matrices))

theorem selfcore_independent_tower_ALL_outgoing_physical_recovery
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (loopless : Loopless outer) (q : Q) (a : SelfcoreTowerCell label q) (r : Q) :
    (selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices a.val (entry r) ∧ q≠r) ↔
      selfcoreTowerDecodedExit frame matrices q a r := by
  have actual := single_entry_inflation_outgoing_iff
    (selfcoreTowerReturnChoicesToInflationData vertices entryIn (selfcoreTowerExitMatricesToReturnChoices frame matrices))
    entryIn loopless a.val r
  rw [a.property] at actual
  exact actual.trans (selfcore_tower_matrix_choices_outgoing_cell_exact frame matrices q a r)

theorem selfcore_independent_tower_ALL_matrix_cells_physical_recovery
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (loopless : Loopless outer) (q : Q) (row : SelfcoreTowerExitRow frame q)
    (target : SelfcoreTowerExitTarget outer ret q) :
    selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices row.val.val (entry target.val) ↔
      (matrices q).val row target := by
  have different : q≠target.val := by
    intro same
    have arc := target.property.1
    rw [← same] at arc
    exact loopless q arc
  have actual := selfcore_independent_tower_ALL_outgoing_physical_recovery vertices entryIn frame matrices loopless q row.val target.val
  have withoutGuard : selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices row.val.val (entry target.val) ↔
      selfcoreTowerDecodedExit frame matrices q row.val target.val :=
    ⟨fun edge => actual.mp ⟨edge,different⟩,fun edge => (actual.mpr edge).1⟩
  exact withoutGuard.trans (selfcore_tower_matrix_decoded_cell_roundtrip frame matrices q row target)

noncomputable def selfcoreTowerMatricesRecoveredFromPhysicalGraph
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (loopless : Loopless outer) : SelfcoreTowerExitMatrices frame := by
  intro q
  refine ⟨fun row target => selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices row.val.val (entry target.val),?_,?_⟩
  · intro target
    obtain ⟨row,edge⟩ := (matrices q).property.1 target
    exact ⟨row,(selfcore_independent_tower_ALL_matrix_cells_physical_recovery vertices entryIn frame matrices loopless q row target).mpr edge⟩
  · intro row mandatory
    obtain ⟨target,edge⟩ := (matrices q).property.2 row mandatory
    exact ⟨target,(selfcore_independent_tower_ALL_matrix_cells_physical_recovery vertices entryIn frame matrices loopless q row target).mpr edge⟩

theorem selfcore_independent_tower_WHOLE_physical_matrix_roundtrip
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (loopless : Loopless outer) :
    selfcoreTowerMatricesRecoveredFromPhysicalGraph vertices entryIn frame matrices loopless=matrices := by
  funext q
  apply Subtype.ext
  funext row target
  exact propext (selfcore_independent_tower_ALL_matrix_cells_physical_recovery vertices entryIn frame matrices loopless q row target)

theorem selfcore_independent_tower_ancestor_shots_physical_recovery
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (loopless : Loopless outer) (q : Q) (a : SelfcoreTowerCell label q) :
    (∃ r,ret=some r ∧ q≠r ∧ selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices a.val (entry r)) ↔
      frame.above q a := by
  constructor
  · rintro ⟨r,returned,different,edge⟩
    have decoded := (selfcore_independent_tower_ALL_outgoing_physical_recovery vertices entryIn frame matrices loopless q a r).mp ⟨edge,different⟩
    exact (selfcoreTowerMatricesToFixedSources frame matrices).returned q a r returned |>.mp decoded
  · intro above
    obtain ⟨r,returned,arc⟩ := frame.aboveSupported q a above
    have decoded := (selfcoreTowerMatricesToFixedSources frame matrices).returned q a r returned |>.mpr above
    have physical := (selfcore_independent_tower_ALL_outgoing_physical_recovery vertices entryIn frame matrices loopless q a r).mpr decoded
    exact ⟨r,returned,physical.2,physical.1⟩

theorem selfcore_independent_tower_ALL_return_graphs_physical_recovery
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (loopless : Loopless outer) (q : Q) :
    returnRelation (selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices)
      (fun a => label a=q) ⟨entry q,entryIn q⟩=(frame.returns q).graph.val :=
  selfcore_tower_independent_assembled_return_graph_exact vertices entryIn loopless
    (selfcoreTowerExitMatricesToReturnChoices frame matrices)
    (selfcore_tower_matrix_choices_return_eligibility_derived frame matrices) q

theorem selfcore_independent_tower_ALL_deleted_component_labels_recovered
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (root : Q) (singleton : ∀ a,label a=root → a=entry root)
    (flat : Acyclic (deleteVertex outer root)) (a b : V) :
    componentOf (deleteVertex (selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices) (entry root)) a=
      componentOf (deleteVertex (selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices) (entry root)) b ↔ label a=label b :=
  single_entry_inflation_flat_level_ALL_component_labels_exact
    (selfcoreTowerReturnChoicesToInflationData vertices entryIn (selfcoreTowerExitMatricesToReturnChoices frame matrices))
    entryIn root singleton flat a b

end ReducibleFlow.Formal

