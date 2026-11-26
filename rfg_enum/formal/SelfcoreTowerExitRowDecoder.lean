module
public import SelfcoreTowerReturnCells
public import TowerExitScalarCounting
public import StandaloneValidHeaderSelfcoreReverseRecurrence

@[expose] public section

/-! Independent physical exit matrices construct covered native-arc source
subsets. Existing ancestor shots and mandatory rows derive exact eligibility. -/
namespace ReducibleFlow.Formal
universe u v
variable {V : Type u} {Q : Type v}

structure SelfcoreTowerExitFrame (outer : Q → Q → Prop) (label : V → Q) (entry : Q → V)
    (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) where
  returns : ∀ q,SelfcoreTowerReturnGraph (SelfcoreTowerCell label q) ⟨entry q,entryIn q⟩
  above : ∀ q,SelfcoreTowerCell label q → Prop
  aboveReturn : ∀ q a,above q a → (returns q).graph.val (some a) none
  aboveSupported : ∀ q a,above q a → ∃ r,ret=some r ∧ outer q r
  returnCovered : ∀ q r,ret=some r → outer q r → ∃ a,above q a

abbrev SelfcoreTowerExitRow {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (q : Q) :=
  {a : SelfcoreTowerCell label q // (frame.returns q).graph.val (some a) none}
abbrev SelfcoreTowerExitTarget (outer : Q → Q → Prop) (ret : Option Q) (q : Q) :=
  {r : Q // outer q r ∧ ret≠some r}
abbrev SelfcoreTowerExitMatrices {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) :=
  ∀ q,ExitLiftEdges (SelfcoreTowerExitTarget outer ret q) (SelfcoreTowerExitRow frame q) (fun a => ¬ frame.above q a.val)

noncomputable def selfcoreTowerDecodedExit {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (q : Q) (a : SelfcoreTowerCell label q) (r : Q) : Prop :=
  (ret=some r ∧ frame.above q a) ∨
    ∃ row : SelfcoreTowerExitRow frame q,row.val=a ∧ ∃ target : SelfcoreTowerExitTarget outer ret q,
      target.val=r ∧ (matrices q).val row target

theorem selfcore_tower_decoded_exit_native_arc_supported
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (q : Q) (a : SelfcoreTowerCell label q) (r : Q) (edge : selfcoreTowerDecodedExit frame matrices q a r) : outer q r := by
  rcases edge with ⟨returned,above⟩ | ⟨row,same,target,targetSame,_⟩
  · obtain ⟨s,returnS,arc⟩ := frame.aboveSupported q a above
    have equal := Option.some.inj (returnS.symm.trans returned)
    exact equal ▸ arc
  · exact targetSame ▸ target.property.1

theorem selfcore_tower_decoded_exit_ALL_native_arcs_covered
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (q r : Q) (arc : outer q r) : ∃ a,selfcoreTowerDecodedExit frame matrices q a r := by
  classical
  by_cases returned : ret=some r
  · obtain ⟨a,above⟩ := frame.returnCovered q r returned arc
    exact ⟨a,Or.inl ⟨returned,above⟩⟩
  · let target : SelfcoreTowerExitTarget outer ret q := ⟨r,arc,returned⟩
    obtain ⟨row,hit⟩ := (matrices q).property.1 target
    exact ⟨row.val,Or.inr ⟨row,rfl,target,rfl,hit⟩⟩

theorem selfcore_tower_decoded_exit_exact_return_row_eligibility
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (q : Q) (a : SelfcoreTowerCell label q) :
    (∃ r,selfcoreTowerDecodedExit frame matrices q a r) ↔ (frame.returns q).graph.val (some a) none := by
  classical
  constructor
  · rintro ⟨r,⟨returned,above⟩ | ⟨row,same,target,_,hit⟩⟩
    · exact frame.aboveReturn q a above
    · exact same ▸ row.property
  · intro returned
    by_cases above : frame.above q a
    · obtain ⟨r,same,arc⟩ := frame.aboveSupported q a above
      exact ⟨r,Or.inl ⟨same,above⟩⟩
    · let row : SelfcoreTowerExitRow frame q := ⟨a,returned⟩
      obtain ⟨target,hit⟩ := (matrices q).property.2 row above
      exact ⟨target.val,Or.inr ⟨row,rfl,target,rfl,hit⟩⟩

noncomputable def selfcoreTowerExitMatricesToReturnChoices
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame) :
    SelfcoreTowerReturnChoices outer label entry entryIn where
  returns := frame.returns
  sources := fun arc => ⟨(fun a => selfcoreTowerDecodedExit frame matrices arc.val.1 a arc.val.2),
    selfcore_tower_decoded_exit_ALL_native_arcs_covered frame matrices arc.val.1 arc.val.2 arc.property⟩

theorem selfcore_tower_matrix_choices_outgoing_cell_exact
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (q : Q) (a : SelfcoreTowerCell label q) (r : Q) :
    selfcoreTowerReturnOutgoing (selfcoreTowerExitMatricesToReturnChoices frame matrices) a.val r ↔
      selfcoreTowerDecodedExit frame matrices q a r := by
  constructor
  · rintro ⟨arc,first,second,selected⟩
    have same : arc.val.1=q := first.symm.trans a.property
    change selfcoreTowerDecodedExit frame matrices arc.val.1 ⟨a.val,first⟩ arc.val.2 at selected
    cases same
    exact second ▸ selected
  · intro selected
    let arc : SelfcoreTowerArc outer := ⟨(q,r),selfcore_tower_decoded_exit_native_arc_supported frame matrices q a r selected⟩
    exact ⟨arc,a.property,rfl,selected⟩

theorem selfcore_tower_matrix_choices_return_eligibility_derived
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (q : Q) (a : SelfcoreTowerCell label q) :
    (∃ r,selfcoreTowerReturnOutgoing (selfcoreTowerExitMatricesToReturnChoices frame matrices) a.val r) ↔
      (frame.returns q).graph.val (some a) none := by
  have moved : (∃ r,selfcoreTowerReturnOutgoing (selfcoreTowerExitMatricesToReturnChoices frame matrices) a.val r) ↔
      ∃ r,selfcoreTowerDecodedExit frame matrices q a r :=
    exists_congr (fun r => selfcore_tower_matrix_choices_outgoing_cell_exact frame matrices q a r)
  exact moved.trans (selfcore_tower_decoded_exit_exact_return_row_eligibility frame matrices q a)

noncomputable def selfcoreTowerExitRowListing {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q} (vertices : FiniteListing V)
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (q : Q) : FiniteListing (SelfcoreTowerExitRow frame q) :=
  subtypeListing (subtypeListing vertices (fun a => label a=q)) (fun a => (frame.returns q).graph.val (some a) none)

noncomputable def selfcoreTowerExitTargetListing (vertices : FiniteListing Q) (outer : Q → Q → Prop) (ret : Option Q) (q : Q) :
    FiniteListing (SelfcoreTowerExitTarget outer ret q) := subtypeListing vertices _

theorem selfcore_tower_independent_matrix_WHOLE_actual_lift_count
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q} (vertices : FiniteListing V) (targets : FiniteListing Q)
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (q : Q) :
    (finiteCardinality ⟨exitLiftEdgesListing (selfcoreTowerExitTargetListing targets outer ret q)
      (selfcoreTowerExitRowListing vertices frame q) (fun a => ¬ frame.above q a.val)⟩ : Int)=
      standaloneValidHeaderSelfcoreLift (selfcoreTowerExitTargetListing targets outer ret q).elements.length
        (subtypeListing (selfcoreTowerExitRowListing vertices frame q) (fun a => frame.above q a.val)).elements.length
        (subtypeListing (selfcoreTowerExitRowListing vertices frame q) (fun a => ¬ frame.above q a.val)).elements.length := by
  have count := tower_exit_placement_scalar_formula (selfcoreTowerExitTargetListing targets outer ret q)
    (selfcoreTowerExitRowListing vertices frame q) (fun a => frame.above q a.val)
  rw [standalone_cfg_prefix_as_range] at count
  exact count

theorem selfcore_tower_independent_above_population_native_shot_guard
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q} (vertices : FiniteListing V)
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (q : Q) :
    0<selectionSize (selfcoreTowerExitRowListing vertices frame q).elements (fun a => frame.above q a.val) ↔
      levelActualReturnShot outer ret q=true := by
  classical
  rw [selection_size_positive_iff_exists]
  change (∃ a : SelfcoreTowerExitRow frame q,frame.above q a.val) ↔ decide (∃ r,ret=some r ∧ outer q r)=true
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨a,above⟩
    exact frame.aboveSupported q a.val above
  · rintro ⟨r,returned,arc⟩
    obtain ⟨a,above⟩ := frame.returnCovered q r returned arc
    exact ⟨⟨a,frame.aboveReturn q a above⟩,above⟩

theorem selfcore_tower_matrix_decoded_cell_roundtrip
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (q : Q) (row : SelfcoreTowerExitRow frame q) (target : SelfcoreTowerExitTarget outer ret q) :
    selfcoreTowerDecodedExit frame matrices q row.val target.val ↔ (matrices q).val row target := by
  constructor
  · rintro (⟨returned,_⟩ | ⟨other,same,otherTarget,targetSame,edge⟩)
    · exact False.elim (target.property.2 returned)
    · have equalRow : other=row := Subtype.ext same
      have equalTarget : otherTarget=target := Subtype.ext targetSame
      exact equalRow ▸ equalTarget ▸ edge
  · intro edge
    exact Or.inr ⟨row,rfl,target,rfl,edge⟩

theorem selfcore_tower_matrix_assembled_physical_mark_validity_iff
    {label : V → Q} {entry : Q → V} {entryIn : ∀ q,label (entry q)=q}
    (vertices : FiniteListing V) (targets : FiniteListing Q) (root : Q) (outer : FlatStrongGraph Q root)
    (singleton : ∀ a,label a=root → a=entry root) (ret : Option Q)
    (frame : SelfcoreTowerExitFrame outer.val label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (q : Q) (different : q≠root) (m : SelfcoreTowerCell label q) :
    T1T2Collapse (singleEntryInflationRelation (selfcoreTowerReturnChoicesToInflationData vertices entryIn
      (selfcoreTowerExitMatricesToReturnChoices frame matrices))) m.val ↔
      T1T2Collapse outer.val q ∧ T1T2Collapse (frame.returns q).graph.val (some m) :=
  selfcore_tower_independent_physical_mark_validity_iff vertices entryIn root targets outer singleton
    (selfcoreTowerExitMatricesToReturnChoices frame matrices)
    (fun q a => selfcore_tower_matrix_choices_return_eligibility_derived frame matrices q a) q different m

end ReducibleFlow.Formal

