module
public import SelfcoreNativeNextPhysicalAssignment

@[expose] public section

/-! Physical expansion rows are genuine rows of the next native return graph,
whose Strong/bodyStrong/root validity are derived by the return constructor.
This closes the carrier transition needed for recursive native chain assembly. -/
namespace ReducibleFlow.Formal
universe u w
open Classical
variable {V : Type u} {Q : Type} {R : Type w}

noncomputable def selfcoreExpandedNativeReturnShooterLabels
    (vertices : FiniteListing V) {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (root returned : Q) (seeds : Q → Prop)
    (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (data : SingleEntryInflationData outer.val label entry)
    (singleton : ∀ a,label a=returned → a=entry returned) :
    LabelIso {a : V // singleEntryInflationRelation data a (entry returned)}
      {a : {a : V // a≠entry returned} //
        (selfcoreNativeExpandedReturnGraph vertices entryIn root returned seeds outer data singleton).graph.val (some a) none} where
  forward := fun a => ⟨⟨a.val,fun same => by
    have edge := a.property
    change singleEntryInflationRelation data a.val (entry returned) at edge
    rw [same] at edge
    exact single_entry_inflation_loopless data (entry returned) edge⟩,a.property⟩
  backward := fun a => ⟨a.val.val,a.property⟩
  left_inverse := by intro a; apply Subtype.ext; rfl
  right_inverse := by intro a; apply Subtype.ext; apply Subtype.ext; rfl

theorem selfcore_expanded_native_return_shooters_ALL_physical_coordinates
    (vertices : FiniteListing V) {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (root returned : Q) (seeds : Q → Prop)
    (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (data : SingleEntryInflationData outer.val label entry)
    (singleton : ∀ a,label a=returned → a=entry returned) :
    (∀ a,((selfcoreExpandedNativeReturnShooterLabels vertices entryIn root returned seeds outer data singleton).forward a).val.val=a.val) ∧
    (∀ a,((selfcoreExpandedNativeReturnShooterLabels vertices entryIn root returned seeds outer data singleton).backward a).val=a.val.val) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

noncomputable def selfcoreNativeRecursiveShooterLabels
    {label : V → Q} {entry : Q → V} (root returned child : Q) (seeds : Q → Prop)
    (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (different : child≠returned)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1))
    (guard : levelActualReturnShot outer.val (some returned) child=true ↔
      ∃ a : SelfcoreTowerCell label child,selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val)
    (matrices : SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard)) :
    LabelIso (Sum (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).1)
      {r : R // (assignment r).val<d})
      {a : {a : V // a≠entry returned} // (selfcoreNativeExpandedReturnGraph vertices entryIn root returned seeds outer (selfcoreTowerReturnChoicesToInflationData vertices entryIn
      (selfcoreTowerExitMatricesToReturnChoices (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard) matrices))
      (singleton returned (Ne.symm different))).graph.val (some a) none} := by
  let physical := selfcoreNativePhysicalShooterJoin vertices targets entryIn returned child different outer.property.loopless singleton childGraph rows d assignment guard matrices
  let native := selfcoreExpandedNativeReturnShooterLabels vertices entryIn root returned seeds outer (selfcoreTowerReturnChoicesToInflationData vertices entryIn
      (selfcoreTowerExitMatricesToReturnChoices (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard) matrices))
    (singleton returned (Ne.symm different))
  refine ⟨fun a => native.forward (physical.forward a),fun a => physical.backward (native.backward a),?_,?_⟩
  · intro a; exact (congrArg physical.backward (native.left_inverse (physical.forward a))).trans (physical.left_inverse a)
  · intro a; exact (congrArg native.forward (physical.right_inverse (native.backward a))).trans (native.right_inverse a)

theorem selfcore_native_recursive_shooter_labels_ALL_current_retained_coordinates
    {label : V → Q} {entry : Q → V} (root returned child : Q) (seeds : Q → Prop)
    (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (different : child≠returned)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1))
    (guard : levelActualReturnShot outer.val (some returned) child=true ↔
      ∃ a : SelfcoreTowerCell label child,selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val)
    (matrices : SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard)) :
    (∀ q,((selfcoreNativeRecursiveShooterLabels root returned child seeds outer vertices targets entryIn different singleton childGraph rows d assignment guard matrices).forward (.inl q)).val.val=
      entry ((selfcorePrimitiveMCurrentShooterLabels targets outer.val child returned).forward q).val) ∧
    (∀ r,((selfcoreNativeRecursiveShooterLabels root returned child seeds outer vertices targets entryIn different singleton childGraph rows d assignment guard matrices).forward (.inr r)).val.val=
      (rows.forward r.val).val.val) := by
  exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem selfcore_native_recursive_shooters_WHOLE_actual_assignment_histogram
    {label : V → Q} {entry : Q → V} (root returned child : Q) (seeds : Q → Prop)
    (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (different : child≠returned)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1))
    (guard : levelActualReturnShot outer.val (some returned) child=true ↔
      ∃ a : SelfcoreTowerCell label child,selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val)
    (matrices : SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard))
    (sourceRows : FiniteListing R)
    (current : Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).1 → Fin d) :
    selfcorePhysicalHistogram
      (subtypeListing (subtypeListing vertices (fun a => a≠entry returned))
        (fun a => (selfcoreNativeExpandedReturnGraph vertices entryIn root returned seeds outer (selfcoreTowerReturnChoicesToInflationData vertices entryIn
      (selfcoreTowerExitMatricesToReturnChoices (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard) matrices))
      (singleton returned (Ne.symm different))).graph.val (some a) none)) d
      (fun a => Sum.elim current (selfcorePhysicalReverseRetainedAssignment d assignment)
        ((selfcoreNativeRecursiveShooterLabels root returned child seeds outer vertices targets entryIn different singleton childGraph rows d assignment guard matrices).backward a))=
      List.zipWith (·+·)
        (selfcorePhysicalHistogram (finListing (flatMarkedPhysicalMSourceKey targets outer.val child returned).1) d current)
        (selfcorePhysicalHistogram sourceRows (d+1) assignment).dropLast := by
  let labels := selfcoreNativeRecursiveShooterLabels root returned child seeds outer vertices targets entryIn different singleton childGraph rows d assignment guard matrices
  have count := selfcore_physical_histogram_ALL_label_transport
    (sumListing (finListing (flatMarkedPhysicalMSourceKey targets outer.val child returned).1)
      (selfcorePhysicalReverseRetainedRows sourceRows d assignment))
    (subtypeListing (subtypeListing vertices (fun a => a≠entry returned))
      (fun a => (selfcoreNativeExpandedReturnGraph vertices entryIn root returned seeds outer (selfcoreTowerReturnChoicesToInflationData vertices entryIn
      (selfcoreTowerExitMatricesToReturnChoices (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard) matrices))
      (singleton returned (Ne.symm different))).graph.val (some a) none)) labels d
    (Sum.elim current (selfcorePhysicalReverseRetainedAssignment d assignment))
  exact count.trans (by rw [selfcore_physical_histogram_WHOLE_current_descendant_merge,
    selfcore_physical_reverse_WHOLE_retained_carrier_histogram_exact])

end ReducibleFlow.Formal

