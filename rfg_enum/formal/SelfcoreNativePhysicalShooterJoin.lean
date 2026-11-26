module
public import SelfcorePrimitiveNativeLevelLabels

@[expose] public section

/-! Complete primitive current labels and physical retained assignments join
into the actual expanded return row. Both maps preserve physical identities;
no row is supplied by a numeric cardinality alone. -/
namespace ReducibleFlow.Formal
universe u w
open Classical
variable {V : Type u} {Q : Type} {R : Type w}

noncomputable def selfcorePhysicalRetainedShooterLabels
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q) (child : Q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) :
    LabelIso {r : R // (assignment r).val<d}
      {a : SelfcoreTowerCell label child // selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val} where
  forward := fun r => ⟨(rows.forward r.val).val,r.val,rfl,r.property⟩
  backward := fun a => ⟨rows.backward ⟨a.val,by
    obtain ⟨source,same,_⟩ := a.property
    have equal : (rows.forward source).val=a.val := Subtype.ext same
    exact equal ▸ (rows.forward source).property⟩,by
      obtain ⟨source,same,optional⟩ := a.property
      have equal : rows.forward source=(⟨a.val,by
        have equalCell : (rows.forward source).val=a.val := Subtype.ext same
        exact equalCell ▸ (rows.forward source).property⟩ : {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none}) := Subtype.ext (Subtype.ext same)
      have back := (congrArg rows.backward equal).symm.trans (rows.left_inverse source)
      exact back.symm ▸ optional⟩
  left_inverse := by
    intro r
    apply Subtype.ext
    exact rows.left_inverse r.val
  right_inverse := by
    intro a
    apply Subtype.ext
    have eligible : childGraph.graph.val (some a.val) none := by
      obtain ⟨source,same,_⟩ := a.property
      have equal : (rows.forward source).val=a.val := Subtype.ext same
      exact equal ▸ (rows.forward source).property
    exact congrArg (fun row : {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none} => row.val) (rows.right_inverse ⟨a.val,eligible⟩)

noncomputable def selfcoreNativePhysicalShooterJoin
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (returned child : Q) (different : child≠returned) (loopless : Loopless outer)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1))
    (guard : levelActualReturnShot outer (some returned) child=true ↔
      ∃ a : SelfcoreTowerCell label child,selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val)
    (matrices : SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard)) :
    LabelIso (Sum (Fin (flatMarkedPhysicalMSourceKey targets outer child returned).1)
      {r : R // (assignment r).val<d})
      {a : V // selfcoreTowerMatrixAssembledRelation vertices entryIn (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard) matrices a (entry returned)} := by
  let current := selfcorePrimitiveMCurrentShooterLabels targets outer child returned
  let retained := selfcorePhysicalRetainedShooterLabels entryIn child childGraph rows d assignment
  let physical := selfcoreNativeExpandedReturnRowLabels vertices entryIn returned child different loopless singleton childGraph
    (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment) (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard matrices
  let forward := fun (source : Sum (Fin (flatMarkedPhysicalMSourceKey targets outer child returned).1) {r : R // (assignment r).val<d}) => physical.forward (match source with
    | .inl q => .inl (current.forward q)
    | .inr r => .inr (retained.forward r))
  let backward : _ → Sum (Fin (flatMarkedPhysicalMSourceKey targets outer child returned).1) {r : R // (assignment r).val<d} := fun a => match physical.backward a with
    | .inl q => .inl (current.backward q)
    | .inr r => .inr (retained.backward r)
  refine ⟨forward,backward,?_,?_⟩
  · intro source
    cases source with
    | inl q => simp only [forward,backward,physical.left_inverse,current.left_inverse]
    | inr r => simp only [forward,backward,physical.left_inverse,retained.left_inverse]
  · intro a
    cases same : physical.backward a with
    | inl q => simpa only [forward,backward,same,current.right_inverse] using physical.right_inverse a
    | inr r => simpa only [forward,backward,same,retained.right_inverse] using physical.right_inverse a


theorem selfcore_native_physical_shooter_join_WHOLE_FULL_Q
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (returned child : Q) (different : child≠returned) (loopless : Loopless outer)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (sourceRows : FiniteListing R)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1))
    (guard : levelActualReturnShot outer (some returned) child=true ↔
      ∃ a : SelfcoreTowerCell label child,selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val)
    (matrices : SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard)) :
    graphInDegree vertices (selfcoreTowerMatrixAssembledRelation vertices entryIn (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard) matrices) (entry returned)=
      (flatMarkedPhysicalMSourceKey targets outer child returned).1+
        (selfcorePhysicalReverseRetainedRows sourceRows d assignment).elements.length := by
  let join := selfcoreNativePhysicalShooterJoin vertices targets entryIn returned child different loopless singleton childGraph rows d assignment guard matrices
  let sources := sumListing (finListing (flatMarkedPhysicalMSourceKey targets outer child returned).1)
    (selfcorePhysicalReverseRetainedRows sourceRows d assignment)
  let physical := subtypeListing vertices (fun a => selfcoreTowerMatrixAssembledRelation vertices entryIn
    (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard) matrices a (entry returned))
  have count := bijection_listing_length sources physical join.forward join.backward join.left_inverse join.right_inverse
  have full := selection_size_listing vertices (fun a => selfcoreTowerMatrixAssembledRelation vertices entryIn
    (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard) matrices a (entry returned))
  change physical.elements.length=graphInDegree vertices _ (entry returned) at full
  rw [← full,← count]
  simp only [sources,sumListing,List.length_append,List.length_map,fin_listing_length]

theorem selfcore_native_physical_shooter_join_ALL_physical_coordinates
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (returned child : Q) (different : child≠returned) (loopless : Loopless outer)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1))
    (guard : levelActualReturnShot outer (some returned) child=true ↔
      ∃ a : SelfcoreTowerCell label child,selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val)
    (matrices : SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard)) :
    (∀ q,((selfcoreNativePhysicalShooterJoin vertices targets entryIn returned child different loopless singleton childGraph rows d assignment guard matrices).forward (.inl q)).val=
      entry ((selfcorePrimitiveMCurrentShooterLabels targets outer child returned).forward q).val) ∧
    (∀ r,((selfcoreNativePhysicalShooterJoin vertices targets entryIn returned child different loopless singleton childGraph rows d assignment guard matrices).forward (.inr r)).val=
      (rows.forward r.val).val.val) := by
  exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem selfcore_native_physical_shooter_join_WHOLE_actual_histogram_prefix
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (returned child : Q) (different : child≠returned) (loopless : Loopless outer)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (sourceRows : FiniteListing R)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1))
    (guard : levelActualReturnShot outer (some returned) child=true ↔
      ∃ a : SelfcoreTowerCell label child,selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val)
    (matrices : SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard)) :
    graphInDegree vertices (selfcoreTowerMatrixAssembledRelation vertices entryIn (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard) matrices) (entry returned)=
      (flatMarkedPhysicalMSourceKey targets outer child returned).1+
        (selfcorePhysicalHistogram sourceRows (d+1) assignment).dropLast.sum := by
  rw [selfcore_native_physical_shooter_join_WHOLE_FULL_Q vertices targets entryIn returned child different loopless singleton childGraph sourceRows rows d assignment guard matrices]
  have retained := selection_size_listing sourceRows (fun r => (assignment r).val<d)
  have prefixCount := (selfcore_physical_histogram_prefix_last_populations sourceRows d assignment).1
  exact congrArg (fun n => (flatMarkedPhysicalMSourceKey targets outer child returned).1+n) (retained.trans prefixCount.symm)

end ReducibleFlow.Formal

