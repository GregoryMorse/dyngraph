module
public import SelfcoreNativePhysicalShooterJoin

@[expose] public section

/-! The next assignment lives on ALL actual expanded physical return rows.
Its entire histogram is derived from the BOTH row join, not supplied as a
recurrence hypothesis. Thus reduced retained assignments can recurse through
native levels with exact physical carriers and current labels. -/
namespace ReducibleFlow.Formal
universe u w z
open Classical
variable {V : Type u} {Q : Type} {R : Type w}

theorem selfcore_physical_histogram_ALL_label_transport
    {A : Type u} {B : Type w} (first : FiniteListing A) (second : FiniteListing B)
    (labels : LabelIso A B) (parts : Nat) (assignment : A → Fin parts) :
    selfcorePhysicalHistogram second parts (fun b => assignment (labels.backward b))=
      selfcorePhysicalHistogram first parts assignment := by
  unfold selfcorePhysicalHistogram
  apply congrArg (fun f => List.map f (finListing parts).elements)
  funext i
  have count := selection_size_marked_relabel first second labels
    (fun a => assignment a=i) (fun b => assignment (labels.backward b)=i)
    (fun a => by rw [labels.left_inverse])
  rw [← selection_size_listing first (fun a => assignment a=i),
    ← selection_size_listing second (fun b => assignment (labels.backward b)=i)] at count
  exact count.symm

noncomputable def selfcoreNativeNextPhysicalAssignment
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
          exact equal ▸ (rows.forward source).property) guard))
    (current : Fin (flatMarkedPhysicalMSourceKey targets outer child returned).1 → Fin d)
    (a : {a : V // selfcoreTowerMatrixAssembledRelation vertices entryIn (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard) matrices a (entry returned)}) : Fin d :=
  Sum.elim current (selfcorePhysicalReverseRetainedAssignment d assignment)
    ((selfcoreNativePhysicalShooterJoin vertices targets entryIn returned child different loopless singleton childGraph rows d assignment guard matrices).backward a)

theorem selfcore_native_next_physical_assignment_ALL_current_retained_recovery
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
          exact equal ▸ (rows.forward source).property) guard))
    (current : Fin (flatMarkedPhysicalMSourceKey targets outer child returned).1 → Fin d) :
    (∀ q,selfcoreNativeNextPhysicalAssignment vertices targets entryIn returned child different loopless singleton childGraph rows d assignment guard matrices current
      ((selfcoreNativePhysicalShooterJoin vertices targets entryIn returned child different loopless singleton childGraph rows d assignment guard matrices).forward (.inl q))=current q) ∧
    (∀ r,selfcoreNativeNextPhysicalAssignment vertices targets entryIn returned child different loopless singleton childGraph rows d assignment guard matrices current
      ((selfcoreNativePhysicalShooterJoin vertices targets entryIn returned child different loopless singleton childGraph rows d assignment guard matrices).forward (.inr r))=
        selfcorePhysicalReverseRetainedAssignment d assignment r) := by
  constructor
  · intro q
    simp only [selfcoreNativeNextPhysicalAssignment,LabelIso.left_inverse,Sum.elim_inl]
  · intro r
    simp only [selfcoreNativeNextPhysicalAssignment,LabelIso.left_inverse,Sum.elim_inr]

theorem selfcore_native_next_physical_assignment_WHOLE_actual_histogram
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
          exact equal ▸ (rows.forward source).property) guard))
    (sourceRows : FiniteListing R)
    (current : Fin (flatMarkedPhysicalMSourceKey targets outer child returned).1 → Fin d) :
    selfcorePhysicalHistogram
      (subtypeListing vertices (fun a => selfcoreTowerMatrixAssembledRelation vertices entryIn (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard) matrices a (entry returned))) d
      (selfcoreNativeNextPhysicalAssignment vertices targets entryIn returned child different loopless singleton childGraph rows d assignment guard matrices current)=
      List.zipWith (·+·)
        (selfcorePhysicalHistogram (finListing (flatMarkedPhysicalMSourceKey targets outer child returned).1) d current)
        (selfcorePhysicalHistogram sourceRows (d+1) assignment).dropLast := by
  let join := selfcoreNativePhysicalShooterJoin vertices targets entryIn returned child different loopless singleton childGraph rows d assignment guard matrices
  have transported := selfcore_physical_histogram_ALL_label_transport
    (sumListing (finListing (flatMarkedPhysicalMSourceKey targets outer child returned).1)
      (selfcorePhysicalReverseRetainedRows sourceRows d assignment))
    (subtypeListing vertices (fun a => selfcoreTowerMatrixAssembledRelation vertices entryIn (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard) matrices a (entry returned))) join d
    (Sum.elim current (selfcorePhysicalReverseRetainedAssignment d assignment))
  change selfcorePhysicalHistogram _ d (selfcoreNativeNextPhysicalAssignment vertices targets entryIn returned child different loopless singleton childGraph rows d assignment guard matrices current)=_ at transported
  rw [transported,selfcore_physical_histogram_WHOLE_current_descendant_merge,
    selfcore_physical_reverse_WHOLE_retained_carrier_histogram_exact]

end ReducibleFlow.Formal

