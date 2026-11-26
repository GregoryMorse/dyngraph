module
public import SelfcoreIndependentWholeMatrixProducer

@[expose] public section

/-! The literal physical incidence choice produces the WHOLE native level,
including its actual recursive return graph. No whole matrix family or
source-correctness predicate is supplied to this constructor. -/
namespace ReducibleFlow.Formal
universe u w
open Classical
variable {V : Type u} {Q : Type} {R : Type w}

noncomputable def selfcoreCountedNativeLevelMatrixLabels
    {label : V → Q} {entry : Q → V} (root returned child : Q) (seeds : Q → Prop)
    (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (_different : child≠returned)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (sourceRows : FiniteListing R)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets outer.val child returned).1,
        bitValue (levelActualReturnShot outer.val (some returned) child)],
        (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2)::previous)
      (selectionSize sourceRows.elements (fun a => (assignment a).val<d))=true)
 :
    LabelIso (ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) R
      (fun a => ¬ (assignment a).val<d)) (SelfcoreTowerExitMatrices (selfcorePhysicalBranchNativeFrame vertices entryIn (some returned) child singleton childGraph
      sourceRows rows d assignment previous
      (flatMarkedPhysicalMSourceKey targets outer.val child returned).1
      (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2 accepted)) := by
  let frame := (selfcorePhysicalBranchNativeFrame vertices entryIn (some returned) child singleton childGraph
      sourceRows rows d assignment previous
      (flatMarkedPhysicalMSourceKey targets outer.val child returned).1
      (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2 accepted)
  let above := selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment
  have flags : ∀ a : SelfcoreTowerCell label child,frame.above child a ↔ above a.val := by
    intro a
    simp only [frame,selfcorePhysicalBranchNativeFrame,selfcoreIndependentOneChildFrame,ite_true,above]
  have eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none := by
    intro a retained
    obtain ⟨source,same,_⟩ := retained
    have equal : (rows.forward source).val=a := Subtype.ext same
    exact equal ▸ (rows.forward source).property
  have guard : levelActualReturnShot outer.val (some returned) child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val := by
    constructor
    · intro shot
      obtain ⟨r,same,arc⟩ := of_decide_eq_true shot
      obtain ⟨a,covered⟩ := frame.returnCovered child r same arc
      exact ⟨a,(flags a).mp covered⟩
    · rintro ⟨a,retained⟩
      exact decide_eq_true (frame.aboveSupported child a ((flags a).mpr retained))
  let childLabels := selfcorePhysicalBranchNativeMatrixLabels entryIn (some returned) child childGraph rows
    (selfcorePrimitiveMOutgoingTargetLabels targets outer.val child returned) d assignment
  let wholeLabels := selfcoreIndependentWholeMatrixLabels vertices entryIn (some returned) child singleton childGraph above eligible guard
    outer.property.strong root returned (outer.property.properReturn returned rfl).1
  have aligned : LabelIso
      (ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) R
        (fun a => ¬ (assignment a).val<d))
      (ExitLiftEdges (SelfcoreTowerExitTarget outer.val (some returned) child)
        (SelfcoreTowerExitRow (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph above eligible guard) child)
        (fun a => ¬ (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph above eligible guard).above child a.val)) := by
    have recovered := selfcore_independent_one_child_frame_child_graph_and_shots_exact vertices entryIn
      (some returned) child singleton childGraph above eligible guard
    let base := selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph above eligible guard
    have transported : LabelIso
        (ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) R (fun a => ¬ (assignment a).val<d))
        (ExitLiftEdges (SelfcoreTowerExitTarget outer.val (some returned) child)
          {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none}
          (fun a => ¬ base.above child a.val)) := by
      simpa only [base,recovered.2,above] using childLabels
    exact Eq.mpr (congrArg (fun graph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩ =>
      LabelIso (ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) R (fun a => ¬ (assignment a).val<d))
        (ExitLiftEdges (SelfcoreTowerExitTarget outer.val (some returned) child)
          {a : SelfcoreTowerCell label child // graph.graph.val (some a) none}
          (fun a => ¬ base.above child a.val))) recovered.1) transported

  refine ⟨fun matrix => wholeLabels.forward (aligned.forward matrix),
    fun matrices => aligned.backward (wholeLabels.backward matrices),?_,?_⟩
  · intro matrix
    exact (congrArg aligned.backward (wholeLabels.left_inverse (aligned.forward matrix))).trans (aligned.left_inverse matrix)
  · intro matrices
    exact (congrArg wholeLabels.forward (aligned.right_inverse (wholeLabels.backward matrices))).trans (wholeLabels.right_inverse matrices)


noncomputable def selfcoreCountedNativeLevelReturnGraph
    {label : V → Q} {entry : Q → V} (root returned child : Q) (seeds : Q → Prop)
    (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (different : child≠returned)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (sourceRows : FiniteListing R)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets outer.val child returned).1,
        bitValue (levelActualReturnShot outer.val (some returned) child)],
        (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2)::previous)
      (selectionSize sourceRows.elements (fun a => (assignment a).val<d))=true)
    (matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) R
      (fun a => ¬ (assignment a).val<d)) :
    SelfcoreTowerReturnGraph {a : V // a≠entry returned}
      (selfcoreNativeExpandedReturnBodyRoot entryIn root returned seeds outer) :=
  selfcoreNativeExpandedReturnGraph vertices entryIn root returned seeds outer (selfcoreTowerReturnChoicesToInflationData vertices entryIn
      (selfcoreTowerExitMatricesToReturnChoices (selfcorePhysicalBranchNativeFrame vertices entryIn (some returned) child singleton childGraph
      sourceRows rows d assignment previous
      (flatMarkedPhysicalMSourceKey targets outer.val child returned).1
      (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2 accepted)
        ((selfcoreCountedNativeLevelMatrixLabels root returned child seeds outer vertices targets entryIn different singleton childGraph sourceRows rows d assignment previous accepted).forward matrix)))
    (singleton returned (Ne.symm different))

theorem selfcore_counted_native_level_WHOLE_matrix_BOTH_roundtrips
    {label : V → Q} {entry : Q → V} (root returned child : Q) (seeds : Q → Prop)
    (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (different : child≠returned)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (sourceRows : FiniteListing R)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets outer.val child returned).1,
        bitValue (levelActualReturnShot outer.val (some returned) child)],
        (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2)::previous)
      (selectionSize sourceRows.elements (fun a => (assignment a).val<d))=true)
 :
    (∀ matrix,(selfcoreCountedNativeLevelMatrixLabels root returned child seeds outer vertices targets entryIn different singleton childGraph sourceRows rows d assignment previous accepted).backward
      ((selfcoreCountedNativeLevelMatrixLabels root returned child seeds outer vertices targets entryIn different singleton childGraph sourceRows rows d assignment previous accepted).forward matrix)=matrix) ∧
    (∀ matrices,(selfcoreCountedNativeLevelMatrixLabels root returned child seeds outer vertices targets entryIn different singleton childGraph sourceRows rows d assignment previous accepted).forward
      ((selfcoreCountedNativeLevelMatrixLabels root returned child seeds outer vertices targets entryIn different singleton childGraph sourceRows rows d assignment previous accepted).backward matrices)=matrices) :=
  ⟨(selfcoreCountedNativeLevelMatrixLabels root returned child seeds outer vertices targets entryIn different singleton childGraph sourceRows rows d assignment previous accepted).left_inverse,
    (selfcoreCountedNativeLevelMatrixLabels root returned child seeds outer vertices targets entryIn different singleton childGraph sourceRows rows d assignment previous accepted).right_inverse⟩

end ReducibleFlow.Formal

