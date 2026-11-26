module
public import SelfcoreNativeExpandedReturnRows

@[expose] public section

/-! Physical reverse branches decode to native child exit matrices through
actual shooter/target labels. Optionality is derived from the assignment,
with the source shot guard supplying the independent frame coverage. -/
namespace ReducibleFlow.Formal
universe u v w z
variable {V : Type u} {Q : Type v} {R : Type w} {T : Type z}
open Classical

noncomputable def selfcorePhysicalBranchAbove {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (child : Q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) (a : V) : Prop :=
  ∃ source,(rows.forward source).val.val=a ∧ (assignment source).val<d

public theorem aboveRow {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q) (child : Q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1))
    (row : {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none}) :
    selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment row.val.val ↔ (assignment (rows.backward row)).val<d := by
  constructor
  · rintro ⟨source,same,optional⟩
    have equal : rows.forward source=row := Subtype.ext (Subtype.ext same)
    have back := (congrArg rows.backward equal).symm.trans (rows.left_inverse source)
    exact back.symm ▸ optional
  · intro optional
    exact ⟨rows.backward row,congrArg (fun a => a.val.val) (rows.right_inverse row),optional⟩

public theorem aboveEligible {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q) (child : Q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) (a : SelfcoreTowerCell label child)
    (above : selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val) : childGraph.graph.val (some a) none := by
  obtain ⟨source,same,_⟩ := above
  have equal : (rows.forward source).val=a := Subtype.ext same
  exact equal ▸ (rows.forward source).property

public theorem literalGuard (previous : List (List Nat × Nat)) (q t a : Nat) (g : Bool) :
    standaloneValidHeaderSelfcoreReverseGuard (([q,bitValue g],t)::previous) a=true ↔ (g=true ↔ 0<a) := by
  cases g <;> simp [standaloneValidHeaderSelfcoreReverseGuard,standaloneValidHeaderSelfcoreContextPreviousShot,bitValue] <;> omega

noncomputable def selfcorePhysicalBranchNativeFrame
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) (child : Q)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (sourceRows : FiniteListing R)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) (previous : List (List Nat × Nat)) (q t : Nat)
    (accepted : standaloneValidHeaderSelfcoreReverseGuard (([q,bitValue (levelActualReturnShot outer ret child)],t)::previous)
      (selectionSize sourceRows.elements (fun a => (assignment a).val<d))=true) :
    SelfcoreTowerExitFrame outer label entry entryIn ret := by
  apply selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph
    (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
    (aboveEligible entryIn child childGraph rows d assignment)
  have guarded := (literalGuard previous q t _ (levelActualReturnShot outer ret child)).mp accepted
  have positive := selection_size_positive_iff_exists sourceRows (fun a => (assignment a).val<d)
  refine guarded.trans (positive.trans ?_)
  constructor
  · rintro ⟨source,optional⟩
    exact ⟨(rows.forward source).val,source,rfl,optional⟩
  · rintro ⟨a,source,_same,optional⟩
    exact ⟨source,optional⟩

noncomputable def selfcorePhysicalBranchNativeMatrixLabels
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) (child : Q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (targets : LabelIso T (SelfcoreTowerExitTarget outer ret child))
    (d : Nat) (assignment : R → Fin (d+1)) :
    LabelIso (ExitLiftEdges T R (fun a => ¬ (assignment a).val<d))
      (ExitLiftEdges (SelfcoreTowerExitTarget outer ret child)
        {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none}
        (fun a => ¬ selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val.val)) where
  forward := fun matrix => ⟨(fun row target => matrix.val (rows.backward row) (targets.backward target)),(by
    intro target
    obtain ⟨row,edge⟩ := matrix.property.1 (targets.backward target)
    exact ⟨rows.forward row,by simpa only [rows.left_inverse] using edge⟩),(by
    intro row mandatory
    have required : ¬ (assignment (rows.backward row)).val<d := fun optional => mandatory
      ((aboveRow entryIn child childGraph rows d assignment row).mpr optional)
    obtain ⟨target,edge⟩ := matrix.property.2 (rows.backward row) required
    exact ⟨targets.forward target,by simpa only [targets.left_inverse] using edge⟩)⟩
  backward := fun matrix => ⟨(fun row target => matrix.val (rows.forward row) (targets.forward target)),(by
    intro target
    obtain ⟨row,edge⟩ := matrix.property.1 (targets.forward target)
    exact ⟨rows.backward row,by simpa only [rows.right_inverse] using edge⟩),(by
    intro row mandatory
    have required : ¬ selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment (rows.forward row).val.val := by
      intro optional
      have hit := (aboveRow entryIn child childGraph rows d assignment (rows.forward row)).mp optional
      rw [rows.left_inverse] at hit
      exact mandatory hit
    obtain ⟨target,edge⟩ := matrix.property.2 (rows.forward row) required
    exact ⟨targets.backward target,by simpa only [targets.right_inverse] using edge⟩)⟩
  left_inverse := by
    intro matrix
    apply Subtype.ext
    funext row target
    simp only [rows.left_inverse,targets.left_inverse]
  right_inverse := by
    intro matrix
    apply Subtype.ext
    funext row target
    simp only [rows.right_inverse,targets.right_inverse]

theorem selfcore_physical_branch_native_matrix_ALL_cells_exact
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) (child : Q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (targets : LabelIso T (SelfcoreTowerExitTarget outer ret child))
    (d : Nat) (assignment : R → Fin (d+1)) (matrix : ExitLiftEdges T R (fun a => ¬ (assignment a).val<d))
    (source : R) (target : T) :
    ((selfcorePhysicalBranchNativeMatrixLabels entryIn ret child childGraph rows targets d assignment).forward matrix).val
      (rows.forward source) (targets.forward target)=matrix.val source target := by
  simp only [selfcorePhysicalBranchNativeMatrixLabels,rows.left_inverse,targets.left_inverse]

theorem selfcore_physical_branch_actual_guard_frame_ALL_source_flags_exact
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) (child : Q)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (sourceRows : FiniteListing R)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) (previous : List (List Nat × Nat)) (q t : Nat)
    (accepted : standaloneValidHeaderSelfcoreReverseGuard (([q,bitValue (levelActualReturnShot outer ret child)],t)::previous)
      (selectionSize sourceRows.elements (fun a => (assignment a).val<d))=true) (source : R) :
    (selfcorePhysicalBranchNativeFrame vertices entryIn ret child singleton childGraph sourceRows rows d assignment previous q t accepted).above
      child (rows.forward source).val ↔ (assignment source).val<d := by
  simp only [selfcorePhysicalBranchNativeFrame,selfcoreIndependentOneChildFrame,ite_true]
  have flags := aboveRow entryIn child childGraph rows d assignment (rows.forward source)
  rw [rows.left_inverse] at flags
  exact flags

end ReducibleFlow.Formal

