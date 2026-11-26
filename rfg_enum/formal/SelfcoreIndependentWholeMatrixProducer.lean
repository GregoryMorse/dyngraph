module
public import SelfcoreNativeRecursiveShooterLabels

@[expose] public section

/-! A genuine child matrix determines ALL matrices of a one-child level.
Singleton sibling matrices are constructed and uniquely recovered using native
Strong and the physical return flags, not supplied as independent choices. -/
namespace ReducibleFlow.Formal
universe u v
open Classical
variable {V : Type u} {Q : Type v}

noncomputable def selfcoreIndependentWholeMatrices
    (vertices : FiniteListing V) {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) (child : Q)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop)
    (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none)
    (guard : levelActualReturnShot outer ret child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val)
    (strong : Strong outer) (first second : Q) (different : first≠second)
    (childMatrix : ExitLiftEdges (SelfcoreTowerExitTarget outer ret child)
      (SelfcoreTowerExitRow (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard) child)
      (fun a => ¬ (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard).above child a.val)) :
    SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard) := by
  let frame := selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard
  intro q
  by_cases same : q=child
  · subst q; exact childMatrix
  · refine ⟨(fun _ _ => True),?_,?_⟩
    · intro target
      refine ⟨⟨⟨entry q,entryIn q⟩,?_⟩,trivial⟩
      change (selfcoreIndependentOneChildReturns vertices entryIn child singleton childGraph q).graph.val _ none
      simp only [selfcoreIndependentOneChildReturns,dite_eq_right same]
      trivial
    · intro row mandatory
      have outside : ∃ r,r≠q := by
        by_cases point : first=q
        · exact ⟨second,fun equal => different (point.trans equal.symm)⟩
        · exact ⟨first,point⟩
      obtain ⟨point,pointOutside⟩ := outside
      obtain ⟨a,member,b,_outside,edge⟩ := strong_region_has_exit
        (S := fun a => a=q) (t := q) (h := point) strong rfl pointOutside
      have arc : outer q b := member ▸ edge
      have nonreturn : ret≠some b := by
        intro returned
        apply mandatory
        change (if q=child then above row.val.val else ∃ r,ret=some r ∧ outer q r)
        rw [ite_eq_right same]
        exact ⟨b,returned,arc⟩
      exact ⟨⟨b,arc,nonreturn⟩,trivial⟩

theorem selfcore_independent_WHOLE_matrix_producer_actual_child_exact
    (vertices : FiniteListing V) {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) (child : Q)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop)
    (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none)
    (guard : levelActualReturnShot outer ret child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val)
    (strong : Strong outer) (first second : Q) (different : first≠second)
    (childMatrix : ExitLiftEdges (SelfcoreTowerExitTarget outer ret child)
      (SelfcoreTowerExitRow (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard) child)
      (fun a => ¬ (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard).above child a.val)) :
    selfcoreIndependentWholeMatrices vertices entryIn ret child singleton childGraph above eligible guard strong first second different childMatrix child=childMatrix := by
  simp only [selfcoreIndependentWholeMatrices,dite_eq_left rfl]

theorem selfcore_independent_WHOLE_matrices_ALL_singleton_cells_forced
    (vertices : FiniteListing V) {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) (child : Q)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop)
    (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none)
    (guard : levelActualReturnShot outer ret child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val)
    (matrices : SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard))
    (q : Q) (notChild : q≠child) (row : SelfcoreTowerExitRow (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard) q)
    (target : SelfcoreTowerExitTarget outer ret q) : (matrices q).val row target := by
  obtain ⟨source,edge⟩ := (matrices q).property.1 target
  have same : source=row := Subtype.ext (Subtype.ext
    ((singleton q notChild source.val.val source.val.property).trans
      (singleton q notChild row.val.val row.val.property).symm))
  exact same ▸ edge

theorem selfcore_independent_WHOLE_matrix_producer_ALL_cells_roundtrip
    (vertices : FiniteListing V) {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) (child : Q)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop)
    (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none)
    (guard : levelActualReturnShot outer ret child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val)
    (strong : Strong outer) (first second : Q) (different : first≠second)
    (matrices : SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard)) :
    selfcoreIndependentWholeMatrices vertices entryIn ret child singleton childGraph above eligible guard strong first second different (matrices child)=matrices := by
  funext q
  by_cases same : q=child
  · subst q
    exact selfcore_independent_WHOLE_matrix_producer_actual_child_exact vertices entryIn ret child singleton childGraph above eligible guard strong first second different (matrices child)
  · apply Subtype.ext
    funext row target
    apply propext
    constructor
    · intro _
      exact selfcore_independent_WHOLE_matrices_ALL_singleton_cells_forced vertices entryIn ret child singleton childGraph above eligible guard matrices q same row target
    · intro _
      simp only [selfcoreIndependentWholeMatrices,dite_eq_right same]

noncomputable def selfcoreIndependentWholeMatrixLabels
    (vertices : FiniteListing V) {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) (child : Q)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop)
    (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none)
    (guard : levelActualReturnShot outer ret child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val)
    (strong : Strong outer) (first second : Q) (different : first≠second)
 :
    LabelIso (ExitLiftEdges (SelfcoreTowerExitTarget outer ret child)
      (SelfcoreTowerExitRow (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard) child)
      (fun a => ¬ (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard).above child a.val)) (SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard)) where
  forward := selfcoreIndependentWholeMatrices vertices entryIn ret child singleton childGraph above eligible guard strong first second different
  backward := fun matrices => matrices child
  left_inverse := selfcore_independent_WHOLE_matrix_producer_actual_child_exact vertices entryIn ret child singleton childGraph above eligible guard strong first second different
  right_inverse := selfcore_independent_WHOLE_matrix_producer_ALL_cells_roundtrip vertices entryIn ret child singleton childGraph above eligible guard strong first second different

end ReducibleFlow.Formal

