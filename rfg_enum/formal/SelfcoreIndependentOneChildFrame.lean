module
public import SelfcoreNativePhysicalReturnExpansion

@[expose] public section

/-! The native one-child shot guard constructs the entire independent frame.
Other cells are literal physical singletons with canonical two-cycle returns;
no original graph or supplied return-coverage proof indexes this constructor. -/
namespace ReducibleFlow.Formal
universe u v
variable {V : Type u} {Q : Type v}
open Classical

public def singletonReturnRelation {C : Type u} (point : C) : Option C → Option C → Prop
  | none,none => False
  | none,some a => a=point
  | some _,none => True
  | some _,some _ => False

public noncomputable def singletonReturn (vertices : FiniteListing V)
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (q : Q) (singleton : ∀ a,label a=q → a=entry q) :
    SelfcoreTowerReturnGraph (SelfcoreTowerCell label q) ⟨entry q,entryIn q⟩ := by
  let point : SelfcoreTowerCell label q := ⟨entry q,entryIn q⟩
  let relation := singletonReturnRelation point
  let native := subtypeListing vertices (fun a => label a=q)
  have one : ∀ a : SelfcoreTowerCell label q,a=point := fun a => Subtype.ext (singleton a.val a.property)
  have strong : Strong relation := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none => exact .refl
      | some b => exact reach_edge (one b)
    | some a =>
      cases b with
      | none => exact reach_edge trivial
      | some b => exact reach_trans (reach_edge (show relation (some a) none from trivial)) (reach_edge (one b))
  have noLoops : Loopless relation := by intro a; cases a <;> exact id
  have flat : Acyclic (deleteVertex relation (some point)) := by
    intro a b edge _path
    cases a with
    | none =>
      cases b with
      | none => exact edge.2.2
      | some b => exact edge.2.1 (congrArg some edge.2.2)
    | some a => exact edge.1 (congrArg some (one a))
  have valid := flat_root_reducible (optionListing native).elements (optionListing native).complete (strong (some point)) flat
  refine ⟨⟨relation,strong,noLoops,valid⟩,?_,?_⟩
  · intro a b; exact (one b).symm ▸ (one a) ▸ Reach.refl
  · intro a; exact Iff.rfl

noncomputable def selfcoreIndependentOneChildReturns (vertices : FiniteListing V)
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (child : Q) (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (q : Q) : SelfcoreTowerReturnGraph (SelfcoreTowerCell label q) ⟨entry q,entryIn q⟩ := by
  by_cases same : q=child
  · subst q; exact childGraph
  · exact singletonReturn vertices entryIn q (singleton q same)

noncomputable def selfcoreIndependentOneChildFrame (vertices : FiniteListing V)
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (ret : Option Q) (child : Q) (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop)
    (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none)
    (shotGuard : levelActualReturnShot outer ret child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val) :
    SelfcoreTowerExitFrame outer label entry entryIn ret where
  returns := selfcoreIndependentOneChildReturns vertices entryIn child singleton childGraph
  above := fun q a => if q=child then above a.val else ∃ r,ret=some r ∧ outer q r
  aboveReturn := by
    intro q a shot
    by_cases same : q=child
    · subst q
      simp only [ite_true] at shot
      simpa [selfcoreIndependentOneChildReturns] using eligible a shot
    · change (selfcoreIndependentOneChildReturns vertices entryIn child singleton childGraph q).graph.val (some a) none
      simp only [selfcoreIndependentOneChildReturns,dite_eq_right same,singletonReturn,singletonReturnRelation]
  aboveSupported := by
    intro q a shot
    by_cases same : q=child
    · subst q
      simp only [ite_true] at shot
      have guarded := shotGuard.mpr ⟨a,shot⟩
      change decide (∃ r,ret=some r ∧ outer child r)=true at guarded
      exact of_decide_eq_true guarded
    · simpa only [ite_eq_right same] using shot
  returnCovered := by
    intro q r returned arc
    by_cases same : q=child
    · subst q
      have guarded : levelActualReturnShot outer ret child=true := by
        change decide (∃ r,ret=some r ∧ outer child r)=true
        exact decide_eq_true ⟨r,returned,arc⟩
      obtain ⟨a,shot⟩ := shotGuard.mp guarded
      exact ⟨a,by simpa only [ite_true] using shot⟩
    · exact ⟨⟨entry q,entryIn q⟩,by simpa only [ite_eq_right same] using (show ∃ r,ret=some r ∧ outer q r from ⟨r,returned,arc⟩)⟩

theorem selfcore_independent_one_child_frame_child_graph_and_shots_exact
    (vertices : FiniteListing V) {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) (child : Q)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop)
    (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none)
    (shotGuard : levelActualReturnShot outer ret child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val) :
    (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible shotGuard).returns child=childGraph ∧
    ∀ a : SelfcoreTowerCell label child,
      (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible shotGuard).above child a ↔ above a.val := by
  constructor
  · simp [selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns]
  · intro a
    change (if child=child then above a.val else _) ↔ above a.val
    simp only [ite_true]

theorem selfcore_actual_reverse_shot_guard_iff_independent_frame_coverage
    (vertices : FiniteListing V) {outer : Q → Q → Prop} {label : V → Q}
    (ret : Option Q) (child : Q) (above : V → Prop) (q t : Nat)
    (rest : List (List Nat × Nat)) :
    standaloneValidHeaderSelfcoreReverseGuard
      (([q,bitValue (levelActualReturnShot outer ret child)],t)::rest)
      (selectionSize (subtypeListing vertices (fun a => label a=child)).elements (fun a => above a.val))=true ↔
      (levelActualReturnShot outer ret child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val) := by
  have positive := selection_size_positive_iff_exists (subtypeListing vertices (fun a => label a=child)) (fun a => above a.val)
  by_cases shot : levelActualReturnShot outer ret child=true
  · simp [standaloneValidHeaderSelfcoreReverseGuard,standaloneValidHeaderSelfcoreContextPreviousShot,shot,bitValue,positive]
  · have noShot : levelActualReturnShot outer ret child=false := by
      cases found : levelActualReturnShot outer ret child <;> simp_all
    simp [standaloneValidHeaderSelfcoreReverseGuard,standaloneValidHeaderSelfcoreContextPreviousShot,noShot,bitValue,positive]

noncomputable def selfcoreIndependentOneChildFrameFromActualGuard (vertices : FiniteListing V)
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (ret : Option Q) (child : Q) (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop)
    (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none)
    (q t : Nat) (rest : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([q,bitValue (levelActualReturnShot outer ret child)],t)::rest)
      (selectionSize (subtypeListing vertices (fun a => label a=child)).elements (fun a => above a.val))=true) :
    SelfcoreTowerExitFrame outer label entry entryIn ret :=
  selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible
    ((selfcore_actual_reverse_shot_guard_iff_independent_frame_coverage vertices ret child above q t rest).mp accepted)

end ReducibleFlow.Formal

