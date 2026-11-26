module
public import SelfcoreIndependentHierarchyRecovery

@[expose] public section

/-! Independent counted one-child physical carrier. The recursive body is
inserted into the child cell, every other native vertex is singleton, and its
genuine return graph is transported with both complete physical label maps. -/
namespace ReducibleFlow.Formal
open Classical

abbrev SelfcoreNativeOneChildCarrier (Q : Type) (child : Q) (C : Type) :=
  Sum {q : Q // q≠child} C

def selfcoreNativeOneChildLabel {Q C : Type} (child : Q) : SelfcoreNativeOneChildCarrier Q child C → Q
  | .inl q => q.val
  | .inr _ => child

noncomputable def selfcoreNativeOneChildEntry {Q C : Type} (child : Q) (point : C)
    (q : Q) : SelfcoreNativeOneChildCarrier Q child C :=
  if same : q=child then .inr point else .inl ⟨q,same⟩

theorem selfcore_native_one_child_ALL_entries_exact {Q C : Type} (child : Q) (point : C) :
    ∀ q,selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child point q)=q := by
  intro q
  by_cases same : q=child
  · subst q; simp [selfcoreNativeOneChildEntry,selfcoreNativeOneChildLabel]
  · simp only [selfcoreNativeOneChildEntry,dite_eq_right same,selfcoreNativeOneChildLabel]

noncomputable def selfcoreNativeOneChildCellLabels {Q C : Type} (child : Q) :
    LabelIso C (SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child) where
  forward := fun a => ⟨.inr a,rfl⟩
  backward := fun a => match same : a.val with
    | .inl q => False.elim (q.property (by have member := a.property; rw [same] at member; exact member))
    | .inr body => body
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨a,member⟩
    cases a with
    | inl q => exact False.elim (q.property member)
    | inr body => rfl

theorem selfcore_native_one_child_ALL_other_cells_are_singletons {Q C : Type} (child : Q) (point : C)
    (q : Q) (notChild : q≠child) (a : SelfcoreNativeOneChildCarrier Q child C)
    (member : selfcoreNativeOneChildLabel child a=q) : a=selfcoreNativeOneChildEntry child point q := by
  cases a with
  | inl native =>
    change native.val=q at member
    simp only [selfcoreNativeOneChildEntry,dite_eq_right notChild]
    exact congrArg Sum.inl (Subtype.ext member)
  | inr body => exact False.elim (notChild member.symm)

noncomputable def selfcoreNativeOneChildReturnGraph {Q C : Type} (child : Q) (point : C)
    (vertices : FiniteListing C) (returned : SelfcoreTowerReturnGraph C point) :
    SelfcoreTowerReturnGraph (SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child)
      ⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩ := by
  let labels := selfcoreNativeOneChildCellLabels (C := C) child
  let E := fun a b => returned.graph.val (Option.map labels.backward a) (Option.map labels.backward b)
  have optionLeft : ∀ a,Option.map labels.backward (Option.map labels.forward a)=a := by
    intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
  have optionRight : ∀ a,Option.map labels.forward (Option.map labels.backward a)=a := by
    intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
  let iso : GraphIso returned.graph.val E := {
    forward := Option.map labels.forward
    backward := Option.map labels.backward
    left_inverse := optionLeft
    right_inverse := optionRight
    edge_iff := fun a b => by simp only [E,optionLeft] }
  let native : FiniteListing (SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child) := {
    elements := vertices.elements.map labels.forward
    nodup := vertices.nodup.map labels.forward (fun _ _ different same => different (label_iso_injective labels same))
    complete := fun a => List.mem_map.mpr ⟨labels.backward a,vertices.complete _,labels.right_inverse a⟩ }
  have strong := graph_iso_strong iso returned.graph.property.1
  let root := (⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩ :
    SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child)
  have rootSame : labels.forward point=root := by
    apply Subtype.ext
    simp [labels,root,selfcoreNativeOneChildCellLabels,selfcoreNativeOneChildEntry]
  have valid : T1T2Collapse E (some root) := by
    have hu := iso_hu iso (collapse_hu returned.graph.property.2.2)
    have image : iso.forward (some point)=some root := congrArg some rootSame
    rw [image] at hu
    exact (finite_collapse_iff_hu (optionListing native).elements (optionListing native).complete
      (strong (some root))).mpr hu
  refine ⟨⟨E,strong,?_,valid⟩,?_,?_⟩
  · intro a; exact returned.graph.property.2.1 _
  · intro a b
    have path := returned.bodyStrong (labels.backward a) (labels.backward b)
    have moved : Reach (fun a b => E (some a) (some b)) (labels.forward (labels.backward a)) (labels.forward (labels.backward b)) := reach_map labels.forward (fun x y edge => by
      change returned.graph.val (some (labels.backward (labels.forward x))) (some (labels.backward (labels.forward y)))
      simpa only [labels.left_inverse] using edge) path
    simpa only [labels.right_inverse] using moved
  · intro a
    change returned.graph.val none (some (labels.backward a)) ↔ a=root
    rw [returned.returnRow]
    constructor
    · intro same
      exact ((labels.right_inverse a).symm.trans (congrArg labels.forward same)).trans rootSame
    · intro same
      have equal := same.trans rootSame.symm
      exact (congrArg labels.backward equal).trans (labels.left_inverse point)

noncomputable def selfcoreNativeOneChildShooterLabels {Q C : Type} (child : Q) (point : C)
    (vertices : FiniteListing C) (returned : SelfcoreTowerReturnGraph C point) :
    LabelIso {a : C // returned.graph.val (some a) none}
      {a : SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child //
        (selfcoreNativeOneChildReturnGraph child point vertices returned).graph.val (some a) none} := by
  let labels := selfcoreNativeOneChildCellLabels (C := C) child
  apply markedSubtypeLabels labels (fun a => returned.graph.val (some a) none)
    (fun a => (selfcoreNativeOneChildReturnGraph child point vertices returned).graph.val (some a) none)
  intro a
  change returned.graph.val (some (labels.backward (labels.forward a))) none ↔ returned.graph.val (some a) none
  rw [labels.left_inverse]

theorem selfcore_native_one_child_WHOLE_return_graph_body_and_shooters_exact
    {Q C : Type} (child : Q) (point : C) (vertices : FiniteListing C)
    (returned : SelfcoreTowerReturnGraph C point) :
    (∀ a b,(selfcoreNativeOneChildReturnGraph child point vertices returned).graph.val
      (some ((selfcoreNativeOneChildCellLabels child).forward a))
      (some ((selfcoreNativeOneChildCellLabels child).forward b)) ↔ returned.graph.val (some a) (some b)) ∧
    (∀ a,(selfcoreNativeOneChildReturnGraph child point vertices returned).graph.val
      (some ((selfcoreNativeOneChildCellLabels child).forward a)) none ↔ returned.graph.val (some a) none) := by
  constructor
  · intro a b
    change returned.graph.val
      (some ((selfcoreNativeOneChildCellLabels child).backward ((selfcoreNativeOneChildCellLabels child).forward a)))
      (some ((selfcoreNativeOneChildCellLabels child).backward ((selfcoreNativeOneChildCellLabels child).forward b))) ↔ _
    rw [LabelIso.left_inverse,LabelIso.left_inverse]
  · intro a
    change returned.graph.val
      (some ((selfcoreNativeOneChildCellLabels child).backward ((selfcoreNativeOneChildCellLabels child).forward a))) none ↔ _
    rw [LabelIso.left_inverse]

end ReducibleFlow.Formal

