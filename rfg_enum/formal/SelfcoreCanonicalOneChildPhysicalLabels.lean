module
public import SelfcoreOriginalMLiteralFrameInstantiation

@[expose] public section

/-! Canonical one-child physical coordinates are extracted from original
labels and singleton fibers; no graph/code existence witness indexes them. -/
namespace ReducibleFlow.Formal
open Classical
section
variable {V Q : Type} (label : V → Q) (entry : Q → V)
    (entryIn : ∀ q,label (entry q)=q) (child : Q)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)

noncomputable def selfcoreCanonicalOneChildPhysicalLabels :
    LabelIso V (SelfcoreNativeOneChildCarrier Q child {a : V // label a=child}) where
  forward := fun a => if same : label a=child then .inr ⟨a,same⟩ else .inl ⟨label a,same⟩
  backward := fun a => match a with | .inl q => entry q.val | .inr a => a.val
  left_inverse := by
    intro a
    by_cases same : label a=child
    · simp only [dite_eq_left same]
    · simp only [dite_eq_right same]
      exact (singleton (label a) same a rfl).symm
  right_inverse := by
    intro a
    cases a with
    | inl q =>
      have different : label (entry q.val)≠child := fun same => q.property ((entryIn q.val).symm.trans same)
      simp only [dite_eq_right different]
      exact congrArg Sum.inl (Subtype.ext (entryIn q.val))
    | inr a =>
      simp only [dite_eq_left a.property]


theorem selfcore_canonical_one_child_physical_ALL_original_labels_exact (a : V) :
  selfcoreNativeOneChildLabel child
    ((selfcoreCanonicalOneChildPhysicalLabels label entry entryIn child singleton).forward a)=label a := by
  by_cases same : label a=child
  · simp only [selfcoreCanonicalOneChildPhysicalLabels,dite_eq_left same,selfcoreNativeOneChildLabel]
    exact same.symm
  · simp only [selfcoreCanonicalOneChildPhysicalLabels,dite_eq_right same,selfcoreNativeOneChildLabel]


theorem selfcore_canonical_one_child_physical_ALL_original_entries_exact (q : Q) :
  (selfcoreCanonicalOneChildPhysicalLabels label entry entryIn child singleton).forward (entry q)=
    selfcoreNativeOneChildEntry child (⟨entry child,entryIn child⟩ : {a : V // label a=child}) q := by
  by_cases same : q=child
  · subst q
    simp [selfcoreCanonicalOneChildPhysicalLabels,selfcoreNativeOneChildEntry,entryIn child]
  · have different : label (entry q)≠child := fun equal => same ((entryIn q).symm.trans equal)
    simp only [selfcoreCanonicalOneChildPhysicalLabels,dite_eq_right different,
      selfcoreNativeOneChildEntry,dite_eq_right same]
    exact congrArg Sum.inl (Subtype.ext (entryIn q))

noncomputable def selfcoreCanonicalOneChildPhysicalRelation (E : V → V → Prop) :
    SelfcoreNativeOneChildCarrier Q child {a : V // label a=child} →
      SelfcoreNativeOneChildCarrier Q child {a : V // label a=child} → Prop :=
  fun a b => E ((selfcoreCanonicalOneChildPhysicalLabels label entry entryIn child singleton).backward a)
    ((selfcoreCanonicalOneChildPhysicalLabels label entry entryIn child singleton).backward b)

noncomputable def selfcoreCanonicalOneChildPhysicalGraphIso (E : V → V → Prop) :
    GraphIso E (selfcoreCanonicalOneChildPhysicalRelation label entry entryIn child singleton E) where
  forward := (selfcoreCanonicalOneChildPhysicalLabels label entry entryIn child singleton).forward
  backward := (selfcoreCanonicalOneChildPhysicalLabels label entry entryIn child singleton).backward
  left_inverse := (selfcoreCanonicalOneChildPhysicalLabels label entry entryIn child singleton).left_inverse
  right_inverse := (selfcoreCanonicalOneChildPhysicalLabels label entry entryIn child singleton).right_inverse
  edge_iff := by
    intro a b
    change E a b ↔ E _ _
    rw [LabelIso.left_inverse,LabelIso.left_inverse]


theorem selfcore_canonical_one_child_physical_return_relation_ALL_original_cells
    (E : V → V → Prop) (a b : Option {a : V // label a=child}) :
  returnRelation
    (selfcoreCanonicalOneChildPhysicalRelation label entry entryIn child singleton E)
    (fun a => selfcoreNativeOneChildLabel child a=child)
    ⟨selfcoreNativeOneChildEntry child (⟨entry child,entryIn child⟩ : {a : V // label a=child}) child,
      selfcore_native_one_child_ALL_entries_exact child _ child⟩
    (Option.map (selfcoreNativeOneChildCellLabels child).forward a)
    (Option.map (selfcoreNativeOneChildCellLabels child).forward b) ↔
  returnRelation E (fun a => label a=child) ⟨entry child,entryIn child⟩ a b := by
  cases a with
  | none =>
    cases b with
    | none => exact Iff.rfl
    | some b =>
      change ((selfcoreNativeOneChildCellLabels child).forward b)=_ ↔ b=⟨entry child,entryIn child⟩
      have root : (selfcoreNativeOneChildCellLabels child).forward ⟨entry child,entryIn child⟩=
          (⟨selfcoreNativeOneChildEntry child (⟨entry child,entryIn child⟩ : {a : V // label a=child}) child,
            selfcore_native_one_child_ALL_entries_exact child _ child⟩ :
              SelfcoreTowerCell (selfcoreNativeOneChildLabel child) child) := by
        apply Subtype.ext
        simp [selfcoreNativeOneChildCellLabels,selfcoreNativeOneChildEntry]
      rw [← root]
      exact ⟨fun same => label_iso_injective (selfcoreNativeOneChildCellLabels child) same,congrArg _⟩
  | some a =>
    cases b with
    | some b => exact Iff.rfl
    | none =>
      change (∃ b,selfcoreNativeOneChildLabel child b≠child ∧
        selfcoreCanonicalOneChildPhysicalRelation label entry entryIn child singleton E (.inr a) b) ↔
          ∃ b,label b≠child ∧ E a.val b
      constructor
      · rintro ⟨b,outside,edge⟩
        refine ⟨(selfcoreCanonicalOneChildPhysicalLabels label entry entryIn child singleton).backward b,?_,edge⟩
        have preserved := selfcore_canonical_one_child_physical_ALL_original_labels_exact label entry entryIn child singleton
          ((selfcoreCanonicalOneChildPhysicalLabels label entry entryIn child singleton).backward b)
        rw [LabelIso.right_inverse] at preserved
        exact preserved ▸ outside
      · rintro ⟨b,outside,edge⟩
        refine ⟨(selfcoreCanonicalOneChildPhysicalLabels label entry entryIn child singleton).forward b,?_,?_⟩
        · rw [selfcore_canonical_one_child_physical_ALL_original_labels_exact]
          exact outside
        · change E a.val ((selfcoreCanonicalOneChildPhysicalLabels label entry entryIn child singleton).backward
            ((selfcoreCanonicalOneChildPhysicalLabels label entry entryIn child singleton).forward b))
          rw [LabelIso.left_inverse]
          exact edge

noncomputable def selfcoreCanonicalOneChildOriginalGraphTransport {outer : Q → Q → Prop}
    (graph : SingleEntryInflationGraph outer label entry) :
  SingleEntryInflationGraph outer (selfcoreNativeOneChildLabel child)
    (selfcoreNativeOneChildEntry child (⟨entry child,entryIn child⟩ : {a : V // label a=child})) := by
  let labels := selfcoreCanonicalOneChildPhysicalLabels label entry entryIn child singleton
  let E := selfcoreCanonicalOneChildPhysicalRelation label entry entryIn child singleton graph.val
  have forwardLabel := selfcore_canonical_one_child_physical_ALL_original_labels_exact label entry entryIn child singleton
  have forwardEntry := selfcore_canonical_one_child_physical_ALL_original_entries_exact label entry entryIn child singleton
  have backwardLabel : ∀ a,label (labels.backward a)=selfcoreNativeOneChildLabel child a := by
    intro a
    have moved := forwardLabel (labels.backward a)
    rw [labels.right_inverse] at moved
    exact moved.symm
  refine ⟨E,?_,?_,?_,?_,?_⟩
  · intro a
    exact graph.property.1 (labels.backward a)
  · intro a b same
    have oldSame : label (labels.backward a)=label (labels.backward b) :=
      (backwardLabel a).trans (same.trans (backwardLabel b).symm)
    have path := graph.property.2.1 (labels.backward a) (labels.backward b) oldSame
    have moved := reach_map (F := inside E (fun z => selfcoreNativeOneChildLabel child z=selfcoreNativeOneChildLabel child a))
      labels.forward (fun x y (edge : inside graph.val (fun z => label z=label (labels.backward a)) x y) => by
      change selfcoreNativeOneChildLabel child (labels.forward x)=selfcoreNativeOneChildLabel child a ∧
        selfcoreNativeOneChildLabel child (labels.forward y)=selfcoreNativeOneChildLabel child a ∧
        E (labels.forward x) (labels.forward y)
      refine ⟨(forwardLabel x).trans (edge.1.trans (backwardLabel a)),
        (forwardLabel y).trans (edge.2.1.trans (backwardLabel a)),?_⟩
      change graph.val (labels.backward (labels.forward x)) (labels.backward (labels.forward y))
      rw [labels.left_inverse,labels.left_inverse]
      exact edge.2.2) path
    simpa only [labels.right_inverse] using moved
  · intro q
    let iso : GraphIso (inside graph.val (fun a => label a=q))
        (inside E (fun a => selfcoreNativeOneChildLabel child a=q)) := {
      forward := labels.forward
      backward := labels.backward
      left_inverse := labels.left_inverse
      right_inverse := labels.right_inverse
      edge_iff := by
        intro a b
        change (label a=q ∧ label b=q ∧ graph.val a b) ↔
          (selfcoreNativeOneChildLabel child (labels.forward a)=q ∧
            selfcoreNativeOneChildLabel child (labels.forward b)=q ∧
              graph.val (labels.backward (labels.forward a)) (labels.backward (labels.forward b)))
        rw [forwardLabel a,forwardLabel b,labels.left_inverse,labels.left_inverse] }
    have hu := iso_hu iso (graph.property.2.2.1 q)
    change HUreducible (inside E (fun a => selfcoreNativeOneChildLabel child a=q)) (labels.forward (entry q)) at hu
    rw [forwardEntry q] at hu
    exact hu
  · intro a b edge different
    have oldDifferent : label (labels.backward a)≠label (labels.backward b) := by
      rw [backwardLabel a,backwardLabel b]
      exact different
    have original := graph.property.2.2.2.1 (labels.backward a) (labels.backward b) edge oldDifferent
    have recovered := congrArg labels.forward original
    rw [labels.right_inverse,forwardEntry,backwardLabel] at recovered
    exact recovered
  · funext q r
    apply propext
    rw [← graph.property.2.2.2.2]
    constructor
    · rintro ⟨different,a,b,first,second,edge⟩
      exact ⟨different,labels.backward a,labels.backward b,(backwardLabel a).trans first,
        (backwardLabel b).trans second,edge⟩
    · rintro ⟨different,a,b,first,second,edge⟩
      refine ⟨different,labels.forward a,labels.forward b,(forwardLabel a).trans first,
        (forwardLabel b).trans second,?_⟩
      change graph.val (labels.backward (labels.forward a)) (labels.backward (labels.forward b))
      rw [labels.left_inverse,labels.left_inverse]
      exact edge

end
end ReducibleFlow.Formal

