module
public import SeseSubstitutionRelations

@[expose] public section

/-! The supplied cells are recovered as the ACTUAL deleted-root SCCs.
No canonical-partition or assembly-correctness hypothesis is assumed. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

theorem sese_substitution_deleted_projection {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {h a b : V}
    (rootFiber : ∀ x, label x = label h → x = h)
    (path : Reach (deleteVertex (seseSubstitutionRelation internal label entry exit outer) h) a b) :
    Reach (deleteVertex outer (label h)) (label a) (label b) := by
  apply reach_map_skipping label ?_ path
  intro x y edge
  rcases edge.2.2 with same | crossed
  · exact Or.inl same.1
  · exact Or.inr ⟨fun equal => edge.1 (rootFiber x equal),
      fun equal => edge.2.1 (rootFiber y equal), crossed.2.2.2⟩

theorem sese_substitution_deleted_scc_iff {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {h a b : V}
    (rootFiber : ∀ x, label x = label h → x = h)
    (fibers : StrongFibers internal label) (flat : Acyclic (deleteVertex outer (label h))) :
    SameSCC (deleteVertex (seseSubstitutionRelation internal label entry exit outer) h) a b ↔ label a = label b := by
  constructor
  · intro same
    exact acyclic_same_scc_eq flat ⟨sese_substitution_deleted_projection rootFiber same.1,
      sese_substitution_deleted_projection rootFiber same.2⟩
  · intro same
    by_cases atRoot : a = h
    · have bRoot := rootFiber b (same.symm.trans (congrArg label atRoot))
      rw [atRoot, bRoot]
      exact sameSCC_refl _ h
    · have outside : label a ≠ label h := fun equal => atRoot (rootFiber a equal)
      have lift : ∀ x y, inside internal (fun w => label w = label a) x y →
          deleteVertex (seseSubstitutionRelation internal label entry exit outer) h x y := by
        intro x y edge
        exact ⟨fun equal => outside (edge.1.symm.trans (congrArg label equal)),
          fun equal => outside (edge.2.1.symm.trans (congrArg label equal)),
          Or.inl ⟨edge.1.trans edge.2.1.symm, edge.2.2⟩⟩
      refine ⟨reach_mono lift (fibers a b same), ?_⟩
      have backward := fibers b a same.symm
      have converted : Reach (inside internal (fun w => label w = label a)) b a := by
        simpa only [same] using backward
      exact reach_mono lift converted

theorem sese_substitution_deleted_block {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {h t : V}
    (rootFiber : ∀ x, label x = label h → x = h)
    (fibers : StrongFibers internal label) (flat : Acyclic (deleteVertex outer (label h)))
    (different : t ≠ h) :
    DeletedSCC (seseSubstitutionRelation internal label entry exit outer) h t =
      (fun x => label x = label t) := by
  funext x
  apply propext
  constructor
  · intro member
    exact ((sese_substitution_deleted_scc_iff rootFiber fibers flat).mp member.2).symm
  · intro member
    refine ⟨?_, (sese_substitution_deleted_scc_iff rootFiber fibers flat).mpr member.symm⟩
    intro equal
    exact different (rootFiber t (member.symm.trans (congrArg label equal)))

noncomputable def seseSubstitutionComponentLabels {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {h : V}
    (entryIn : ∀ q, label (entry q) = q)
    (rootFiber : ∀ x, label x = label h → x = h)
    (fibers : StrongFibers internal label) (flat : Acyclic (deleteVertex outer (label h))) :
    LabelIso (Component (deleteVertex (seseSubstitutionRelation internal label entry exit outer) h)) Q where
  forward := Quotient.lift label (fun _ _ same => (sese_substitution_deleted_scc_iff rootFiber fibers flat).mp same)
  backward := fun q => componentOf (deleteVertex (seseSubstitutionRelation internal label entry exit outer) h) (entry q)
  left_inverse := by
    intro component
    induction component using Quotient.inductionOn with
    | h x =>
      apply component_eq_iff.mpr
      exact (sese_substitution_deleted_scc_iff rootFiber fibers flat).mpr (entryIn (label x))
  right_inverse := entryIn

theorem sese_substitution_component_forward {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {h : V}
    (entryIn : ∀ q, label (entry q) = q)
    (rootFiber : ∀ x, label x = label h → x = h)
    (fibers : StrongFibers internal label) (flat : Acyclic (deleteVertex outer (label h))) (x : V) :
    (seseSubstitutionComponentLabels entryIn rootFiber fibers flat).forward
      (componentOf (deleteVertex (seseSubstitutionRelation internal label entry exit outer) h) x) = label x := rfl

noncomputable def seseSubstitutionSkeletonIso {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {h : V}
    (entryIn : ∀ q, label (entry q) = q) (exitIn : ∀ q, label (exit q) = q)
    (rootFiber : ∀ x, label x = label h → x = h)
    (fibers : StrongFibers internal label) (flat : Acyclic (deleteVertex outer (label h)))
    (loopless : ∀ q, ¬ outer q q) :
    GraphIso (rootSkeleton (seseSubstitutionRelation internal label entry exit outer) h) outer where
  forward := (seseSubstitutionComponentLabels entryIn rootFiber fibers flat).forward
  backward := (seseSubstitutionComponentLabels entryIn rootFiber fibers flat).backward
  left_inverse := (seseSubstitutionComponentLabels entryIn rootFiber fibers flat).left_inverse
  right_inverse := (seseSubstitutionComponentLabels entryIn rootFiber fibers flat).right_inverse
  edge_iff := by
    let labels := seseSubstitutionComponentLabels (entry := entry) (exit := exit) entryIn rootFiber fibers flat
    intro C D
    have quotient := sese_substitution_quotient (internal := internal) entryIn exitIn loopless
    constructor
    · rintro ⟨different, a, b, first, second, edge⟩
      have fa : label a = labels.forward C := congrArg labels.forward first
      have fb : label b = labels.forward D := congrArg labels.forward second
      have crossed : label a ≠ label b := by
        intro equal
        have components : componentOf (deleteVertex (seseSubstitutionRelation internal label entry exit outer) h) a =
            componentOf (deleteVertex (seseSubstitutionRelation internal label entry exit outer) h) b :=
          component_eq_iff.mpr ((sese_substitution_deleted_scc_iff rootFiber fibers flat).mpr equal)
        exact different (first.symm.trans (components.trans second))
      have selected : quotientRelation (seseSubstitutionRelation internal label entry exit outer) label
          (labels.forward C) (labels.forward D) :=
        ⟨fun equal => crossed (fa.trans (equal.trans fb.symm)), a, b, fa, fb, edge⟩
      rw [quotient] at selected
      exact selected
    · intro edge
      have different : C ≠ D := fun same => loopless (labels.forward C) (by simpa only [same] using edge)
      have selected : quotientRelation (seseSubstitutionRelation internal label entry exit outer) label
          (labels.forward C) (labels.forward D) := by
        rw [quotient]
        exact edge
      obtain ⟨_, a, b, first, second, ab⟩ := selected
      have firstComponent : componentOf (deleteVertex (seseSubstitutionRelation internal label entry exit outer) h) a = C := by
        exact label_iso_injective labels first
      have secondComponent : componentOf (deleteVertex (seseSubstitutionRelation internal label entry exit outer) h) b = D := by
        exact label_iso_injective labels second
      exact ⟨different, a, b, firstComponent, secondComponent, ab⟩

end ReducibleFlow.Formal

