module
public import RootSeseCells
public import ReturnLeafEncoding

@[expose] public section

/-! Literal substitution of independently supplied internal graphs into
an outer graph. Every crossing arc uses the source exit and target entry. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

def seseSubstitutionRelation (internal : V → V → Prop) (label : V → Q)
    (entry exit : Q → V) (outer : Q → Q → Prop) (a b : V) : Prop :=
  (label a = label b ∧ internal a b) ∨
    (label a ≠ label b ∧ a = exit (label a) ∧ b = entry (label b) ∧ outer (label a) (label b))

theorem sese_substitution_internal {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {a b : V} (same : label a = label b) :
    seseSubstitutionRelation internal label entry exit outer a b ↔ internal a b := by
  constructor
  · rintro (old | crossed)
    · exact old.2
    · exact False.elim (crossed.1 same)
  · exact fun edge => Or.inl ⟨same, edge⟩

theorem sese_substitution_crossing {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {a b : V} (different : label a ≠ label b) :
    seseSubstitutionRelation internal label entry exit outer a b ↔
      a = exit (label a) ∧ b = entry (label b) ∧ outer (label a) (label b) := by
  constructor
  · rintro (old | crossed)
    · exact False.elim (different old.1)
    · exact crossed.2
  · exact fun edge => Or.inr ⟨different, edge⟩

theorem sese_substitution_quotient {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop}
    (entryIn : ∀ q, label (entry q) = q) (exitIn : ∀ q, label (exit q) = q)
    (loopless : ∀ q, ¬ outer q q) :
    quotientRelation (seseSubstitutionRelation internal label entry exit outer) label = outer := by
  funext q r
  apply propext
  constructor
  · rintro ⟨different, a, b, first, second, edge⟩
    have crossed := (sese_substitution_crossing (fun same => different (first.symm.trans (same.trans second)))).mp edge
    simpa only [first, second] using crossed.2.2
  · intro edge
    have different : q ≠ r := fun same => loopless q (same.symm ▸ edge)
    refine ⟨different, exit q, entry r, exitIn q, entryIn r, Or.inr ?_⟩
    rw [exitIn q, entryIn r]
    exact ⟨different, rfl, rfl, edge⟩

theorem sese_substitution_fibers {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} (fibers : StrongFibers internal label) :
    StrongFibers (seseSubstitutionRelation internal label entry exit outer) label := by
  intro a b same
  apply reach_mono (h := fibers a b same)
  intro x y edge
  exact ⟨edge.1, edge.2.1, Or.inl ⟨edge.1.trans edge.2.1.symm, edge.2.2⟩⟩

theorem sese_substitution_strong {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop}
    (entryIn : ∀ q, label (entry q) = q) (exitIn : ∀ q, label (exit q) = q)
    (fibers : StrongFibers internal label) (strong : Strong outer) (loopless : ∀ q, ¬ outer q q) :
    Strong (seseSubstitutionRelation internal label entry exit outer) := by
  intro a b
  have projected : Reach (quotientRelation (seseSubstitutionRelation internal label entry exit outer) label)
      (label a) (label b) := by
    rw [sese_substitution_quotient entryIn exitIn loopless]
    exact strong _ _
  have path := quotient_reach_lift_inside (C := fun _ => True)
    (sese_substitution_fibers fibers) True.intro
    (reach_mono (fun _ _ edge => ⟨True.intro, True.intro, edge⟩) projected)
  exact reach_mono (fun _ _ edge => edge.2.2) path

theorem sese_substitution_loopless {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} (loopless : ∀ x, ¬ internal x x) :
    ∀ x, ¬ seseSubstitutionRelation internal label entry exit outer x x := by
  intro x edge
  exact loopless x ((sese_substitution_internal rfl).mp edge)

theorem sese_interface_reconstruction {E : V → V → Prop} {label : V → Q}
    (ports : SeseInterface E label) :
    seseSubstitutionRelation E label ports.entry ports.exit (quotientRelation E label) = E := by
  funext a b
  apply propext
  constructor
  · rintro (old | ⟨different, source, target, _, x, y, first, second, edge⟩)
    · exact old.2
    · have sourceSame := (ports.exits x y (fun same => different (first.symm.trans (same.trans second))) edge).trans
        (congrArg ports.exit first)
      have targetSame := (ports.enters x y (fun same => different (first.symm.trans (same.trans second))) edge).trans
        (congrArg ports.entry second)
      simpa only [sourceSame, targetSame, ← source, ← target] using edge
  · intro edge
    by_cases same : label a = label b
    · exact Or.inl ⟨same, edge⟩
    · exact Or.inr ⟨same, ports.exits a b same edge, ports.enters a b same edge,
        same, a, b, rfl, rfl, edge⟩

theorem everywhere_root_sese_reconstruction {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) :
    seseSubstitutionRelation E (componentOf (deleteVertex E h))
      (rootSeseInterface h vertices complete strong everywhere).entry
      (rootSeseInterface h vertices complete strong everywhere).exit (rootSkeleton E h) = E :=
  sese_interface_reconstruction (rootSeseInterface h vertices complete strong everywhere)

end ReducibleFlow.Formal

