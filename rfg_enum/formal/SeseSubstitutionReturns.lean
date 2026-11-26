module
public import SeseSubstitutionComponents

@[expose] public section

/-! The independently specified SESE return augmentation is the literal
return graph of the reconstructed canonical SCC, including its exit arc. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

theorem sese_substitution_induced {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} (q : Q) :
    inducedRelation (seseSubstitutionRelation internal label entry exit outer) (fun x => label x = q) =
      inducedRelation internal (fun x => label x = q) := by
  funext a b
  apply propext
  exact sese_substitution_internal (a.property.trans b.property.symm)

theorem sese_substitution_entry {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} (q : Q) :
    ∀ a b, label a ≠ q → label b = q →
      seseSubstitutionRelation internal label entry exit outer a b → b = entry q := by
  intro a b outside member edge
  have different : label a ≠ label b := fun equal => outside (equal.trans member)
  exact ((sese_substitution_crossing different).mp edge).2.1.trans (congrArg entry member)

theorem sese_substitution_exit_source {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {h : V}
    (entryIn : ∀ q, label (entry q) = q) (exitIn : ∀ q, label (exit q) = q)
    (fibers : StrongFibers internal label) (strong : Strong outer) (loopless : ∀ q, ¬ outer q q)
    (q : Q) (different : q ≠ label h) :
    ExitSource (seseSubstitutionRelation internal label entry exit outer) (fun x => label x = q) (exit q) ∧
      ∀ a, ExitSource (seseSubstitutionRelation internal label entry exit outer) (fun x => label x = q) a → a = exit q := by
  have unique : ∀ a, ExitSource (seseSubstitutionRelation internal label entry exit outer) (fun x => label x = q) a → a = exit q := by
    rintro a ⟨member, b, outside, edge⟩
    have crossed := (sese_substitution_crossing (fun equal => outside (equal.symm.trans member))).mp edge
    exact crossed.1.trans (congrArg exit member)
  obtain ⟨a, source⟩ := strong_region_has_exit (S := fun x => label x = q) (h := h)
    (sese_substitution_strong entryIn exitIn fibers strong loopless) (entryIn q) (Ne.symm different)
  have same := unique a source
  exact ⟨same ▸ source, unique⟩

theorem sese_substitution_return_relation {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {h : V}
    (entryIn : ∀ q, label (entry q) = q) (exitIn : ∀ q, label (exit q) = q)
    (fibers : StrongFibers internal label) (strong : Strong outer) (loopless : ∀ q, ¬ outer q q)
    (q : Q) (different : q ≠ label h) :
    returnRelation (seseSubstitutionRelation internal label entry exit outer) (fun x => label x = q) ⟨entry q, entryIn q⟩ =
      attachReturn (inducedRelation internal (fun x => label x = q)) ⟨exit q, exitIn q⟩ ⟨entry q, entryIn q⟩ := by
  obtain ⟨source, unique⟩ := sese_substitution_exit_source entryIn exitIn fibers strong loopless q different
  funext a b
  apply propext
  cases a with
  | none => cases b <;> exact Iff.rfl
  | some a =>
    cases b with
    | some b => exact sese_substitution_internal (a.property.trans b.property.symm)
    | none =>
      constructor
      · intro edge
        exact Subtype.ext (unique a.val ⟨a.property, edge⟩)
      · intro equal
        have same : a.val = exit q := congrArg Subtype.val equal
        change ∃ w, label w ≠ q ∧ seseSubstitutionRelation internal label entry exit outer a.val w
        rw [same]
        exact source.2

theorem sese_substitution_return_certificates {internal : V → V → Prop} {label : V → Q}
    {entry exit : Q → V} {outer : Q → Q → Prop} {h : V}
    (entryIn : ∀ q, label (entry q) = q) (exitIn : ∀ q, label (exit q) = q)
    (rootFiber : ∀ x, label x = label h → x = h)
    (fibers : StrongFibers internal label) (strong : Strong outer) (loopless : ∀ q, ¬ outer q q)
    (flat : Acyclic (deleteVertex outer (label h)))
    (blocks : ∀ q, q ≠ label h → ∀ root,
      T1T2Collapse (attachReturn (inducedRelation internal (fun x => label x = q))
        ⟨exit q, exitIn q⟩ ⟨entry q, entryIn q⟩) root) :
    RootReturnCertificates (seseSubstitutionRelation internal label entry exit outer) h := by
  intro t different
  have notRoot : label t ≠ label h := fun equal => different (rootFiber t equal)
  have blockEq := sese_substitution_deleted_block (entry := entry) (exit := exit) rootFiber fibers flat different
  rw [blockEq]
  refine ⟨⟨entry (label t), entryIn (label t)⟩, sese_substitution_entry (label t), ?_⟩
  rw [sese_substitution_return_relation entryIn exitIn fibers strong loopless (label t) notRoot]
  exact blocks (label t) notRoot

end ReducibleFlow.Formal

