module
public import PhysicalCoreFamilyPresentation

@[expose] public section

/-! Recover surviving labels and owner coordinates from the actual
assembled marked graph. Needed for the inverse whole-family map. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem physical_core_presentation_state_eq {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) :
    presentation.frame.inflated presentation.cells =
      originalMarkedStrongState vertices h marks (physicalCorePresentationGraph presentation) := by
  have roots : presentation.frame.entry presentation.core.state.header = h := by
    rw [presentation.entryEq]
    rfl
  have markEq : (fun a => presentation.core.state.marks (presentation.frame.label a)) = marks :=
    funext (fun a => propext (physical_core_presentation_marks_iff presentation a))
  unfold CanonicalCoreInflationFrame.inflated originalMarkedStrongState
  rw [MarkedStrongState.mk.injEq]
  exact ⟨rfl, heq_of_eq presentation.verticesEq, HEq.rfl, heq_of_eq roots, heq_of_eq markEq⟩

theorem physical_core_presentation_visible_iff {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) (a : V) :
    CanonicalCoreVisible (originalMarkedStrongState vertices h marks (physicalCorePresentationGraph presentation)) a ↔
      presentation.core.survivors a := by
  let inflated := presentation.frame.inflated presentation.cells
  have transfer : ∀ (first second : MarkedStrongState.{u}), first = second →
      HEq (CanonicalCoreVisible first) (CanonicalCoreVisible second) := by
    intro first second same
    cases same
    rfl
  have predicateEq : CanonicalCoreVisible inflated =
      CanonicalCoreVisible (originalMarkedStrongState vertices h marks (physicalCorePresentationGraph presentation)) :=
    eq_of_heq (transfer _ _ (physical_core_presentation_state_eq presentation))
  rw [← predicateEq]
  constructor
  · intro visible
    have recovered := inflation_canonical_core_physical_entry presentation.frame presentation.cells a
    change canonicalCoreRepresentative inflated a = presentation.frame.entry (presentation.frame.label a) at recovered
    have fixed := canonical_core_representative_fixes_visible inflated a visible
    rw [fixed, presentation.entryEq] at recovered
    exact recovered.symm ▸ (presentation.frame.label a).property
  · intro member
    let q : {a // presentation.core.survivors a} := ⟨a, member⟩
    have visible := inflation_frame_entry_visible presentation.frame presentation.cells q
    rw [presentation.entryEq] at visible
    exact visible

theorem physical_core_presentation_owner_recovered {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) (a : V) :
    canonicalCoreRepresentative
      (originalMarkedStrongState vertices h marks (physicalCorePresentationGraph presentation)) a =
      (presentation.frame.label a).val := by
  have transfer : ∀ (first second : MarkedStrongState.{u}), first = second →
      HEq (canonicalCoreRepresentative first) (canonicalCoreRepresentative second) := by
    intro first second same
    cases same
    rfl
  have representativeEq : canonicalCoreRepresentative (presentation.frame.inflated presentation.cells) =
      canonicalCoreRepresentative
        (originalMarkedStrongState vertices h marks (physicalCorePresentationGraph presentation)) :=
    eq_of_heq (transfer _ _ (physical_core_presentation_state_eq presentation))
  have recovered := inflation_canonical_core_physical_entry presentation.frame presentation.cells a
  change canonicalCoreRepresentative (presentation.frame.inflated presentation.cells) a =
    presentation.frame.entry (presentation.frame.label a) at recovered
  rw [representativeEq, presentation.entryEq] at recovered
  exact recovered

/-- Two independent presentations of the SAME original graph have the
same surviving physical labels and same owner value on EVERY vertex. -/
theorem physical_core_presentation_survivors_owner_unique
    {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (first second : PhysicalCoreFamilyPresentation vertices h marks)
    (same : physicalCorePresentationGraph first = physicalCorePresentationGraph second) :
    first.core.survivors = second.core.survivors ∧
      ∀ a, (first.frame.label a).val = (second.frame.label a).val := by
  constructor
  · funext a
    apply propext
    have firstIff := physical_core_presentation_visible_iff first a
    rw [same] at firstIff
    exact firstIff.symm.trans (physical_core_presentation_visible_iff second a)
  · intro a
    have recovered := physical_core_presentation_owner_recovered first a
    rw [same] at recovered
    exact recovered.symm.trans (physical_core_presentation_owner_recovered second a)

end ReducibleFlow.Formal

