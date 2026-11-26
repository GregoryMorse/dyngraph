module
public import CanonicalCoreHierarchyBackward

@[expose] public section

/-! Independent literal data for strong single-entry graph inflation.
Internal graphs are pointed strong/HU constituents. Every existing core
arc gets a nonempty subset of its source fiber, and all targets are the
physical entry. No correctness of the assembled graph is a data field. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

structure SingleEntryInflationData (outer : Q → Q → Prop) (label : V → Q)
    (entry : Q → V) where
  internal : V → V → Prop
  internal_supported : ∀ a b, internal a b → label a = label b
  internal_loopless : ∀ a, ¬ internal a a
  internal_strong : StrongFibers internal label
  internal_hu : ∀ q, HUreducible (inside internal (fun a => label a = q)) (entry q)
  outgoing : V → Q → Prop
  outgoing_supported : ∀ a q, outgoing a q → outer (label a) q
  outgoing_covered : ∀ q r, outer q r → ∃ a, label a = q ∧ outgoing a r

def singleEntryInflationRelation {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (data : SingleEntryInflationData outer label entry) (a b : V) : Prop :=
  data.internal a b ∨
    (label a ≠ label b ∧ b = entry (label b) ∧ data.outgoing a (label b))

theorem single_entry_inflation_internal_iff {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry)
    (a b : V) :
    (singleEntryInflationRelation data a b ∧ label a = label b) ↔ data.internal a b := by
  constructor
  · rintro ⟨old | crossed, same⟩
    · exact old
    · exact False.elim (crossed.1 same)
  · intro edge
    exact ⟨Or.inl edge, data.internal_supported a b edge⟩

theorem single_entry_inflation_outgoing_iff {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry)
    (entryIn : ∀ q, label (entry q) = q) (loopless : ∀ q, ¬ outer q q)
    (a : V) (q : Q) :
    (singleEntryInflationRelation data a (entry q) ∧ label a ≠ q) ↔ data.outgoing a q := by
  constructor
  · rintro ⟨old | crossed, different⟩
    · exact False.elim (different ((data.internal_supported a (entry q) old).trans (entryIn q)))
    · simpa only [entryIn q] using crossed.2.2
  · intro outgoing
    have different : label a ≠ q := fun eq => loopless q (eq ▸ data.outgoing_supported a q outgoing)
    refine ⟨Or.inr ⟨?_, ?_, ?_⟩, different⟩
    · exact fun same => different (same.trans (entryIn q))
    · rw [entryIn q]
    · simpa only [entryIn q] using outgoing

theorem single_entry_inflation_common_entry {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry)
    (a b : V) (different : label a ≠ label b) (edge : singleEntryInflationRelation data a b) :
    b = entry (label b) := by
  rcases edge with internal | crossed
  · exact False.elim (different (data.internal_supported a b internal))
  · exact crossed.2.1

theorem single_entry_inflation_quotient {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry)
    (entryIn : ∀ q, label (entry q) = q) (loopless : ∀ q, ¬ outer q q) :
    quotientRelation (singleEntryInflationRelation data) label = outer := by
  funext q r
  apply propext
  constructor
  · rintro ⟨different, a, b, aq, br, internal | crossed⟩
    · exact False.elim (different (aq.symm.trans ((data.internal_supported a b internal).trans br)))
    · simpa only [aq, br] using data.outgoing_supported a (label b) crossed.2.2
  · intro edge
    obtain ⟨a, aq, outgoing⟩ := data.outgoing_covered q r edge
    have different : q ≠ r := fun same => loopless q (same.symm ▸ edge)
    refine ⟨different, a, entry r, aq, entryIn r, ?_⟩
    exact (single_entry_inflation_outgoing_iff data entryIn loopless a r).mpr outgoing |>.1

theorem single_entry_inflation_strong_fibers {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry) :
    StrongFibers (singleEntryInflationRelation data) label := by
  intro a b same
  apply reach_mono (h := data.internal_strong a b same)
  intro x y edge
  exact ⟨edge.1, edge.2.1, Or.inl edge.2.2⟩

theorem single_entry_inflation_strong {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry)
    (entryIn : ∀ q, label (entry q) = q) (loopless : ∀ q, ¬ outer q q)
    (strong : Strong outer) : Strong (singleEntryInflationRelation data) := by
  intro a b
  have projected : Reach (quotientRelation (singleEntryInflationRelation data) label) (label a) (label b) := by
    rw [single_entry_inflation_quotient data entryIn loopless]
    exact strong _ _
  have lifted := quotient_reach_lift_inside (C := fun _ => True)
    (single_entry_inflation_strong_fibers data) True.intro
    (reach_mono (fun _ _ edge => ⟨True.intro, True.intro, edge⟩) projected)
  exact reach_mono (fun _ _ edge => edge.2.2) lifted

theorem single_entry_inflation_loopless {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry) :
    ∀ a, ¬ singleEntryInflationRelation data a a := by
  intro a edge
  rcases edge with internal | crossed
  · exact data.internal_loopless a internal
  · exact crossed.1 rfl

end ReducibleFlow.Formal

