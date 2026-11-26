module
public import SingleEntryInflationValidity

@[expose] public section

/-! BOTH graph/data inverses on each whole fixed label/entry/core frame.
This is the literal single-entry interface population; identification with
canonical maximal-clean fibers and whole counting/native export remain. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

def SingleEntryInflationGraph (outer : Q → Q → Prop) (label : V → Q) (entry : Q → V) :=
  {E : V → V → Prop // (∀ a, ¬ E a a) ∧ StrongFibers E label ∧
    (∀ q, HUreducible (inside E (fun a => label a = q)) (entry q)) ∧
    (∀ a b, E a b → label a ≠ label b → b = entry (label b)) ∧
    quotientRelation E label = outer}

theorem single_entry_inflation_internal_fiber_eq {E : V → V → Prop}
    (label : V → Q) (q : Q) :
    inside (fun a b => label a = label b ∧ E a b) (fun a => label a = q) =
      inside E (fun a => label a = q) := by
  funext a b
  apply propext
  constructor
  · rintro ⟨ha, hb, _, edge⟩
    exact ⟨ha, hb, edge⟩
  · rintro ⟨ha, hb, edge⟩
    exact ⟨ha, hb, ha.trans hb.symm, edge⟩

noncomputable def singleEntryInflationGraphToData {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q) = q)
    (graph : SingleEntryInflationGraph outer label entry) : SingleEntryInflationData outer label entry where
  internal := fun a b => label a = label b ∧ graph.val a b
  internal_supported := fun _ _ edge => edge.1
  internal_loopless := fun a edge => graph.property.1 a edge.2
  internal_strong := by
    intro a b same
    apply reach_mono (h := graph.property.2.1 a b same)
    intro x y edge
    exact ⟨edge.1, edge.2.1, edge.1.trans edge.2.1.symm, edge.2.2⟩
  internal_hu := by
    intro q
    rw [single_entry_inflation_internal_fiber_eq]
    exact graph.property.2.2.1 q
  outgoing := fun a q => label a ≠ q ∧ graph.val a (entry q)
  outgoing_supported := by
    intro a q ⟨different, edge⟩
    rw [← graph.property.2.2.2.2]
    exact ⟨different, a, entry q, rfl, entryIn q, edge⟩
  outgoing_covered := by
    intro q r edge
    rw [← graph.property.2.2.2.2] at edge
    obtain ⟨different, a, b, aq, br, original⟩ := edge
    have separated : label a ≠ label b := fun same => different (aq.symm.trans (same.trans br))
    have target := (graph.property.2.2.2.1 a b original separated).trans (congrArg entry br)
    exact ⟨a, aq, fun eq => different (aq.symm.trans eq), target ▸ original⟩

noncomputable def singleEntryInflationDataToGraph {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q) = q)
    (loopless : ∀ q, ¬ outer q q) (data : SingleEntryInflationData outer label entry) :
    SingleEntryInflationGraph outer label entry :=
  ⟨singleEntryInflationRelation data, single_entry_inflation_loopless data,
    single_entry_inflation_strong_fibers data, (by
      intro q
      rw [single_entry_inflation_fiber_relation]
      exact data.internal_hu q),
    (fun a b edge different => single_entry_inflation_common_entry data a b different edge),
    single_entry_inflation_quotient data entryIn loopless⟩

theorem single_entry_inflation_graph_roundtrip {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q) = q)
    (loopless : ∀ q, ¬ outer q q) (graph : SingleEntryInflationGraph outer label entry) :
    singleEntryInflationDataToGraph entryIn loopless (singleEntryInflationGraphToData entryIn graph) = graph := by
  apply Subtype.ext
  funext a b
  apply propext
  constructor
  · rintro (internal | crossed)
    · exact internal.2
    · have edge : graph.val a (entry (label b)) := crossed.2.2.2
      exact crossed.2.1.symm ▸ edge
  · intro edge
    by_cases same : label a = label b
    · exact Or.inl ⟨same, edge⟩
    · have target := graph.property.2.2.2.1 a b edge same
      exact Or.inr ⟨same, target, same, target ▸ edge⟩

theorem single_entry_inflation_data_ext {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (first second : SingleEntryInflationData outer label entry)
    (internal : first.internal = second.internal) (outgoing : first.outgoing = second.outgoing) :
    first = second := by
  cases first
  cases second
  cases internal
  cases outgoing
  rfl

theorem single_entry_inflation_data_roundtrip {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q) = q)
    (loopless : ∀ q, ¬ outer q q) (data : SingleEntryInflationData outer label entry) :
    singleEntryInflationGraphToData entryIn (singleEntryInflationDataToGraph entryIn loopless data) = data := by
  apply single_entry_inflation_data_ext
  · funext a b
    apply propext
    exact and_comm.trans (single_entry_inflation_internal_iff data a b)
  · funext a q
    apply propext
    exact and_comm.trans (single_entry_inflation_outgoing_iff data entryIn loopless a q)

end ReducibleFlow.Formal

