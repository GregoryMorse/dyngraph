module
public import OeisFlatEntryExport
public import ReturnSeriesClosedForm

@[expose] public section

/-! Exact corrected A400124 triples. The distinguished return r is none,
the added header is some h, and the other vertices retain their labels.
The unique incoming edge is required in the augmented graph D. Its parent
may be h; no condition mistakenly requires that edge to belong to A. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def oeisReturnBaseVertex (h : V) : OeisHeaderBase (Option V) (some h) :=
  ⟨none, fun same => by cases same⟩

def OeisReturnEntryFamily (V : Type u) (h : V) :=
  {payload : OeisHeaderTriplePayload (Option V) (some h) //
    Acyclic payload.1 ∧
    (∀ v, ¬ payload.1 (oeisReturnBaseVertex h) v) ∧
    payload.2.2 (oeisReturnBaseVertex h) ∧
    Strong (oeisHeaderAugmentation payload) ∧
    (∀ root, T1T2Collapse (oeisHeaderAugmentation payload) root) ∧
    (∃ parent, ∀ source, oeisHeaderAugmentation payload source none ↔ source = parent) ∧
    Strong (returnLeafBase (oeisHeaderAugmentation payload))}

theorem oeis_return_entry_outgoing {h : V} (triple : OeisReturnEntryFamily V h)
    (v : Option V) : oeisHeaderAugmentation triple.val none v ↔ v = some h := by
  constructor
  · intro edge
    by_cases same : v = some h
    · exact same
    · exact False.elim (triple.property.2.1 ⟨v, same⟩
        ((oeis_header_augmentation_internal triple.val (oeisReturnBaseVertex h) ⟨v, same⟩).mp edge))
  · intro same
    subst v
    exact (oeis_header_augmentation_incoming triple.val (oeisReturnBaseVertex h)).mpr
      triple.property.2.2.1

theorem oeis_return_entry_incoming {h : V} (triple : OeisReturnEntryFamily V h) :
    ∃ u, ∀ source, oeisHeaderAugmentation triple.val source none ↔ source = some u := by
  obtain ⟨parent, incoming⟩ := triple.property.2.2.2.2.2.1
  have edge := (incoming parent).mpr rfl
  cases parent with
  | none => exact False.elim (oeis_header_augmentation_loopless triple.val triple.property.1 none edge)
  | some u => exact ⟨u, incoming⟩

def compileOeisReturnEntry {h : V} (triple : OeisReturnEntryFamily V h) : ReturnLeafGraph V h :=
  ⟨oeisHeaderAugmentation triple.val, {
    baseStrong := triple.property.2.2.2.2.2.2
    flat := (oeis_header_augmentation_flat_iff _).mpr triple.property.1
    loopless := oeis_header_augmentation_loopless _ triple.property.1
    everywhere := triple.property.2.2.2.2.1
    outgoing := oeis_return_entry_outgoing triple
    incoming := oeis_return_entry_incoming triple }⟩

def extractOeisReturnEntry {h : V} (graph : ReturnLeafGraph V h) : OeisReturnEntryFamily V h := by
  have reconstructed := oeis_header_augmentation_extract (h := some h) graph.val
    (graph.property.loopless (some h))
  refine ⟨extractOeisHeaderTriple graph.val,
    (oeis_acyclic_induced_delete_iff graph.val).mpr graph.property.flat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v edge
    have same := (graph.property.outgoing v.val).mp edge
    exact v.property same
  · exact (graph.property.outgoing (some h)).mpr rfl
  · rw [reconstructed]
    exact return_leaf_strong graph
  · rw [reconstructed]
    exact graph.property.everywhere
  · rw [reconstructed]
    obtain ⟨parent, incoming⟩ := graph.property.incoming
    exact ⟨some parent, incoming⟩
  · rw [reconstructed]
    exact graph.property.baseStrong

theorem oeis_return_compile_extract {h : V} (graph : ReturnLeafGraph V h) :
    compileOeisReturnEntry (extractOeisReturnEntry graph) = graph :=
  Subtype.ext (oeis_header_augmentation_extract graph.val (graph.property.loopless (some h)))

theorem oeis_return_extract_compile {h : V} (triple : OeisReturnEntryFamily V h) :
    extractOeisReturnEntry (compileOeisReturnEntry triple) = triple :=
  Subtype.ext (oeis_header_extract_augmentation triple.val)

noncomputable def oeisReturnEntryListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (OeisReturnEntryFamily V h) :=
  subtypeListing (oeisHeaderTripleListing (optionVertexListing vertices) (some h)) _

theorem oeis_return_entry_original_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨oeisReturnEntryListing vertices h⟩ =
      finiteCardinality (return_leaf_graphs_finite vertices h) :=
  cardinality_bijection _ _ compileOeisReturnEntry extractOeisReturnEntry
    oeis_return_extract_compile oeis_return_compile_extract

/-- Every flat graph supplies the permitted h-parent case. In its literal
triple r belongs to S as well as R, although A has no edge leaving r. -/
theorem oeis_return_header_parent (vertices : FiniteListing V) {h : V}
    (graph : ValidFlatGraph V h) :
    ∃ triple : OeisReturnEntryFamily V h,
      oeisHeaderAugmentation triple.val = attachReturn graph.val h h ∧
      triple.val.2.1 (oeisReturnBaseVertex h) ∧
      (∀ v, ¬ triple.val.1 (oeisReturnBaseVertex h) v) := by
  let leaf := returnPairToLeaf (flatGraphToRootReturnPair vertices graph).val
  let triple := extractOeisReturnEntry leaf
  refine ⟨triple, ?_, ?_, triple.property.2.1⟩
  · exact congrArg Subtype.val (oeis_return_compile_extract leaf)
  · exact rfl

noncomputable def A400124EntryNumber (n : Nat) : Nat :=
  finiteCardinality ⟨oeisReturnEntryListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩

/-- Offset zero: the query n counts n ordinary labels, the distinguished
return r and the fresh header h. The source is the exact triple family. -/
def A400124Native (n : Nat) : Nat := (returnCoefficientCount n).toNat

theorem a400124_literal_count (n : Nat) : A400124EntryNumber n = ReturnLeafNumber n :=
  oeis_return_entry_original_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩

theorem a400124_native_export (n : Nat) : A400124Native n = A400124EntryNumber n := by
  unfold A400124Native
  rw [← actual_return_number_coefficient_solution, Int.toNat_natCast, a400124_literal_count]

theorem a400124_offset_zero : A400124Native 0 = 1 := by
  rw [a400124_native_export, a400124_literal_count]
  exact actual_return_leaf_prefix.1

end ReducibleFlow.Formal

