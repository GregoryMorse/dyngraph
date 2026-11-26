module
public import OeisHeaderTripleEncoding

@[expose] public section

/-! Exact A400560 family: an acyclic graph A on the nonheader labels,
with two independently specified vertex sets S and R. Adding h -> S
and R -> h must produce a strong graph valid at every root. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def OeisFlatEntryFamily (V : Type u) (h : V) :=
  {payload : OeisHeaderTriplePayload V h // Acyclic payload.1 ∧
    Strong (oeisHeaderAugmentation payload) ∧
    ∀ root, T1T2Collapse (oeisHeaderAugmentation payload) root}

def compileOeisFlatEntry {h : V} (triple : OeisFlatEntryFamily V h) : ValidFlatGraph V h :=
  ⟨oeisHeaderAugmentation triple.val, triple.property.2.1,
    (oeis_header_augmentation_flat_iff _).mpr triple.property.1,
    oeis_header_augmentation_loopless _ triple.property.1, triple.property.2.2⟩

def extractOeisFlatEntry {h : V} (graph : ValidFlatGraph V h) : OeisFlatEntryFamily V h :=
  ⟨extractOeisHeaderTriple graph.val,
    (oeis_acyclic_induced_delete_iff graph.val).mpr graph.property.2.1,
    by rw [oeis_header_augmentation_extract graph.val (graph.property.2.2.1 h)]; exact graph.property.1,
    by rw [oeis_header_augmentation_extract graph.val (graph.property.2.2.1 h)]; exact graph.property.2.2.2⟩

theorem oeis_flat_compile_extract {h : V} (graph : ValidFlatGraph V h) :
    compileOeisFlatEntry (extractOeisFlatEntry graph) = graph :=
  Subtype.ext (oeis_header_augmentation_extract graph.val (graph.property.2.2.1 h))

theorem oeis_flat_extract_compile {h : V} (triple : OeisFlatEntryFamily V h) :
    extractOeisFlatEntry (compileOeisFlatEntry triple) = triple :=
  Subtype.ext (oeis_header_extract_augmentation triple.val)

noncomputable def oeisHeaderBaseListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (OeisHeaderBase V h) := subtypeListing vertices (fun v => v ≠ h)

theorem oeis_header_base_label_count (vertices : FiniteListing V) (h : V) :
    (oeisHeaderBaseListing vertices h).elements.length = vertices.elements.length - 1 :=
  allowed_one_length vertices h

noncomputable def oeisHeaderTripleListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (OeisHeaderTriplePayload V h) :=
  let base := oeisHeaderBaseListing vertices h
  productListing (relationListing base.elements base.complete)
    (productListing (predicateListing base.elements base.complete) (predicateListing base.elements base.complete))

noncomputable def oeisFlatEntryListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (OeisFlatEntryFamily V h) := subtypeListing (oeisHeaderTripleListing vertices h) _

theorem oeis_flat_entry_original_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨oeisFlatEntryListing vertices h⟩ =
      finiteCardinality ⟨validFlatGraphListing vertices h⟩ :=
  cardinality_bijection _ _ compileOeisFlatEntry extractOeisFlatEntry
    oeis_flat_extract_compile oeis_flat_compile_extract

noncomputable def A400560EntryNumber (n : Nat) : Nat :=
  finiteCardinality ⟨oeisFlatEntryListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩

/-- The exported query uses n ordinary labeled vertices, without an index
shift or an extra choice of h. Its public offset is one; n=0 remains the
internal empty-base constant required by the recursive evaluator. -/
def A400560Native (n : Nat) : Nat := (flatSeriesCount n).toNat

theorem a400560_literal_count (n : Nat) : A400560EntryNumber n = FlatNumber n :=
  oeis_flat_entry_original_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩

theorem a400560_native_export (n : Nat) : A400560Native n = A400560EntryNumber n := by
  unfold A400560Native
  rw [← flat_number_coefficient_solution, Int.toNat_natCast, a400560_literal_count]

theorem a400560_empty_base : A400560Native 0 = 1 := by
  rw [a400560_native_export, a400560_literal_count, flat_number_zero]

theorem a400560_offset_one : A400560Native 1 = 1 := by
  rw [a400560_native_export, a400560_literal_count]
  exact actual_flat_first_coefficients.2.1

end ReducibleFlow.Formal

