module
public import StandaloneValidHeaderStrongFrontendHistory
public import OeisLabeledCfgFamilies

@[expose] public section

/-! Literal positive strong-SOME and fixed-node1/node2 families. The
cycle-header predicates retain the actual graph and all physical labels. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def OeisStrongSomeHeaderFamily (V : Type u) :=
  {relation : V → V → Prop // Loopless relation ∧ Strong relation ∧
    ∃ root, OeisUniqueCycleHeaders relation root}

def OeisStrongSelectedHeadersFamily (V : Type u) (selected : V → Prop) :=
  {relation : V → V → Prop // Loopless relation ∧ Strong relation ∧
    ∀ root, selected root → OeisUniqueCycleHeaders relation root}

def compileOeisStrongSomeHeaders (vertices : FiniteListing V)
    (graph : OeisStrongSomeHeaderFamily V) : SomewhereStrongGraph V := by
  refine ⟨⟨graph.val, graph.property.2.1, graph.property.1⟩, ?_⟩
  obtain ⟨root, unique⟩ := graph.property.2.2
  exact ⟨root, (finite_collapse_iff_hu vertices.elements vertices.complete (graph.property.2.1 root)).mpr
      ((oeis_unique_cycle_headers_hu_iff (graph.property.2.1 root)).mp unique)⟩

def extractOeisStrongSomeHeaders (graph : SomewhereStrongGraph V) : OeisStrongSomeHeaderFamily V := by
  refine ⟨graph.val.val, graph.val.property.2, graph.val.property.1, ?_⟩
  obtain ⟨root, collapse⟩ := graph.property
  exact ⟨root, (oeis_unique_cycle_headers_hu_iff (graph.val.property.1 root)).mpr (collapse_hu collapse)⟩

def compileOeisStrongSelectedHeaders (vertices : FiniteListing V) (selected : V → Prop)
    (graph : OeisStrongSelectedHeadersFamily V selected) : RootSubsetGraph V selected :=
  ⟨graph.val, graph.property.2.1, graph.property.1, fun root chosen =>
    (finite_collapse_iff_hu vertices.elements vertices.complete (graph.property.2.1 root)).mpr
      ((oeis_unique_cycle_headers_hu_iff (graph.property.2.1 root)).mp (graph.property.2.2 root chosen))⟩

def extractOeisStrongSelectedHeaders (selected : V → Prop) (graph : RootSubsetGraph V selected) :
    OeisStrongSelectedHeadersFamily V selected :=
  ⟨graph.val, graph.property.2.1, graph.property.1, fun root chosen =>
    (oeis_unique_cycle_headers_hu_iff (graph.property.1 root)).mpr (collapse_hu (graph.property.2.2 root chosen))⟩

theorem oeis_strong_some_extract_compile (vertices : FiniteListing V) (graph : OeisStrongSomeHeaderFamily V) :
    extractOeisStrongSomeHeaders (compileOeisStrongSomeHeaders vertices graph) = graph := Subtype.ext rfl

theorem oeis_strong_some_compile_extract (vertices : FiniteListing V) (graph : SomewhereStrongGraph V) :
    compileOeisStrongSomeHeaders vertices (extractOeisStrongSomeHeaders graph) = graph := by
  apply Subtype.ext
  exact Subtype.ext rfl

theorem oeis_strong_selected_extract_compile (vertices : FiniteListing V) (selected : V → Prop)
    (graph : OeisStrongSelectedHeadersFamily V selected) :
    extractOeisStrongSelectedHeaders selected (compileOeisStrongSelectedHeaders vertices selected graph) = graph := Subtype.ext rfl

theorem oeis_strong_selected_compile_extract (vertices : FiniteListing V) (selected : V → Prop)
    (graph : RootSubsetGraph V selected) :
    compileOeisStrongSelectedHeaders vertices selected (extractOeisStrongSelectedHeaders selected graph) = graph := Subtype.ext rfl

noncomputable def oeisStrongSomeHeaderListing (vertices : FiniteListing V) : FiniteListing (OeisStrongSomeHeaderFamily V) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def oeisStrongSelectedHeadersListing (vertices : FiniteListing V) (selected : V → Prop) :
    FiniteListing (OeisStrongSelectedHeadersFamily V selected) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def OeisStrongSomeHeaderNumber (n : Nat) : Nat :=
  finiteCardinality ⟨oeisStrongSomeHeaderListing (finListing n)⟩

noncomputable def OeisStrongTwoHeadersNumber (n : Nat) : Nat :=
  finiteCardinality ⟨oeisStrongSelectedHeadersListing (finListing n) (initialRootSubset n 2)⟩

theorem oeis_strong_some_literal_count (n : Nat) : OeisStrongSomeHeaderNumber n = SomewhereStrongNumber n :=
  cardinality_bijection _ _ (compileOeisStrongSomeHeaders (finListing n)) extractOeisStrongSomeHeaders
    (oeis_strong_some_extract_compile _) (oeis_strong_some_compile_extract _)

theorem oeis_strong_two_literal_count (n : Nat) : OeisStrongTwoHeadersNumber n = RootMomentNumber n 2 :=
  cardinality_bijection _ _ (compileOeisStrongSelectedHeaders (finListing n) (initialRootSubset n 2))
    (extractOeisStrongSelectedHeaders (initialRootSubset n 2))
    (oeis_strong_selected_extract_compile _ _) (oeis_strong_selected_compile_extract _ _)

theorem oeis_strong_two_fixed_physical_nodes (n : Nat) (size : 2 ≤ n) (v : Fin n) :
    initialRootSubset n 2 v ↔ v = ⟨0, by omega⟩ ∨ v = ⟨1, by omega⟩ := by
  constructor
  · intro selected
    change v.val < 2 at selected
    by_cases zero : v.val = 0
    · exact Or.inl (Fin.ext zero)
    · apply Or.inr
      apply Fin.ext
      change v.val = 1
      omega
  · intro selected
    rcases selected with first | second
    · subst v; change 0 < 2; decide
    · subst v; change 1 < 2; decide

end ReducibleFlow.Formal

