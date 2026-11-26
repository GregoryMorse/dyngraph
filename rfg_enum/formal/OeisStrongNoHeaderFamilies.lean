module
public import OeisStrongHeaderFamilies
public import StandaloneValidHeaderStrongRobinsonHistory

@[expose] public section

/-! Literal loopless strong graphs reducible at NO root. The full graph
complement count includes the empty carrier; the source offset1 callback
has its separate empty-unit convention, addressed by its programme port. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def OeisStrongNoHeaderFamily (V : Type u) :=
  {relation : V → V → Prop // Loopless relation ∧ Strong relation ∧
    ∀ root, ¬ OeisUniqueCycleHeaders relation root}

def NowhereStrongGraph (V : Type u) :=
  {graph : StrongSimpleGraph V // ¬ ∃ root, T1T2Collapse graph.val root}

def compileOeisStrongNoHeaders (_vertices : FiniteListing V) (graph : OeisStrongNoHeaderFamily V) : NowhereStrongGraph V :=
  ⟨⟨graph.val, graph.property.2.1, graph.property.1⟩, fun ⟨root, collapse⟩ =>
    graph.property.2.2 root ((oeis_unique_cycle_headers_hu_iff (graph.property.2.1 root)).mpr (collapse_hu collapse))⟩

def extractOeisStrongNoHeaders (vertices : FiniteListing V) (graph : NowhereStrongGraph V) : OeisStrongNoHeaderFamily V :=
  ⟨graph.val.val, graph.val.property.2, graph.val.property.1, fun root unique => graph.property
    ⟨root, (finite_collapse_iff_hu vertices.elements vertices.complete (graph.val.property.1 root)).mpr
      ((oeis_unique_cycle_headers_hu_iff (graph.val.property.1 root)).mp unique)⟩⟩

theorem oeis_strong_no_extract_compile (vertices : FiniteListing V) (graph : OeisStrongNoHeaderFamily V) :
    extractOeisStrongNoHeaders vertices (compileOeisStrongNoHeaders vertices graph) = graph := Subtype.ext rfl

theorem oeis_strong_no_compile_extract (vertices : FiniteListing V) (graph : NowhereStrongGraph V) :
    compileOeisStrongNoHeaders vertices (extractOeisStrongNoHeaders vertices graph) = graph := by
  apply Subtype.ext
  exact Subtype.ext rfl

noncomputable def nowhereStrongGraphListing (vertices : FiniteListing V) : FiniteListing (NowhereStrongGraph V) :=
  subtypeListing (strongSimpleGraphListing vertices) _

noncomputable def oeisStrongNoHeaderListing (vertices : FiniteListing V) : FiniteListing (OeisStrongNoHeaderFamily V) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def OeisStrongNoHeaderNumber (n : Nat) : Nat :=
  finiteCardinality ⟨oeisStrongNoHeaderListing (finListing n)⟩

theorem oeis_strong_no_literal_count (vertices : FiniteListing V) :
    finiteCardinality ⟨oeisStrongNoHeaderListing vertices⟩ = finiteCardinality ⟨nowhereStrongGraphListing vertices⟩ :=
  cardinality_bijection _ _ (compileOeisStrongNoHeaders vertices) (extractOeisStrongNoHeaders vertices)
    (oeis_strong_no_extract_compile vertices) (oeis_strong_no_compile_extract vertices)

theorem nowhere_some_strong_cardinality_partition (vertices : FiniteListing V) :
    finiteCardinality ⟨nowhereStrongGraphListing vertices⟩ +
      finiteCardinality ⟨somewhereStrongGraphListing vertices⟩ = finiteCardinality ⟨strongSimpleGraphListing vertices⟩ := by
  classical
  rw [cardinality_from_listing _ (nowhereStrongGraphListing vertices),
    cardinality_from_listing _ (somewhereStrongGraphListing vertices),
    cardinality_from_listing _ (strongSimpleGraphListing vertices)]
  change (subtypeListing (strongSimpleGraphListing vertices) (fun graph => ¬ ∃ root, T1T2Collapse graph.val root)).elements.length +
      (subtypeListing (strongSimpleGraphListing vertices) (fun graph => ∃ root, T1T2Collapse graph.val root)).elements.length = _
  rw [subtypeListing_length, subtypeListing_length]
  generalize (strongSimpleGraphListing vertices).elements = graphs
  induction graphs with
  | nil => rfl
  | cons graph graphs ih =>
    by_cases existsRoot : ∃ root, T1T2Collapse graph.val root
    · rw [List.filter_cons_of_neg (p := fun g : StrongSimpleGraph V => decide (¬ ∃ root, T1T2Collapse g.val root))
        (by simp only [decide_eq_true_eq]; exact fun absent => absent existsRoot),
        List.filter_cons_of_pos (p := fun g : StrongSimpleGraph V => decide (∃ root, T1T2Collapse g.val root))
          (decide_eq_true existsRoot), List.length_cons]
      simp only [List.length_cons]
      omega
    · rw [List.filter_cons_of_pos (p := fun g : StrongSimpleGraph V => decide (¬ ∃ root, T1T2Collapse g.val root))
        (decide_eq_true existsRoot),
        List.filter_cons_of_neg (p := fun g : StrongSimpleGraph V => decide (∃ root, T1T2Collapse g.val root))
          (by simp only [decide_eq_true_eq]; exact existsRoot), List.length_cons]
      simp only [List.length_cons]
      omega

theorem oeis_strong_no_full_cardinality_partition (n : Nat) :
    OeisStrongNoHeaderNumber n + SomewhereStrongNumber n = StrongSimpleNumber n := by
  have counted := nowhere_some_strong_cardinality_partition (finListing n)
  rw [← oeis_strong_no_literal_count (finListing n), robinson_strong_graph_count_by_size (finListing n), fin_listing_length] at counted
  exact counted

theorem oeis_strong_no_signed_count (n : Nat) :
    (OeisStrongNoHeaderNumber n : Int) = (StrongSimpleNumber n : Int) - (SomewhereStrongNumber n : Int) := by
  have counted := congrArg (fun value : Nat => (value : Int)) (oeis_strong_no_full_cardinality_partition n)
  rw [Int.natCast_add] at counted
  omega

theorem oeis_strong_some_empty_graph_count : SomewhereStrongNumber 0 = 0 := by
  apply cardinality_empty
  intro graph
  obtain ⟨root, _⟩ := graph.property
  exact Fin.elim0 root

theorem oeis_strong_no_empty_graph_count : OeisStrongNoHeaderNumber 0 = 1 := by
  have counted := oeis_strong_no_full_cardinality_partition 0
  rw [oeis_strong_some_empty_graph_count, robinson_strong_empty] at counted
  omega

theorem nowhere_strong_valid_header_zero_iff (vertices : FiniteListing V) (relation : V → V → Prop) :
    (¬ ∃ root, T1T2Collapse relation root) ↔ ValidHeaderNumber vertices relation = 0 := by
  constructor
  · intro absent
    have nonpositive : ¬ 0 < ValidHeaderNumber vertices relation := fun positive =>
      absent ((valid_header_number_positive_iff vertices relation).mp positive)
    omega
  · intro zero existsRoot
    have positive := (valid_header_number_positive_iff vertices relation).mpr existsRoot
    omega

theorem oeis_strong_no_original_distribution (n : Nat) : OeisStrongNoHeaderNumber n = HeaderDistribution n 0 := by
  change finiteCardinality ⟨oeisStrongNoHeaderListing (finListing n)⟩ = HeaderDistribution n 0
  rw [oeis_strong_no_literal_count (finListing n)]
  apply cardinality_bijection _ _
    (fun graph => ⟨graph.val.val, graph.val.property.1, graph.val.property.2,
      (nowhere_strong_valid_header_zero_iff (finListing n) graph.val.val).mp graph.property⟩)
    (fun graph => ⟨⟨graph.val, graph.property.1, graph.property.2.1⟩,
      (nowhere_strong_valid_header_zero_iff (finListing n) graph.val).mpr graph.property.2.2⟩)
    (fun graph => by apply Subtype.ext; exact Subtype.ext rfl)
    (fun _ => Subtype.ext rfl)

end ReducibleFlow.Formal

