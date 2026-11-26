module
public import PartitionQuotients

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def HasUnpointedHU (E : V → V → Prop) : Prop := ∃ root, HUreducible E root

def HasUnpointedHeader (E : V → V → Prop) : Prop := ∃ root, T1T2Collapse E root

theorem unpointed_header_hu_iff (vertices : FiniteListing V) {E : V → V → Prop}
    (strong : Strong E) : HasUnpointedHeader E ↔ HasUnpointedHU E := by
  constructor
  · intro ⟨root, collapse⟩
    exact ⟨root, collapse_hu collapse⟩
  · intro ⟨root, hu⟩
    exact ⟨root, (finite_collapse_iff_hu vertices.elements vertices.complete (strong root)).mpr hu⟩

theorem unpointed_hu_iso_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) : HasUnpointedHU E ↔ HasUnpointedHU F := by
  constructor
  · intro ⟨root, hu⟩
    exact ⟨iso.forward root, iso_hu iso hu⟩
  · intro ⟨root, hu⟩
    exact ⟨iso.backward root, iso_hu iso.symm hu⟩

/-- A legal unpointed merge preserves the existential header property.
If its target was the chosen valid root, the independently proved sink-hop
theorem supplies a different valid root, which survives the merge. -/
theorem unpointed_contraction_hu_iff (vertices : FiniteListing V) {E : V → V → Prop}
    (strong : Strong E) {p v : V} (eligible : UniquePredecessor E p v) :
    HasUnpointedHU E ↔ HasUnpointedHU (withoutLoops (contractRelation E p v eligible.2.1)) := by
  classical
  constructor
  · intro ⟨root, hu⟩
    have survivor : ∃ r, r ≠ v ∧ HUreducible E r := by
      by_cases removed : root = v
      · subst root
        have valid : T1T2Collapse E v :=
          (finite_collapse_iff_hu vertices.elements vertices.complete (strong v)).mpr hu
        obtain ⟨r, different, collapse⟩ := second_valid_header vertices.elements vertices.complete
          strong valid ⟨p, eligible.2.1⟩
        exact ⟨r, different, collapse_hu collapse⟩
      · exact ⟨root, removed, hu⟩
    obtain ⟨r, different, valid⟩ := survivor
    exact ⟨⟨r, different⟩, hu_withoutLoops_iff.mpr
      (hu_contract_forward eligible ⟨r, different⟩ (strong r v) valid)⟩
  · intro ⟨root, hu⟩
    exact ⟨root.val, hu_contract_backward eligible root (hu_withoutLoops_iff.mp hu)⟩

theorem partition_step_header_iff (vertices : FiniteListing V) {E : V → V → Prop}
    (strong : Strong E) {R S : Setoid V} (step : PartitionStep E R S) :
    HasUnpointedHU (PartitionGraph E R) ↔ HasUnpointedHU (PartitionGraph E S) := by
  obtain ⟨p, v, eligible, rfl⟩ := step
  have predecessor := partition_eligible_graph.mp eligible
  exact (unpointed_contraction_hu_iff (quotientListing vertices R)
      (partition_graph_strong R strong) predecessor).trans
    (unpointed_hu_iso_iff (mergeQuotientGraphIso E R p v eligible.1.1))

theorem partition_path_header_iff (vertices : FiniteListing V) {E : V → V → Prop}
    (strong : Strong E) {R S : Setoid V} (path : Reach (PartitionStep E) R S) :
    HasUnpointedHU (PartitionGraph E R) ↔ HasUnpointedHU (PartitionGraph E S) := by
  induction path with
  | refl => exact Iff.rfl
  | tail _ step ih => exact ih.trans (partition_step_header_iff vertices strong step)

theorem partition_normal_graph_no_eligible {E : V → V → Prop} {R : Setoid V}
    (normal : PartitionNormal E R) (p v : Quotient R) :
    ¬ UniquePredecessor (PartitionGraph E R) p v := by
  induction p using Quotient.inductionOn with
  | h p =>
      induction v using Quotient.inductionOn with
      | h v => exact fun predecessor => normal p v (partition_eligible_graph.mpr predecessor)

/-- A singleton partition includes nonemptiness explicitly, so the
empty-label boundary is not confused with a one-vertex terminal. -/
def PartitionOneCell (R : Setoid V) : Prop := ∃ a, ∀ b, R.r b a

theorem one_cell_partition_graph {R : Setoid V} (one : PartitionOneCell R) :
    ∃ root : Quotient R, ∀ v, v = root := by
  obtain ⟨a, all⟩ := one
  refine ⟨Quotient.mk R a, ?_⟩
  intro v
  induction v using Quotient.inductionOn with
  | h v => exact Quotient.sound (all v)

theorem partition_normal_singleton_header_iff (vertices : FiniteListing V)
    {E : V → V → Prop} (strong : Strong E) {R : Setoid V} (normal : PartitionNormal E R) :
    PartitionOneCell R ↔ HasUnpointedHU (PartitionGraph E R) := by
  classical
  constructor
  · intro one
    obtain ⟨root, single⟩ := one_cell_partition_graph one
    exact ⟨root, collapse_hu (.terminal single (fun a b edge =>
      edge.1 ((single a).trans (single b).symm)))⟩
  · intro ⟨root, hu⟩
    have all : ∀ v : Quotient R, v = root := by
      intro v
      by_cases equal : v = root
      · exact equal
      · obtain ⟨p, q, _, eligible⟩ := finite_hu_eligible
          (quotientListing vertices R).elements (quotientListing vertices R).complete
          (partition_graph_strong R strong root) hu ⟨v, equal⟩
        exact False.elim (partition_normal_graph_no_eligible normal p q eligible)
    induction root using Quotient.inductionOn with
    | h root => exact ⟨root, fun v => Quotient.exact (all (Quotient.mk R v))⟩

/-- The manuscript's singleton criterion uses literal T1/T2 validity
on the original graph. Partition states have already been proved to be
its actual loopless contraction quotients. -/
theorem unpointed_terminal_singleton_iff_header (vertices : FiniteListing V)
    {E : V → V → Prop} (loopless : Loopless E) (strong : Strong E) {N : Setoid V}
    (path : Reach (PartitionStep E) (discretePartition V) N) (normal : PartitionNormal E N) :
    PartitionOneCell N ↔ HasUnpointedHeader E := by
  have sourceIso := discretePartitionGraphIso E loopless
  have transfer := (unpointed_hu_iso_iff sourceIso).trans (partition_path_header_iff vertices strong path)
  exact (partition_normal_singleton_header_iff vertices strong normal).trans
    (transfer.symm.trans (unpointed_header_hu_iff vertices strong).symm)

/-- Full unpointed-contraction lemma: finite termination, a unique
terminal quotient as a partition of the original labels, and the exact
one-vertex / valid-header equivalence. -/
theorem unpointed_contraction_theorem (vertices : FiniteListing V)
    (E : V → V → Prop) (loopless : Loopless E) (strong : Strong E) :
    ∃ N, Reach (PartitionStep E) (discretePartition V) N ∧ PartitionNormal E N ∧
      (∀ T, Reach (PartitionStep E) (discretePartition V) T → PartitionNormal E T → T = N) ∧
      (PartitionOneCell N ↔ HasUnpointedHeader E) := by
  obtain ⟨N, path, normal, unique⟩ := unpointed_unique_terminal_partition vertices E (discretePartition V)
  exact ⟨N, path, normal, unique,
    unpointed_terminal_singleton_iff_header vertices loopless strong path normal⟩

end ReducibleFlow.Formal

