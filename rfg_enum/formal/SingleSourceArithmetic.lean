module
public import SingleSourceDegreeCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem single_source_sink_count_empty (vertices : FiniteListing V) (empty : ∀ _ : V, False) (d l : Nat) :
    SingleSourceSinkCount vertices d l = if d = 0 ∧ l = 1 then 1 else 0 := by
  let graph : ExactDAGSourceLayerGraph Unit V := ⟨fun _ _ => False,
    (fun _ _ edge _ => edge), (fun _ _ edge => edge), (fun v _ => empty v)⟩
  have unique : ∀ other : ExactDAGSourceLayerGraph Unit V, other = graph := by
    intro other
    apply Subtype.ext
    funext a b
    apply propext
    constructor
    · intro edge
      cases b with
      | inl root => cases root; exact other.property.2.1 () a edge
      | inr v => exact empty v
    · exact False.elim
  have graphs := finite_listing_unique (exactDAGSourceLayerGraphListing unitListing vertices) graph unique
  have degreeZero : singleSourceLayerDegree vertices graph = 0 := by
    simp [singleSourceLayerDegree, selectionSize, graph]
  have sinkOne : selectionSize (sumListing unitListing vertices).elements (Sink graph.val) = 1 := by
    have flags : Sink graph.val = fun _ => True := by
      funext v
      apply propext
      exact ⟨fun _ => True.intro, fun _ _ edge => edge⟩
    rw [flags]
    simp [selectionSize, sumListing, unitListing, finite_listing_empty vertices empty]
  have count := single_source_sink_indicator_count vertices d l
  rw [graphs] at count
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, degreeZero, sinkOne] at count
  by_cases accepted : d = 0 ∧ l = 1
  · have hit : 0 = d ∧ 1 = l := by omega
    rw [if_pos hit] at count
    rw [if_pos accepted]
    omega
  · have miss : ¬ (0 = d ∧ 1 = l) := by omega
    rw [if_neg miss] at count
    rw [if_neg accepted]
    omega

theorem single_source_sink_number_one (d l : Nat) :
    SingleSourceSinkNumber 1 d l = if d = 0 ∧ l = 1 then 1 else 0 :=
  single_source_sink_count_empty (finListing 0) (fun v => Fin.elim0 v) d l

def singleSourceSinkTable : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | 1, d, l => if d = 0 ∧ l = 1 then 1 else 0
  | n + 2, d, l => IntPrefixSum (n + 2) (fun m =>
      dagSourceSinkTable (n + 1) m l * (sourceCoverDegreeKernel (n + 1) m d : Int))

theorem single_source_sink_table_exact (n d l : Nat) :
    singleSourceSinkTable n d l = (SingleSourceSinkNumber n d l : Int) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero =>
      rw [singleSourceSinkTable, single_source_sink_number_one]
      by_cases accepted : d = 0 ∧ l = 1 <;> simp [accepted]
    | succ n =>
      rw [singleSourceSinkTable, single_source_sink_number_formula (n + 1) d l (by omega)]
      apply int_prefix_sum_congr
      intro m _
      rw [dag_source_sink_table_exact]

theorem single_source_sink_table_nonnegative (n d l : Nat) : 0 ≤ singleSourceSinkTable n d l := by
  rw [single_source_sink_table_exact]
  omega

end ReducibleFlow.Formal

