module
public import PartitionRelabeling

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Pascal's binomial coefficients. Their finite-subset interpretation
is proved below, rather than postulated as a counting identity. -/
def Binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => Binomial n k + Binomial n (k + 1)

theorem binomial_zero_column (n : Nat) : Binomial n 0 = 1 := by
  cases n <;> rfl

noncomputable def selectionSize (labels : List V) (selected : V → Prop) : Nat := by
  classical
  exact (labels.filter (fun v => decide (selected v))).length

theorem selection_size_listing (listing : FiniteListing V) (selected : V → Prop) :
    (subtypeListing listing selected).elements.length = selectionSize listing.elements selected := by
  classical
  exact subtypeListing_length listing selected

theorem selection_size_insert {a : V} {labels : List V} (fresh : a ∉ labels)
    (selected : V → Prop) :
    selectionSize (a :: labels) (fun v => v = a ∨ selected v) = selectionSize labels selected + 1 := by
  classical
  have tailEq : labels.filter (fun v => decide (v = a ∨ selected v)) =
      labels.filter (fun v => decide (selected v)) := by
    apply List.filter_congr
    intro v member
    have different : v ≠ a := fun same => fresh (same ▸ member)
    simp [different]
  unfold selectionSize
  rw [List.filter_cons_of_pos (by simp), List.length_cons]
  simp only [Bool.decide_or] at tailEq ⊢
  exact congrArg (fun entries => entries.length + 1) tailEq

theorem selection_size_erase {a : V} {labels : List V} (fresh : a ∉ labels)
    (selected : V → Prop) :
    selectionSize (a :: labels) (fun v => v ≠ a ∧ selected v) = selectionSize labels selected := by
  classical
  have tailEq : labels.filter (fun v => decide (v ≠ a ∧ selected v)) =
      labels.filter (fun v => decide (selected v)) := by
    apply List.filter_congr
    intro v member
    have different : v ≠ a := fun same => fresh (same ▸ member)
    simp [different]
  unfold selectionSize
  rw [List.filter_cons_of_neg (by simp)]
  simp only [Bool.decide_and, decide_not] at tailEq ⊢
  exact congrArg List.length tailEq

theorem predicate_candidates_size_count {labels : List V} (nodup : labels.Nodup) (k : Nat) :
    ((predicateCandidates labels).filter (fun selected => decide (selectionSize labels selected = k))).length =
      Binomial labels.length k := by
  classical
  induction labels generalizing k with
  | nil => cases k <;> simp [predicateCandidates, selectionSize, Binomial]
  | cons a labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    simp only [predicateCandidates, List.filter_append, List.length_append,
      List.filter_map, List.length_map]
    have inserted : (fun selected : V → Prop =>
        decide (selectionSize (a :: labels) (fun v => v = a ∨ selected v) = k)) =
        (fun selected => decide (selectionSize labels selected + 1 = k)) := by
      funext selected
      rw [selection_size_insert fresh]
    have erased : (fun selected : V → Prop =>
        decide (selectionSize (a :: labels) (fun v => v ≠ a ∧ selected v) = k)) =
        (fun selected => decide (selectionSize labels selected = k)) := by
      funext selected
      rw [selection_size_erase fresh]
    change ((predicateCandidates labels).filter (fun selected =>
      decide (selectionSize (a :: labels) (fun v => v = a ∨ selected v) = k))).length +
      ((predicateCandidates labels).filter (fun selected =>
      decide (selectionSize (a :: labels) (fun v => v ≠ a ∧ selected v) = k))).length = _
    rw [inserted, erased]
    cases k with
    | zero =>
      have impossible : (fun selected : V → Prop => decide (selectionSize labels selected + 1 = 0)) =
          (fun _ => false) := by funext selected; simp
      have noCandidates : (predicateCandidates labels).filter (fun _ => false) = [] :=
        List.filter_eq_nil_iff.mpr (by intro selected _; simp)
      rw [impossible, noCandidates, List.length_nil, Nat.zero_add, ih tail 0,
        binomial_zero_column, binomial_zero_column]
    | succ k =>
      have predecessors : (fun selected : V → Prop => decide (selectionSize labels selected + 1 = k + 1)) =
          (fun selected => decide (selectionSize labels selected = k)) := by
        funext selected
        simp
      rw [predecessors, ih tail k, ih tail (k + 1)]
      rfl

noncomputable def subsetSizeListing (listing : FiniteListing V) (k : Nat) :
    FiniteListing {selected : V → Prop // selectionSize listing.elements selected = k} :=
  subtypeListing (predicateListing listing.elements listing.complete) _

theorem finite_subset_size_count (listing : FiniteListing V) (k : Nat) :
    finiteCardinality ⟨subsetSizeListing listing k⟩ = Binomial listing.elements.length k := by
  classical
  rw [cardinality_from_listing _ (subsetSizeListing listing k)]
  change (subtypeListing (predicateListing listing.elements listing.complete)
    (fun selected => selectionSize listing.elements selected = k)).elements.length = _
  rw [subtypeListing_length]
  change ((uniqueList (predicateCandidates listing.elements)).filter
    (fun selected => decide (selectionSize listing.elements selected = k))).length = _
  rw [uniqueList_eq_of_nodup (predicateCandidates_nodup listing.nodup)]
  exact predicate_candidates_size_count listing.nodup k

theorem subset_and_complement_size (listing : FiniteListing V) (selected : V → Prop) :
    (subtypeListing listing selected).elements.length +
      (subtypeListing listing (fun v => ¬ selected v)).elements.length = listing.elements.length := by
  have split := cardinality_predicate_split ⟨listing⟩ selected
    ⟨subtypeListing listing selected⟩ ⟨subtypeListing listing (fun v => ¬ selected v)⟩
  rw [cardinality_from_listing _ listing, cardinality_from_listing _ (subtypeListing listing selected),
    cardinality_from_listing _ (subtypeListing listing (fun v => ¬ selected v))] at split
  exact split.symm

end ReducibleFlow.Formal

