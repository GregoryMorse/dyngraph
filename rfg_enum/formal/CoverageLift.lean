module
public import BipartiteRows

@[expose] public section

namespace ReducibleFlow.Formal

universe u w q
variable {R : Type u} {F : Type w} {M : Type q}

/-- Actual bipartite edge sets, with every source used and every
mandatory target hit. Free targets may have no incoming edge. -/
noncomputable def BipartiteCoverageNumber (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) : Nat :=
  finiteCardinality ⟨fullHitListing
    (requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget) rows RowHit⟩

theorem bipartite_coverage_source_sieve (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) :
    (BipartiteCoverageNumber rows free mandatory : Int) =
      IntPrefixSum (rows.elements.length + 1) (fun z =>
        AlternatingSign (rows.elements.length - z) * (Binomial rows.elements.length z : Int) *
          ((2 ^ (z * free.elements.length) : Nat) : Int) *
          (((2 ^ z - 1) ^ mandatory.elements.length : Nat) : Int)) := by
  rw [BipartiteCoverageNumber, signed_allowed_subset_count
    (requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget) rows RowHit]
  have weights : ∀ selected : R → Prop,
      AlternatingSign (rows.elements.length - selectionSize rows.elements selected) *
        (finiteCardinality ⟨allowedHitListing
          (requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget) rows RowHit selected⟩ : Int) =
      AlternatingSign (rows.elements.length - selectionSize rows.elements selected) *
        (2 ^ (selectionSize rows.elements selected * free.elements.length) *
          (2 ^ selectionSize rows.elements selected - 1) ^ mandatory.elements.length : Nat) := by
    intro selected
    rw [allowed_rows_mandatory_count rows free mandatory selected]
  rw [show ((predicateCandidates rows.elements).map (fun selected =>
      AlternatingSign (rows.elements.length - selectionSize rows.elements selected) *
        (finiteCardinality ⟨allowedHitListing
          (requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget) rows RowHit selected⟩ : Int))).sum =
      ((predicateCandidates rows.elements).map (fun selected =>
        AlternatingSign (rows.elements.length - selectionSize rows.elements selected) *
          (2 ^ (selectionSize rows.elements selected * free.elements.length) *
            (2 ^ selectionSize rows.elements selected - 1) ^ mandatory.elements.length : Nat))).sum
      from congrArg List.sum (List.map_congr_left (fun selected _ => weights selected))]
  rw [subset_integer_size_sum rows (fun z =>
    AlternatingSign (rows.elements.length - z) *
      ((2 ^ (z * free.elements.length) *
        (2 ^ z - 1) ^ mandatory.elements.length : Nat) : Int))]
  apply int_prefix_sum_congr
  intro z _
  rw [Int.natCast_mul]
  simp only [Int.mul_assoc, Int.mul_left_comm]

theorem bipartite_coverage_target_sieve (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) :
    (BipartiteCoverageNumber rows free mandatory : Int) =
      IntPrefixSum (mandatory.elements.length + 1) (fun z =>
        AlternatingSign (mandatory.elements.length - z) * (Binomial mandatory.elements.length z : Int) *
          (((2 ^ (z + free.elements.length) - 1) ^ rows.elements.length : Nat) : Int)) := by
  rw [BipartiteCoverageNumber, bipartite_full_coverage_exchange rows free mandatory,
    signed_allowed_subset_count (matrixRowsListing rows (sumListing free mandatory)) mandatory ColumnHit]
  have weights : ∀ selected : M → Prop,
      AlternatingSign (mandatory.elements.length - selectionSize mandatory.elements selected) *
        (finiteCardinality ⟨allowedHitListing (matrixRowsListing rows (sumListing free mandatory))
          mandatory ColumnHit selected⟩ : Int) =
      AlternatingSign (mandatory.elements.length - selectionSize mandatory.elements selected) *
        (((2 ^ (selectionSize mandatory.elements selected + free.elements.length) - 1) ^
          rows.elements.length : Nat) : Int) := by
    intro selected
    rw [allowed_mandatory_targets_count rows free mandatory selected, Nat.add_comm free.elements.length]
  rw [show ((predicateCandidates mandatory.elements).map (fun selected =>
      AlternatingSign (mandatory.elements.length - selectionSize mandatory.elements selected) *
        (finiteCardinality ⟨allowedHitListing (matrixRowsListing rows (sumListing free mandatory))
          mandatory ColumnHit selected⟩ : Int))).sum =
      ((predicateCandidates mandatory.elements).map (fun selected =>
        AlternatingSign (mandatory.elements.length - selectionSize mandatory.elements selected) *
          (((2 ^ (selectionSize mandatory.elements selected + free.elements.length) - 1) ^
            rows.elements.length : Nat) : Int))).sum
      from congrArg List.sum (List.map_congr_left (fun selected _ => weights selected))]
  rw [subset_integer_size_sum mandatory (fun z =>
    AlternatingSign (mandatory.elements.length - z) *
      (((2 ^ (z + free.elements.length) - 1) ^ rows.elements.length : Nat) : Int))]
  apply int_prefix_sum_congr
  intro z _
  simp only [Int.mul_assoc, Int.mul_left_comm]

noncomputable def CoverageLiftNumber (t a b : Nat) : Nat :=
  BipartiteCoverageNumber (finListing t) (finListing a) (finListing b)

theorem coverage_lift_formula (t a b : Nat) :
    (CoverageLiftNumber t a b : Int) =
      IntPrefixSum (t + 1) (fun z => AlternatingSign (t - z) * (Binomial t z : Int) *
        ((2 ^ (z * a) : Nat) : Int) * (((2 ^ z - 1) ^ b : Nat) : Int)) := by
  have exactCount := bipartite_coverage_source_sieve (finListing t) (finListing a) (finListing b)
  simpa only [fin_listing_length, CoverageLiftNumber] using exactCount

theorem onto_mandatory_free_targets_formula (p m r : Nat) :
    (CoverageLiftNumber p r m : Int) =
      IntPrefixSum (m + 1) (fun z => AlternatingSign (m - z) * (Binomial m z : Int) *
        (((2 ^ (z + r) - 1) ^ p : Nat) : Int)) := by
  have exactCount := bipartite_coverage_target_sieve (finListing p) (finListing r) (finListing m)
  simpa only [fin_listing_length, CoverageLiftNumber] using exactCount

end ReducibleFlow.Formal

