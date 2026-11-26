module
public import StandardGammaDeterminantBridges

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem standard_gamma_determinant_specification_iff :
    StandardGammaDeterminantSpecification ↔ GammaDeterminantSpecification := by
  constructor
  · intro h
    constructor
    · intro n nodes parents unique periods payloads
      rw [←standard_gamma_determinant_eq (finListing n)]
      exact h.trees n nodes parents unique periods payloads
    · intro n nodes parents unique periods payloads
      rw [←standard_gamma_determinant_eq (finListing n)]
      exact h.nonnegative n nodes parents unique periods payloads
    · intro n nodes parents unique periods payloads failed
      rw [←standard_gamma_determinant_eq (finListing n)]
      exact h.forbidden n nodes parents unique periods payloads failed
  · intro h
    constructor
    · intro n nodes parents unique periods payloads
      rw [standard_gamma_determinant_eq (finListing n)]
      exact h.trees n nodes parents unique periods payloads
    · intro n nodes parents unique periods payloads
      rw [standard_gamma_determinant_eq (finListing n)]
      exact h.nonnegative n nodes parents unique periods payloads
    · intro n nodes parents unique periods payloads failed
      rw [standard_gamma_determinant_eq (finListing n)]
      exact h.forbidden n nodes parents unique periods payloads failed

theorem standard_gamma_determinant_package : StandardGammaDeterminantSpecification :=
  standard_gamma_determinant_specification_iff.mpr gamma_determinant_package

/-- The original root/retained/excluded caller, with the identical tuple,
parent prefix and physical tree census, now uses the standard determinant. -/
theorem standard_gamma_block_determinant {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V)
    (periods : ∀ v, 0 < (nodes v).fst) (payloads : ∀ v d, d ∈ (nodes v).snd → 0 < d) :
    let retained := (electionT2ActualRetainedNonrootWord vertices choice.fst (gammaExcluded choice)).map nodes
    let absent := (electionT2ActualExcludedWord vertices (gammaExcluded choice)).map nodes
    standardGammaDeterminant
      (gammaMinor (electionT2EqSourceTreeTupleNodes (nodes choice.fst) retained absent)
        ((List.finRange (retained.length+absent.length+1)).take (retained.length+1)))=
      (gammaTreeSum nodes choice.fst (fun v => ¬gammaExcluded choice v) : Int) := by
  dsimp only
  rw [standard_gamma_determinant_eq (finListing _)]
  exact gamma_block_determinant vertices nodes choice periods payloads

end ReducibleFlow.Statement
