module
public import StandardGammaDeterminantPackages

/-! A shared quantified domain for the three determinant conclusions. -/
@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

def UnifiedGammaDeterminantSpecification : Prop :=
  ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    let determinant := standardGammaDeterminant (gammaMinor nodes parents)
    determinant = (gammaTreeSum nodes (0 : Fin (n+1)) (fun v => v ∈ parents) : Int) ∧
    0 ≤ determinant ∧
    ((∃ v, ¬ (nodes 0).fst ∣ (nodes v).fst) → determinant = 0)

end ReducibleFlow.Statement
