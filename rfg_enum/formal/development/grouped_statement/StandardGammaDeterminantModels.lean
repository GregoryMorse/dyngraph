module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import GammaDeterminantModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

/-- The standard Mathlib determinant, with the finite instance obtained
from the carrier rather than a chosen order of its vertices. -/
def standardGammaDeterminant {V : Type} [Finite V] (matrix : V → V → Int) : Int := by
  letI := Fintype.ofFinite V
  exact Matrix.det matrix

/-- The complete three-clause matrix-tree contract with the same literal
minor, physical tree weights, order-zero case and failed-period boundary. -/
structure StandardGammaDeterminantSpecification : Prop where
  trees : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    standardGammaDeterminant (gammaMinor nodes parents)=
      (gammaTreeSum nodes (0 : Fin (n+1)) (fun v => v ∈ parents) : Int)
  nonnegative : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    0 ≤ standardGammaDeterminant (gammaMinor nodes parents)
  forbidden : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    (∃ v, ¬ (nodes 0).fst ∣ (nodes v).fst) →
    standardGammaDeterminant (gammaMinor nodes parents)=0

end ReducibleFlow.Statement
