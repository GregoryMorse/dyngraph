module
public import GammaBoundaryPackages

/-! Literal reduced Laplacian and its complete positive-payload tree census. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

/-- Root 0 is deleted. Each allowed parent contributes its incoming weight
to the diagonal and the negative weight at its nonroot parent column.
Self-parent choices contribute zero; forbidden periods already have weight zero. -/
def gammaMinor {n : Nat} (nodes : Fin (n+1) → GammaNode)
    (parents : List (Fin (n+1))) (row column : Fin n) : Int :=
  (parents.map (fun parent =>
    if parent.val = row.val+1 then 0 else
      (if column = row then (gammaParentWeight (nodes parent) (nodes row.succ).fst : Int) else 0) -
      (if column.val+1 = parent.val then (gammaParentWeight (nodes parent) (nodes row.succ).fst : Int) else 0))).sum

/-- The exact determinant/tree identity on all positive physical payloads,
including order zero, nonnegativity and the failed-root-period zero. -/
structure GammaDeterminantSpecification : Prop where
  trees : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    gammaDeterminant (finListing n) (gammaMinor nodes parents) =
      (gammaTreeSum nodes (0 : Fin (n+1)) (fun v => v ∈ parents) : Int)
  nonnegative : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    0 ≤ gammaDeterminant (finListing n) (gammaMinor nodes parents)
  forbidden : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    (∃ v, ¬ (nodes 0).fst ∣ (nodes v).fst) →
    gammaDeterminant (finListing n) (gammaMinor nodes parents) = 0

end ReducibleFlow.Statement
