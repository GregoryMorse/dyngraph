module
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
universe u v w

section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
section
variable {V : Type u}
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v


def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

end

section
variable {A : Type u}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

end

noncomputable def electionT2ActualRetainedNonrootWord {N : Type} (vertices : FiniteListing N)
    (root : N) (excluded : N→Prop) : List N := by
  classical
  exact vertices.elements.filter (fun v => decide (v≠root ∧ ¬excluded v))

def electionT2EqSourceTreeTupleNodes (root : Nat×List Nat) (retained excluded : List (Nat×List Nat)) :
    Fin (retained.length+excluded.length+1)→Nat×List Nat :=
  fun i => (root::(retained++excluded))[i.val]'(by
    have bound:=i.isLt
    simp only [List.length_cons,List.length_append]
    omega)

noncomputable def electionT2ActualExcludedWord {N : Type} (vertices : FiniteListing N)
    (excluded : N→Prop) : List N := by
  classical
  exact vertices.elements.filter (fun v => decide (excluded v))

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
abbrev GammaNode := Nat × List Nat


def gammaParentWeight (parent : GammaNode) (childPeriod : Nat) : Nat :=
  if childPeriod % parent.fst = 0 then
    parent.fst * (2 ^ (parent.snd.map (fun d => Nat.gcd d (childPeriod / parent.fst))).sum - 1)
  else 0


def gammaMinor {n : Nat} (nodes : Fin (n+1) → GammaNode)
    (parents : List (Fin (n+1))) (row column : Fin n) : Int :=
  (parents.map (fun parent =>
    if parent.val = row.val+1 then 0 else
      (if column = row then (gammaParentWeight (nodes parent) (nodes row.succ).fst : Int) else 0) -
      (if column.val+1 = parent.val then (gammaParentWeight (nodes parent) (nodes row.succ).fst : Int) else 0))).sum


def standardGammaDeterminant {V : Type} [Finite V] (matrix : V → V → Int) : Int := by
  letI := Fintype.ofFinite V
  exact Matrix.det matrix


def populationProduct {A : Type u} [Finite A] {R : Type v} [CommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∏ a, weight a

def gammaTreeWeight {V : Type} [Finite V] (nodes : V → GammaNode)
    (root : V) (parent : V → V) : Nat :=
  populationProduct (fun child : {v : V // v ≠ root} =>
    gammaParentWeight (nodes (parent child.val)) (nodes child.val).fst)


abbrev GammaTree (V : Type) (root : V) (allowed : V → Prop) :=
  {parent : V → V // parent root = root ∧
    Acyclic (fun a b => b ≠ root ∧ a = parent b) ∧
    Flow (fun a b => b ≠ root ∧ a = parent b) root ∧
    ∀ child, child ≠ root → allowed (parent child)}


def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

def gammaTreeSum {V : Type} [Finite V] (nodes : V → GammaNode)
    (root : V) (allowed : V → Prop) : Nat :=
  populationSum (fun tree : GammaTree V root allowed => gammaTreeWeight nodes root tree.val)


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

theorem standard_gamma_determinant_package : StandardGammaDeterminantSpecification := by sorry

abbrev GammaChoice (V : Type) := (root : V) × ({v : V // v ≠ root} → Prop)

def gammaExcluded {V : Type} (choice : GammaChoice V) (v : V) : Prop :=
  ∃ w : {v : V // v ≠ choice.fst}, w.val = v ∧ ¬ choice.snd w


theorem standard_gamma_block_determinant {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V)
    (periods : ∀ v, 0 < (nodes v).fst) (payloads : ∀ v d, d ∈ (nodes v).snd → 0 < d) :
    let retained := (electionT2ActualRetainedNonrootWord vertices choice.fst (gammaExcluded choice)).map nodes
    let absent := (electionT2ActualExcludedWord vertices (gammaExcluded choice)).map nodes
    standardGammaDeterminant
      (gammaMinor (electionT2EqSourceTreeTupleNodes (nodes choice.fst) retained absent)
        ((List.finRange (retained.length+absent.length+1)).take (retained.length+1)))=
      (gammaTreeSum nodes choice.fst (fun v => ¬gammaExcluded choice v) : Int) := by sorry

end ReducibleFlow.Statement
