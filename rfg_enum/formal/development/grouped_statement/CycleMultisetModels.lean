module
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-! Ordinary cycle inventories for the shared counting interface.
Repeated cycle lengths are retained, rather than represented by a bounded
coordinate record. In particular, `powerset` below retains its multiplicities.
-/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement

/-- A permutation cycle inventory is a multiset of positive cycle lengths. -/
abbrev CycleInventory := Multiset ℕ+

/-- Number of permuted vertices, as opposed to the number of cycles `p.card`. -/
def cycleInventoryMass (p : CycleInventory) : Nat := (p.map PNat.val).sum

/-- Sum over subsets of the actual cycles. Equal lengths give binomial multiplicity. -/
def cycleSubsetSum (p : CycleInventory) (weight : CycleInventory → Int) : Int :=
  (p.powerset.map weight).sum

/-- Number of invariant directed cross-edge orbits between disjoint inventories. -/
def cycleEdgeOrbits (p q : CycleInventory) : Nat :=
  (p.map fun a => (q.map fun b => Nat.gcd a.val b.val).sum).sum

/-- Centralizer order of a permutation with this cycle inventory. -/
def cycleCentralizer (p : CycleInventory) : Nat :=
  (p.map PNat.val).prod * (p.dedup.map fun a => (p.count a).factorial).prod

end ReducibleFlow.Statement
