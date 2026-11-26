module
public import CountingModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Unrooted isomorphism classes of loopless unique-entry-edge graphs. -/
def ueeSetoid (V : Type) : Setoid {E : V → V → Prop // Loopless E ∧ ElectionOriginalUniqueEntryEdge E} where
  r := fun first second => Nonempty (GraphIso first.val second.val)
  iseqv := ⟨fun graph => ⟨GraphIso.refl graph.val⟩,
    fun ⟨iso⟩ => ⟨iso.symm⟩,fun ⟨first⟩ ⟨second⟩ => ⟨first.trans second⟩⟩
def ueeRooted (n : Nat) : Rat := Nat.card (Quotient (rootedFamilySetoid (Sum.inl () : Sum Unit (Fin n))
  (fun E => Loopless E ∧ ElectionOriginalUniqueEntryEdge E)))
def ueeUnrooted (n : Nat) : Rat :=
  Nat.card {graph : Quotient (ueeSetoid (Fin n)) // Nonempty (Fin n)}
/-- Coefficient recursion for a quotient by a unit-constant series. -/
def sQuotient (den num : RationalSeries) : RationalSeries
  | 0 => num 0
  | n+1 => num (n+1)-((List.finRange (n+1)).map (fun i => den (i.val+1)*sQuotient den num (n-i.val))).sum
termination_by n => n
decreasing_by omega
def sLog (content : RationalSeries) : RationalSeries
  | 0 => 0
  | n+1 => content (n+1)-mkRat 1 (n+1)*((List.finRange n).map (fun i =>
      (i.val+1 : Nat)*sLog content (i.val+1)*content (n-i.val))).sum
termination_by n => n
decreasing_by omega
def eulerTrace (content : RationalSeries) : RationalSeries := fun n =>
  ((List.finRange n).map (fun i => if n%(i.val+1)=0 then mkRat 1 (i.val+1)*content (n/(i.val+1)) else 0)).sum
def phi (n : Nat) : Nat := ((List.range n).map (fun i => if Nat.gcd (i+1) n=1 then 1 else 0)).sum
def adams (period : Nat) (content : RationalSeries) : RationalSeries :=
  fun degree => if period∣degree then content (degree/period) else 0
def oneMinus (rooted : RationalSeries) : RationalSeries := fun n => sOne n-sShift rooted n
def rootedUEEOperator (rooted : RationalSeries) : RationalSeries :=
  sExp (eulerTrace (sProduct (sShift rooted) (sQuotient (oneMinus rooted) sOne)))
/-- Unrooted cycle construction and its dissymmetry correction. -/
def unrootedUEEOperator (rooted : RationalSeries) : RationalSeries :=
  let child := sShift rooted
  fun degree => ((List.finRange degree).map (fun i => (phi (i.val+1) : Rat)*mkRat 1 (i.val+1)*
    sLog (sQuotient (fun mass => sOne mass-adams (i.val+1) child mass) sOne) degree)).sum-
      sProduct child (sProduct child (sQuotient (fun mass => sOne mass-child mass) sOne)) degree

end ReducibleFlow.Statement
