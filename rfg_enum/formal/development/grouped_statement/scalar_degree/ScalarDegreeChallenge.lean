module
public import Mathlib.Data.Finsupp.Basic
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
variable {A : Type u}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

end

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

def IntPrefixSum (n : Nat) (weight : Nat → Int) : Int :=
  ((finListing n).elements.map (fun i => weight i.val)).sum

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
section
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
def degreeColumnFactor (slots degree : Nat) (required : Bool) : Int :=
  if required=true → 0<degree then (slots.choose degree : Int) else 0


def degreeCoverKernel (free mandatory : Nat) (columns : List (Nat×Bool)) : Int :=
  IntPrefixSum (mandatory+1) (fun kept =>
    (mandatory.choose kept : Int)*(-1 : Int)^(mandatory-kept)*
      (columns.map (fun column => degreeColumnFactor (free+kept) column.1 column.2)).prod)

def scalarExitLift {R : Type u} {T : Type v}
    (rows : FiniteListing R) (targets : FiniteListing T) (required : T → Prop) (degree : T → Nat) : Int :=
  degreeCoverKernel 0 rows.elements.length
    (targets.elements.map (fun t => (degree t,decide (required t))))

def ScalarColumnFiber (R : Type u) (T : Type v) (target : T) (needed : Prop) (degree : T → Nat) :=
  {chosen : R → Prop // (needed → ∃ r, chosen r) ∧
    ∀ t, (if t=target then Nat.card {r // chosen r} else 0)=degree t}

def scalarRowLift {R : Type u} {F : Type v} {M : Type w}
    (rows : FiniteListing R) (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) : Int :=
  degreeCoverKernel free.elements.length mandatory.elements.length
    (rows.elements.map (fun r => (degree r,true)))

def scalarShiftedExitLift {R : Type u} {T : Type v}
    (rows : FiniteListing R) (targets : FiniteListing T) (required : T → Prop) (base degree : T → Nat) : Int :=
  if ∀ t, base t≤degree t then scalarExitLift rows targets required (fun t => degree t-base t) else 0


end

def RowDegreeLift (R : Type u) (F : Type v) (M : Type w) (degree : R → Nat) :=
  {edges : R → Sum F M → Prop // (∀ r, ∃ t, edges r t) ∧
    (∀ m, ∃ r, edges r (.inr m)) ∧ ∀ r, Nat.card {t // edges r t} = degree r}


def LiftEscapeChoices (F : Type v) (internal : F → Nat) (chosen : Nat) :=
  {escape : F → Bool // (∀ f, internal f = 0 → escape f = true) ∧
    Nat.card {f // escape f = true} = chosen}


def ExitDegreeLift (R : Type u) (T : Type v) (required : T → Prop) (degree : T → Nat) :=
  {edges : T → R → Prop // (∀ r, ∃ t, edges t r) ∧
    (∀ t, required t → ∃ r, edges t r) ∧ ∀ t, Nat.card {r // edges t r} = degree t}


def ShiftedExitDegreeLift (R : Type u) (T : Type v) (required : T → Prop)
    (base degree : T → Nat) :=
  {edges : T → R → Prop // (∀ r, ∃ t, edges t r) ∧
    (∀ t, required t → ∃ r, edges t r) ∧ ∀ t, base t + Nat.card {r // edges t r} = degree t}


section
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
structure ScalarRefinedLiftSpecification : Prop where
  rows : ∀ {R : Type u} {F : Type v} {M : Type w} (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat),
    scalarRowLift rows free mandatory degree=(Nat.card (RowDegreeLift R F M degree) : Int)
  exits : ∀ {R : Type u} {T : Type v} (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (degree : T → Nat),
    scalarExitLift rows targets required degree=(Nat.card (ExitDegreeLift R T required degree) : Int)
  shifted : ∀ {R : Type u} {T : Type v} (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (base degree : T → Nat),
    scalarShiftedExitLift rows targets required base degree=(Nat.card (ShiftedExitDegreeLift R T required base degree) : Int)
  column : ∀ {R : Type u} {T : Type v} (rows : FiniteListing R) (t : T)
    (needed : Prop) (degree : T → Nat),
    (Nat.card (ScalarColumnFiber R T t needed degree) : Int)=
      if (∀ other, other≠t → degree other=0) ∧ (needed → 0<degree t)
      then (rows.elements.length.choose (degree t) : Int) else 0
  bound : ∀ {R : Type u} {F : Type v} {M : Type w} (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) (r : R),
    free.elements.length+mandatory.elements.length<degree r → scalarRowLift rows free mandatory degree=0
  add : ∀ {R : Type u} {F : Type v} {M : Type w} (free : FiniteListing F) (mandatory : FiniteListing M)
    (edges : R → Sum F M → Prop) (r : R), Nat.card {t // edges r t}=
      Nat.card {t // edges r (.inl t)}+Nat.card {t // edges r (.inr t)}
  escapes : ∀ {F : Type v} (frees : FiniteListing F) (internal : F → Nat) (chosen : Nat),
    Nat.card (LiftEscapeChoices F internal chosen)=
      if Nat.card {f // internal f=0}≤chosen then
        (frees.elements.length-Nat.card {f // internal f=0}).choose
          (chosen-Nat.card {f // internal f=0}) else 0

theorem scalar_refined_lift_package : ScalarRefinedLiftSpecification.{u,v,w} := by sorry

end

end ReducibleFlow.Statement
