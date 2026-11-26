module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
section
universe u w
variable {R : Type u} {A : Type w}
abbrev DegreePolynomial (R : Type u) := List ((R → Nat) × Int)

def degreePolynomialSum (polynomials : List (DegreePolynomial R)) : DegreePolynomial R :=
  polynomials.flatMap id

end

section
universe u w
variable {A : Type u} {B : Type w}
def predicateCandidates : List A → List (A → Prop)
  | [] => [fun _ => False]
  | a :: xs =>
      (predicateCandidates xs).map (fun P v => v = a ∨ P v) ++
      (predicateCandidates xs).map (fun P v => v ≠ a ∧ P v)

end

section

def AlternatingSign (n : Nat) : Int := (-1 : Int) ^ n

end

section
universe u w q
variable {R : Type u} {A : Type w} {B : A → Type q}
def degreeMonomialProduct (first second : (R → Nat) × Int) : (R → Nat) × Int :=
  (fun r => first.fst r + second.fst r, first.snd * second.snd)


def degreePolynomialMultiply (first second : DegreePolynomial R) : DegreePolynomial R :=
  second.flatMap (fun term => first.map (fun other => degreeMonomialProduct other term))

def degreePolynomialOne (R : Type u) : DegreePolynomial R := [(fun _ => 0, 1)]

def degreePolynomialProduct : List (DegreePolynomial R) → DegreePolynomial R
  | [] => degreePolynomialOne R
  | polynomial :: polynomials => degreePolynomialMultiply polynomial (degreePolynomialProduct polynomials)

end

section
universe u w
variable {A : Type u} {B : Type w}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

end

section
universe u
variable {R : Type u}
noncomputable def degreeSourceLinearFactor (r : R) : DegreePolynomial R :=
  [(fun _ => 0, 1), (fun other => if other = r then 1 else 0, 1)]

noncomputable def sourceLinearDegreePolynomial (rows : FiniteListing R) : DegreePolynomial R :=
  degreePolynomialProduct (rows.elements.map degreeSourceLinearFactor)

end

section
universe u w q
variable {R : Type u} {T : Type w} {F : Type w} {M : Type q}
noncomputable def allowedSourceDegreeExtend (selected : R → Prop)
    (profile : {r // selected r} → Nat) : R → Nat :=
  fun r => if member : selected r then profile ⟨r, member⟩ else 0

end

section
universe u w
variable {R : Type u} {A : Type w}
def degreePolynomialScale (scalar : Int) (polynomial : DegreePolynomial R) : DegreePolynomial R :=
  polynomial.map (fun term => (term.fst, scalar * term.snd))

end

section
universe u
variable {R : Type u}
def degreePolynomialSubtractOne (polynomial : DegreePolynomial R) : DegreePolynomial R :=
  polynomial ++ degreePolynomialScale (-1) (degreePolynomialOne R)

end

section
universe u
variable {V : Type u}
noncomputable def selectionSize (labels : List V) (selected : V → Prop) : Nat := by
  classical
  exact (labels.filter (fun v => decide (selected v))).length

noncomputable def subtypeVertices (S : V → Prop) (vertices : List V) :
    List {v : V // S v} := by
  classical
  exact vertices.filterMap (fun v => if h : S v then some ⟨v, h⟩ else none)

end

section
universe u w
variable {A : Type u} {B : Type w}
noncomputable def uniqueList (xs : List A) : List A := by
  classical
  exact xs.foldr (fun a tail => if a ∈ tail then tail else a :: tail) []

theorem uniqueList_nodup (xs : List A) : (uniqueList xs).Nodup := by sorry

end

section
universe u w q
variable {R : Type u} {A : Type w} {B : A → Type q}
def degreePolynomialPower (polynomial : DegreePolynomial R) : Nat → DegreePolynomial R
  | 0 => degreePolynomialOne R
  | n + 1 => degreePolynomialMultiply polynomial (degreePolynomialPower polynomial n)

end

section
universe u w q
variable {R : Type u} {S : Type w} {A : Type q}
def degreePolynomialMapProfile (transform : (R → Nat) → S → Nat)
    (polynomial : DegreePolynomial R) : DegreePolynomial S :=
  polynomial.map (fun term => (transform term.fst, term.snd))

end

section
universe u w
variable {R : Type u} {T : Type w}
def exitLiftAddBase (base : T → Nat) (increments : T → Nat) : T → Nat :=
  fun t => base t + increments t

end

section
universe u w
variable {R : Type u} {A : Type w}
noncomputable def degreePolynomialCoefficient (polynomial : DegreePolynomial R)
    (degree : R → Nat) : Int :=
  (polynomial.map (fun term => if term.fst = degree then term.snd else 0)).sum

def degreeFamilyPolynomial (labels : List A) (degree : A → R → Nat) : DegreePolynomial R :=
  labels.map (fun a => (degree a, 1))

end

section
universe u w
variable {R : Type u} {T : Type w}
noncomputable def targetColumnChoiceDegree (rows : FiniteListing R) (t : T) (chosen : R → Prop) : T → Nat :=
  fun other => if other = t then selectionSize rows.elements chosen else 0

abbrev RequiredColumnChoice (R : Type u) (needed : Prop) :=
  {chosen : R → Prop // needed → ∃ r, chosen r}

end

section
universe u w
variable {A : Type u} {B : Type w}
theorem mem_uniqueList {a : A} {xs : List A} : a ∈ uniqueList xs ↔ a ∈ xs := by sorry

noncomputable def listingFromCover (xs : List A) (complete : ∀ a, a ∈ xs) : FiniteListing A :=
  ⟨uniqueList xs, uniqueList_nodup xs, fun a => mem_uniqueList.mpr (complete a)⟩

end

section
universe u
variable {V : Type u}
theorem subtypeVertices_complete {S : V → Prop} (vertices : List V)
    (cover : ∀ v, S v → v ∈ vertices) :
    ∀ w : {v : V // S v}, w ∈ subtypeVertices S vertices := by sorry

end

section
universe u w
variable {A : Type u} {B : Type w}
noncomputable def subtypeListing (listing : FiniteListing A) (P : A → Prop) :
    FiniteListing {a // P a} :=
  listingFromCover (subtypeVertices P listing.elements)
    (subtypeVertices_complete listing.elements (fun a _ => listing.complete a))

end

section
universe u w q
variable {R : Type u} {F : Type w} {M : Type q}
noncomputable def displayedRefinedLiftPolynomial (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) : DegreePolynomial R :=
  degreePolynomialSum ((predicateCandidates rows.elements).map (fun selected =>
    degreePolynomialScale (AlternatingSign (rows.elements.length - selectionSize rows.elements selected))
      (degreePolynomialMapProfile (allowedSourceDegreeExtend selected) (degreePolynomialMultiply
        (degreePolynomialPower (sourceLinearDegreePolynomial (subtypeListing rows selected)) free.elements.length)
        (degreePolynomialPower (degreePolynomialSubtractOne
          (sourceLinearDegreePolynomial (subtypeListing rows selected))) mandatory.elements.length)))))

end

section
universe u w
variable {A : Type u} {B : Type w}
theorem predicateCandidates_complete (xs : List A) (P : A → Prop)
    (supported : ∀ a, P a → a ∈ xs) : P ∈ predicateCandidates xs := by sorry

noncomputable def predicateListing (vertices : List A) (complete : ∀ a, a ∈ vertices) :
    FiniteListing (A → Prop) :=
  listingFromCover (predicateCandidates vertices)
    (fun P => predicateCandidates_complete vertices P (fun a _ => complete a))

end

section
universe u w
variable {R : Type u} {T : Type w}
noncomputable def requiredColumnChoiceListing (rows : FiniteListing R) (needed : Prop) :
    FiniteListing (RequiredColumnChoice R needed) :=
  subtypeListing (predicateListing rows.elements rows.complete) _

noncomputable def requiredTargetColumnPolynomial (rows : FiniteListing R) (t : T) (needed : Prop) :
    DegreePolynomial T :=
  degreeFamilyPolynomial (requiredColumnChoiceListing rows needed).elements
    (fun chosen => targetColumnChoiceDegree rows t chosen.val)

noncomputable def refinedExitLiftPolynomial (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) : DegreePolynomial T :=
  degreePolynomialSum ((predicateCandidates rows.elements).map (fun selected =>
    degreePolynomialScale (AlternatingSign (rows.elements.length - selectionSize rows.elements selected))
      (degreePolynomialProduct (targets.elements.map
        (fun t => requiredTargetColumnPolynomial (subtypeListing rows selected) t (required t))))))

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
section
universe u v w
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


structure RefinedLiftSpecification : Prop where
  rows : ∀ {R : Type u} {F : Type v} {M : Type w} (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat),
    degreePolynomialCoefficient (displayedRefinedLiftPolynomial rows free mandatory) degree =
      (Nat.card (RowDegreeLift R F M degree) : Int)
  exits : ∀ {R : Type u} {T : Type v} (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (degree : T → Nat),
    degreePolynomialCoefficient (refinedExitLiftPolynomial rows targets required) degree =
      (Nat.card (ExitDegreeLift R T required degree) : Int)
  shifted : ∀ {R : Type u} {T : Type v} (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (base degree : T → Nat),
    degreePolynomialCoefficient
      (degreePolynomialMapProfile (exitLiftAddBase base) (refinedExitLiftPolynomial rows targets required)) degree =
      (Nat.card (ShiftedExitDegreeLift R T required base degree) : Int)
  column : ∀ {R : Type u} {T : Type v} (rows : FiniteListing R) (t : T)
    (needed : Prop) (degree : T → Nat),
    degreePolynomialCoefficient (requiredTargetColumnPolynomial rows t needed) degree =
      if (∀ other, other ≠ t → degree other = 0) ∧ (needed → 0 < degree t)
      then (rows.elements.length.choose (degree t) : Int) else 0
  bound : ∀ {R : Type u} {F : Type v} {M : Type w} (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) (r : R),
    free.elements.length + mandatory.elements.length < degree r →
      degreePolynomialCoefficient (displayedRefinedLiftPolynomial rows free mandatory) degree = 0
  add : ∀ {R : Type u} {F : Type v} {M : Type w} (free : FiniteListing F) (mandatory : FiniteListing M)
    (edges : R → Sum F M → Prop) (r : R), Nat.card {t // edges r t} =
      Nat.card {t // edges r (.inl t)} + Nat.card {t // edges r (.inr t)}
  escapes : ∀ {F : Type v} (frees : FiniteListing F) (internal : F → Nat) (chosen : Nat),
    Nat.card (LiftEscapeChoices F internal chosen) =
      if Nat.card {f // internal f = 0} ≤ chosen then
        (frees.elements.length - Nat.card {f // internal f = 0}).choose
          (chosen - Nat.card {f // internal f = 0}) else 0

theorem refined_lift_package : RefinedLiftSpecification.{u, v, w} := by sorry

end

end ReducibleFlow.Statement
