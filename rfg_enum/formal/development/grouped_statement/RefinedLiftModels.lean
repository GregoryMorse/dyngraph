module
public import RefinedLiftPolynomialFormula
public import RefinedExitLiftPolynomials
public import MathlibAdapter

/-! Degree-resolved coverage formulas with literal physical edge populations.
Polynomial data are finite signed monomial expansions, not evaluation oracles.
Repeated monomials add their coefficients. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v w

/-- Every source emits an edge, every mandatory target is hit, and each
source has its specified physical degree. Free targets may be isolated. -/
def RowDegreeLift (R : Type u) (F : Type v) (M : Type w) (degree : R → Nat) :=
  {edges : R → Sum F M → Prop // (∀ r, ∃ t, edges r t) ∧
    (∀ m, ∃ r, edges r (.inr m)) ∧ ∀ r, Nat.card {t // edges r t} = degree r}

/-- Physical exit arcs point from child t to parent slot r. Every slot is
hit; settled children emit an edge, pass-through children may emit none. -/
def ExitDegreeLift (R : Type u) (T : Type v) (required : T → Prop) (degree : T → Nat) :=
  {edges : T → R → Prop // (∀ r, ∃ t, edges t r) ∧
    (∀ t, required t → ∃ r, edges t r) ∧ ∀ t, Nat.card {r // edges t r} = degree t}

/-- Add actual new exit degrees to the already accumulated physical degree.
This is an injective shift, not a replacement by total edge count. -/
def ShiftedExitDegreeLift (R : Type u) (T : Type v) (required : T → Prop)
    (base degree : T → Nat) :=
  {edges : T → R → Prop // (∀ r, ∃ t, edges t r) ∧
    (∀ t, required t → ∃ r, edges t r) ∧ ∀ t, base t + Nat.card {r // edges t r} = degree t}

/-- A free with zero physical non-return degree must take its own escape.
Other escapes are optional. The coordinate records the number taken. -/
def LiftEscapeChoices (F : Type v) (internal : F → Nat) (chosen : Nat) :=
  {escape : F → Bool // (∀ f, internal f = 0 → escape f = true) ∧
    Nat.card {f // escape f = true} = chosen}

/-- Both literal refined-lift polynomials count their full degree fibers.
Includes nonnegativity, individual-degree bounds, the binomial one-column
law and addition across disjoint physical target interfaces. -/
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

end ReducibleFlow.Statement
