module
public import ElevenBarePackages

/-! The physical interpretation of the closed bare-series algebra.
Graph membership is specified by the actual pole-completion, separator,
promotion and survival predicates, not by the finite MSO classifier. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

/-- Explicit pole values avoid irrelevant source-local numeral helpers. -/
def bareFirst : Fin 2 := ⟨0,by decide⟩
def bareLast : Fin 2 := ⟨1,by decide⟩

/-- Fix each pole and apply the given permutation to private vertices. -/
def barePoleAction {V : Type} (action : LabelIso V V) :
    LabelIso (Sum (Fin 2) V) (Sum (Fin 2) V) where
  forward := Sum.map id action.forward
  backward := Sum.map id action.backward
  left_inverse := fun v => by cases v <;> simp [action.left_inverse]
  right_inverse := fun v => by cases v <;> simp [action.right_inverse]

/-- Add the prefix vertex, with exactly the two selected directed arcs. -/
def barePrefix {V : Type} (both : Bool) (edges : V→V→Prop) (first : V) :
    Option V→Option V→Prop
  | none,none => False
  | none,some v => v=first
  | some v,none => v=first ∧ both=true
  | some a,some b => edges a b

/-- The eleven physical query fibers, through the primitive eliminator. -/
def bareQuery (tag : Nat) (series promoteA promoteB survival : Bool) : BareClass→Prop :=
  ElectionOriginalElevenResidual.rec (motive := fun _=>Prop)
    (tag=2 ∧ promoteA=false ∧ series=false ∧ survival=false)
    (tag=2 ∧ promoteA=false ∧ series=true ∧ survival=false)
    (tag=2 ∧ promoteA=false ∧ series=true ∧ survival=true)
    (tag=2 ∧ promoteA=true)
    (tag=4 ∧ promoteB=false ∧ series=false ∧ survival=false)
    (tag=4 ∧ promoteB=false ∧ series=true ∧ survival=false)
    (tag=4 ∧ promoteB=false ∧ series=true ∧ survival=true)
    (tag=4 ∧ promoteB=true) (tag=10) (tag=12) (tag=14)

/-- Actual completion, promotion and survival tests, with no MSO code. -/
def bareResidualCondition {V : Type} (edges : Sum (Fin 2) V→Sum (Fin 2) V→Prop)
    (q : BareClass) : Prop :=
  let first := Sum.inl bareFirst
  let last := Sum.inl bareLast
  bareQuery
    (electionOriginalNetworkClosureTag (electionOriginalActualClosureSignature edges first last))
    (decide (∃ joint,¬Reach (deleteVertex (UndirectedSupport edges) (Sum.inr joint)) first last))
    (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (freshSinkRelation edges (fun v=>v=first)) none (some last) true true)))
    (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (barePrefix false edges first) none (some last) true true)))
    (decide (∃ forward backward : Bool,(forward=true ∨ backward=true) ∧
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (barePrefix true edges first) none (some last) forward backward))) q

/-- The nonempty connected branch domain, with no pole-to-pole arc. -/
def bareBranchCondition {V : Type} (edges : Sum (Fin 2) V→Sum (Fin 2) V→Prop) : Prop :=
  let first := Sum.inl bareFirst
  let last := Sum.inl bareLast
  let closure := electionOriginalPoleClosure edges first last true true
  Loopless edges ∧ RobustSupport closure (fun _=>True) ∧ NoK4Minor (UndirectedSupport closure) ∧
    Nonempty V ∧ Strong (fun a b=>edges (Sum.inr a) (Sum.inr b) ∨ edges (Sum.inr b) (Sum.inr a)) ∧
    ¬edges first last ∧ ¬edges last first

/-- Fixed physical two-terminal branches in one original residual class.
The two poles are fixed separately; only the private labels are permuted. -/
def barePhysicalCount {V : Type} (action : LabelIso V V) (q : BareClass) : Nat :=
  Nat.card {edges : Sum (Fin 2) V→Sum (Fin 2) V→Prop //
    bareBranchCondition edges ∧ transportedRelation (barePoleAction action) edges=edges ∧
      bareResidualCondition edges q}

/-- Extract one complete cycle inventory from the computed stock. -/
def bareCoefficient (bound : Nat) (q : BareClass) (profile : NumericCycleProfile) : Rat :=
  bareIteration bound (bound+3) q
    (fun word => if word=unrestrictedCycleProfileWord profile then 1 else 0)

/-- All positive containing orders, every residual and every private
cycle type, including the empty private inventory and overflow zeros. -/
structure BareGraphSpecification : Prop where
  algebra : BareAlgebraSpecification
  normalization : ∀ (V : Type) (vertices : FiniteListing V) (action : LabelIso V V)
    (profile : NumericCycleProfile), PermutationOrbitInventory vertices action=profile.multiplicity →
    ∀ bound, 0<bound → ∀ q, bareCoefficient bound q profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (barePhysicalCount action q : Int) (numericCycleCentralizerFactor profile) else 0
  coefficient : ∀ bound, 0<bound → ∀ (q : BareClass) (profile : NumericCycleProfile),
    bareCoefficient bound q profile =
      if numericCycleProfileWeight profile≤bound then
        mkRat (barePhysicalCount (numericCycleProfilePermutation profile) q : Int)
          (numericCycleCentralizerFactor profile) else 0
  compatible : ∀ first last, 0<first → 0<last → ∀ q profile,
    numericCycleProfileWeight profile≤first → numericCycleProfileWeight profile≤last →
      bareCoefficient first q profile=bareCoefficient last q profile

end ReducibleFlow.Statement
