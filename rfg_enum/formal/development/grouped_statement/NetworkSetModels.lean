module
public import NetworkSeriesModels

/-! Literal anchored SET compilation. Finite divisor, phase and state
convolutions are explicit; S is bounded by the current mass, while residual
SET is strictly smaller. Empty private stock is exactly the UNIT base. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Returned S weight on a divided cycle inventory, with the full orbit
state and actual accumulated pole parity. -/
def networkStandardReturn (machine : NetworkRecognizer) (series : NetworkLookup machine)
    {slots : Nat} (length : Nat) (sizes : Fin (slots+1) → Nat)
    (exchange : Bool) (target : machine.State) : Nat :=
  networkReturnCell machine exchange (length+1) (fun state =>
    series (actualPermutationNumericProfile (returnCycleVertexListing sizes) (returnCyclePermutation sizes))
      (networkPoleParity exchange (length+1)) state) target

/-- Complete physical cycle census and divisor/phase kernel. The anchor is
an actual private vertex; every common positive divisor is tested. -/
def networkPeriodKernel (machine : NetworkRecognizer) (series : NetworkLookup machine)
    {V : Type} (vertices : FiniteListing V) (action : LabelIso V V) (anchor : V)
    (exchange : Bool) (target : machine.State) : Nat := by
  classical
  let census := electionSPPhysicalCycleCensus vertices action anchor
  exact ((finListing vertices.elements.length).elements.map (fun length =>
    if (∀ i, (length.val+1) ∣ census.snd.fst.val i) then
      (length.val+1)^census.fst * networkStandardReturn machine series length.val
        (electionSPDividedCycleSizes length.val census.snd.fst.val) exchange target else 0)).sum

/-- Anchored invariant subset, full parallel convolution, and the actual
complement profile. Empty stock has one realization in UNIT and no other. -/
def networkSetOperator (machine : NetworkRecognizer) (series sets : NetworkLookup machine)
    (profile : NumericCycleProfile) (exchange : Bool) (target : machine.State) : Nat := by
  classical
  exact if empty : numericCycleProfileWeight profile = 0 then
    if target = machine.unit then 1 else 0
  else
    let vertices := numericCycleProfileVertexListing profile
    let action := numericCycleProfilePermutation profile
    let anchor := electionSPNumericNonemptyProfileAnchor profile (Nat.pos_of_ne_zero empty)
    ((anchoredInvariantSelectionListing vertices action anchor).elements.map (fun selected : AnchoredInvariantSelection action anchor =>
      networkParallelConvolution machine
        (fun state => networkPeriodKernel machine series (subtypeListing vertices selected.val.val)
          (invariantSubsetPermutation action selected.val) ⟨anchor,selected.property⟩ exchange state)
        (fun state => sets (actualPermutationNumericProfile
          (subtypeListing vertices (fun v => ¬selected.val.val v))
          (invariantSubsetPermutation action (complementInvariantPredicate action selected.val))) exchange state)
        target)).sum

/-- S may return at the current mass, but never above it. -/
abbrev NetworkBoundedLookup (machine : NetworkRecognizer) (bound : Nat) :=
  (profile : NumericCycleProfile) → numericCycleProfileWeight profile ≤ bound → Bool → machine.State → Nat

/-- Total extension of the bounded S operand. -/
def networkExtendBounded (machine : NetworkRecognizer) (bound : Nat)
    (lookup : NetworkBoundedLookup machine bound) : NetworkLookup machine := by
  classical
  exact fun profile exchange state => if bounded : numericCycleProfileWeight profile ≤ bound then
    lookup profile bounded exchange state else 0

/-- SET compilation with bounded S and strictly smaller residual SET. -/
def networkGuardedSet (machine : NetworkRecognizer) (profile : NumericCycleProfile)
    (series : NetworkBoundedLookup machine (numericCycleProfileWeight profile))
    (sets : NetworkStrictLookup machine (numericCycleProfileWeight profile))
    (exchange : Bool) (target : machine.State) : Nat :=
  networkSetOperator machine (networkExtendBounded machine (numericCycleProfileWeight profile) series)
    (networkExtendStrict machine (numericCycleProfileWeight profile) sets) profile exchange target

end ReducibleFlow.Statement
