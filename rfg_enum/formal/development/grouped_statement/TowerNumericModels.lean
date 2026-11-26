module
public import TowerLevelModels
public import TowerPopulationModels
public import TowerOriginalRawWholeSourceCallerPart05

/-! The exact numeric tower functional with literal level populations.
All recursive reads are closed by physical-size iteration. The numeric
program retains full exit histograms, ordered label pools and group division. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

/-- All ordered words of the requested length, by elementary Nat recursion.
No implementation-generated recursion matcher enters the statement. -/
def towerWords {A : Type} (alphabet : List A) (length : Nat) : List (List A) :=
  Nat.rec [[]] (fun _ prior => alphabet.flatMap (fun a => prior.map (fun rest => a::rest))) length

/-- Prefix shooters are free for this level; last-stratum shooters are
mandatory. The child's recorded return bit must match a positive prefix. -/
def towerSignatureLift {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (depth : Nat) (inputs : Fin loop.children.length → Nat×Bool)
    (signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth) (i : Fin loop.children.length) : Int :=
  let signature := fun j => (signatures i j).val
  let prefixTotal := markedTowerFullExitSignaturePrefix depth signature
  if (0 < prefixTotal ↔ (inputs i).2=true) then
    standaloneSelfcoreLift (inputs i).1 prefixTotal (signature (Fin.last depth)) else 0

/-- Sum over all independently bounded child histograms. The residual hard
histogram and every child keep their exact remaining label populations. -/
def towerSignatureConvolution {plain marks : Nat} (table : MarkedTowerNumericWTable)
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) (hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) : Int :=
  populationSum (fun signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth =>
    (markedTowerOrderedNumericSignatureHardResidual loop depth hist hard signatures : Int)*
      markedTowerNumericChildRemainingPoolProduct (finListing loop.children.length).elements free proper
        (markedTowerNumericReturnedProfileRow loop) (fun i =>
          let row := markedTowerNumericReturnedProfileRow loop i
          (((if row.2.2 then row.2.1 else 1)*
            table row.1 row.2.1 row.2.2 (depth+1) (fun j => (signatures i j).val) : Nat) : Int)*
            towerSignatureLift loop depth inputs signatures i))

/-- Every full degree/return key contributes its actual named level fiber. -/
def towerNumericKeyCoefficient {plain marks : Nat} (table : MarkedTowerNumericWTable)
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) : Nat :=
  populationSum (fun key : MarkedTowerOrderedNumericFullKey loop =>
    ((towerLevelCoefficient (markedTowerOrderedNumericParentSize loop) loop.sigma loop.children.length true key.1 key.2.val : Int)*
      towerSignatureConvolution table loop free proper depth hist
        (key.2.val-levelChildDegreeWordShots key.1)
        (markedTowerOrderedNumericFullKeySourceInputs loop key)).toNat)

/-- Own labels and the designated entry are chosen before ordered children. -/
def towerNumericTerm (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (loop : MarkedTowerNumericReturnedProfileLoop
      (size-marks-bitValue (!entry)+1) (marks-bitValue entry))
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if ∀ row ∈ loop.children,0<row.2.1 then
    markedTowerNumericWParentLabelFactor size marks entry loop.sigma loop.sing *
      towerNumericKeyCoefficient table loop (size-marks-(loop.sing+bitValue (!entry)))
        (marks-bitValue entry-loop.sigma) depth hist else 0

/-- Keep every bounded raw child word, rejecting exactly the conservation
or physical-entry failures rather than selecting an empirical shortlist. -/
def towerNumericRawTerm (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (code : Nat × Nat × List MarkedTowerNumericChildRow) (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if valid : MarkedTowerReturnedArithmeticLoopCandidateValid
      (size-marks-bitValue (!entry)+1) (marks-bitValue entry) code then
    towerNumericTerm table size marks entry (markedTowerReturnedArithmeticLoopFromRaw ⟨code,valid⟩) depth hist else 0

/-- Ordered numerator; division is applied only after accumulating this sum. -/
def towerNumericNumerator (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (sigma arity sing depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((towerWords (markedTowerReturnedArithmeticChildCandidates
    (size-marks-bitValue (!entry)+1) (marks-bitValue entry)) arity).map
      (fun rows => towerNumericRawTerm table size marks entry (sing,sigma,rows) depth hist)).sum

/-- The complete W step, including invalid states and all zero coefficients. -/
def towerNumericStep (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if bitValue entry≤marks ∧ marks+bitValue (!entry)≤size then
    ((List.range (marks-bitValue entry+1)).map (fun sigma =>
      ((List.range (marks-bitValue entry+1)).map (fun arity =>
        ((List.range size).map (fun sing =>
          towerNumericNumerator table size marks entry sigma arity sing depth hist / arity.factorial)).sum)).sum)).sum
  else 0

/-- Every recursive operand is a strictly smaller physical child. -/
def towerNumericFuel (fuel : Nat) : MarkedTowerNumericWTable :=
  Nat.rec (fun _ _ _ _ _ => 0) (fun _ prior => towerNumericStep prior) fuel

/-- The physical size supplies a uniform adequate iteration depth. -/
def towerNumericW : MarkedTowerNumericWTable :=
  fun size marks entry depth hist => towerNumericFuel size size marks entry depth hist

/-- At the root all label groups have already been allocated; only the
child entry designation, hard residual and complete lift product remain. -/
def towerRootSignatureConvolution {plain proper : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain proper) (depth : Nat) (hist : Fin depth → Nat)
    (hard : Nat) (inputs : Fin loop.children.length → Nat×Bool)
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) : Int :=
  populationSum (fun signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth =>
    ((finListing loop.children.length).elements.map (fun i =>
      let row := markedTowerNumericReturnedProfileRow loop i
      ((if row.2.2 then row.2.1 else 1 : Nat) : Int)*
        table row.1 row.2.1 row.2.2 (depth+1) (fun j => (signatures i j).val))).prod *
      ((markedTowerOrderedNumericSignatureHardResidual loop depth hist hard signatures : Int)*
        ((finListing loop.children.length).elements.map (towerSignatureLift loop depth inputs signatures)).prod))

/-- Root degree keys are all included; zero coefficients require no pruning. -/
def towerNumericRootCoefficient {plain proper : Nat} (loop : MarkedTowerNumericRootProfileLoop plain proper) : Nat :=
  populationSum (fun degrees : Fin loop.children.length → Fin (markedTowerOrderedNumericParentSize loop-1+1) =>
    towerRootCoefficient (markedTowerOrderedNumericParentSize loop) loop.children.length loop.sigma degrees *
      (if ∀ row ∈ loop.children,0<row.2.1 then
        towerRootSignatureConvolution loop 0 (fun i => Fin.elim0 i) 0
          (fun i => ((degrees i).val,false))
          (fun size marks entry depth hist => (towerNumericW size marks entry depth hist : Int)) else 0).toNat)

/-- The complete root numerator retains both physical color pools. -/
def towerNumericRootNumerator (plain proper sigma arity sing : Nat) : Nat :=
  ((towerWords (markedTowerReturnedArithmeticChildCandidates plain proper) arity).map (fun rows =>
    if valid : MarkedTowerRootArithmeticLoopCandidateValid plain proper (sing,sigma,rows) then
      let loop := markedTowerRootArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩
      markedTowerNumericRootOrderedAllocationFactor loop * towerNumericRootCoefficient loop else 0)).sum

/-- The closed scalar root census; each whole ordered group is divided by J!. -/
def towerNumericCore (plain proper : Nat) : Nat :=
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (proper+1)).map (fun arity =>
      ((List.range (plain+1)).map (fun sing => towerNumericRootNumerator plain proper sigma arity sing / arity.factorial)).sum)).sum)).sum

/-- Explicit recurrence correctness and original physical graph census. -/
structure TowerNumericSpecification : Prop where
  recurrence : ∀ size marks entry depth hist,
    towerNumericW size marks entry depth hist=towerNumericStep towerNumericW size marks entry depth hist
  fuel : ∀ fuel size marks entry depth hist, size≤fuel →
    towerNumericFuel fuel size marks entry depth hist=towerNumericW size marks entry depth hist
  smaller : ∀ size marks entry,
    bitValue entry≤marks ∧ marks+bitValue (!entry)≤size →
    ∀ loop : MarkedTowerNumericReturnedProfileLoop (size-marks-bitValue (!entry)+1) (marks-bitValue entry),
      ∀ row ∈ loop.children,row.1<size
  returned : ∀ {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat),
    Nat.card (MarkedTowerOriginalMixedEntrySignatureStock vertices entry marks depth hist)=
      towerNumericW vertices.elements.length (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist
  core : ∀ {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop),
    Nat.card (TowerGraphs C header marks)=towerNumericCore
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length
  rootDivisible : ∀ {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma arity sing : Nat),
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    sigma<proper+1 → arity<proper+1 → sing<plain+1 →
      towerNumericRootNumerator plain proper sigma arity sing % arity.factorial=0

end ReducibleFlow.Statement
