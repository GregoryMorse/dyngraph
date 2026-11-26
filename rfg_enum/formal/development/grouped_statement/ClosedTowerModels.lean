module
public import CompactTowerLevel

/-! Complete two-stage numerical tower evaluation. All local level reads
call the closed recursive G producer, not cardinalities of graph families.
The remaining W continuation is itself closed by physical-size iteration. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

/-- Every bounded child size/mark count, with both entry colors explicitly. -/
def closedTowerChildren (plain marks : Nat) : List MarkedTowerNumericChildRow :=
  (List.range (plain+marks+1)).flatMap (fun size =>
    (List.range (marks+1)).flatMap (fun marked => [false,true].map (fun bit => (size,marked,bit))))

/-- Complete level key convolution, with every local coefficient computed by G. -/
def closedTowerKey {plain marks : Nat} (table : MarkedTowerNumericWTable)
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) : Nat :=
  populationSum (fun key : MarkedTowerOrderedNumericFullKey loop =>
    ((towerNamedCoefficient (markedTowerOrderedNumericParentSize loop) loop.sigma loop.children.length true key.1 key.2.val : Int)*
      towerSignatureConvolution table loop free proper depth hist
        (key.2.val-levelChildDegreeWordShots key.1)
        (markedTowerOrderedNumericFullKeySourceInputs loop key)).toNat)

def closedTowerTerm (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (loop : MarkedTowerNumericReturnedProfileLoop
      (size-marks-bitValue (!entry)+1) (marks-bitValue entry))
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if ∀ row ∈ loop.children,0<row.2.1 then
    markedTowerNumericWParentLabelFactor size marks entry loop.sigma loop.sing *
      closedTowerKey table loop (size-marks-(loop.sing+bitValue (!entry)))
        (marks-bitValue entry-loop.sigma) depth hist else 0

def closedTowerRaw (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (code : Nat×Nat×List MarkedTowerNumericChildRow) (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if valid : MarkedTowerReturnedArithmeticLoopCandidateValid
      (size-marks-bitValue (!entry)+1) (marks-bitValue entry) code then
    closedTowerTerm table size marks entry (markedTowerReturnedArithmeticLoopFromRaw ⟨code,valid⟩) depth hist else 0

def closedTowerNumerator (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (sigma arity sing depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((towerWords (closedTowerChildren
    (size-marks-bitValue (!entry)+1) (marks-bitValue entry)) arity).map
    (fun rows => if valid : MarkedTowerReturnedArithmeticLoopCandidateValid
        (size-marks-bitValue (!entry)+1) (marks-bitValue entry) (sing,sigma,rows) then
      closedTowerTerm table size marks entry (markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩)
        depth hist else 0)).sum

/-- All conserved row profiles and ordered label choices precede J! division. -/
def closedTowerStep (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if bitValue entry≤marks ∧ marks+bitValue (!entry)≤size then
    ((List.range (marks-bitValue entry+1)).map (fun sigma =>
      ((List.range (marks-bitValue entry+1)).map (fun arity =>
        ((List.range size).map (fun sing =>
          closedTowerNumerator table size marks entry sigma arity sing depth hist / arity.factorial)).sum)).sum)).sum
  else 0

def closedTowerFuel (fuel : Nat) : MarkedTowerNumericWTable :=
  Nat.rec (fun _ _ _ _ _ => 0) (fun _ prior => closedTowerStep prior) fuel

/-- Both the inner level evaluation and the outer W evaluation are closed. -/
def closedTowerW : MarkedTowerNumericWTable :=
  fun size marks entry depth hist => closedTowerFuel size size marks entry depth hist

def closedTowerRootCoefficient {plain proper : Nat} (loop : MarkedTowerNumericRootProfileLoop plain proper) : Nat :=
  populationSum (fun degrees : Fin loop.children.length → Fin (markedTowerOrderedNumericParentSize loop-1+1) =>
    towerRootLevelCoefficient (markedTowerOrderedNumericParentSize loop) loop.children.length loop.sigma degrees *
      (if ∀ row ∈ loop.children,0<row.2.1 then
        towerRootSignatureConvolution loop 0 (fun i => Fin.elim0 i) 0
          (fun i => ((degrees i).val,false))
          (fun size marks entry depth hist => (closedTowerW size marks entry depth hist : Int)) else 0).toNat)

def closedTowerRootNumerator (plain proper sigma arity sing : Nat) : Nat :=
  ((towerWords (closedTowerChildren plain proper) arity).map (fun rows =>
    if valid : MarkedTowerReturnedArithmeticLoopCandidateValid (plain+1) proper (sing,sigma,rows) then
      let loop := markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩
      markedTowerNumericRootOrderedAllocationFactor loop * closedTowerRootCoefficient loop else 0)).sum

/-- Fully numerical census of the original physical joint-core graphs. -/
def closedTowerCore (plain proper : Nat) : Nat :=
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (proper+1)).map (fun arity =>
      ((List.range (plain+1)).map (fun sing => closedTowerRootNumerator plain proper sigma arity sing / arity.factorial)).sum)).sum)).sum

structure ClosedTowerSpecification : Prop where
  recurrence : ∀ size marks entry depth hist,
    closedTowerW size marks entry depth hist=closedTowerStep closedTowerW size marks entry depth hist
  fuel : ∀ fuel size marks entry depth hist, size≤fuel →
    closedTowerFuel fuel size marks entry depth hist=closedTowerW size marks entry depth hist
  smaller : ∀ size marks entry, bitValue entry≤marks ∧ marks+bitValue (!entry)≤size →
    ∀ loop : MarkedTowerNumericReturnedProfileLoop (size-marks-bitValue (!entry)+1) (marks-bitValue entry),
      ∀ row ∈ loop.children,row.1<size
  returned : ∀ {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat),
    Nat.card (ClosedTowerReturnedStock vertices entry marks depth hist)=
      closedTowerW vertices.elements.length (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist
  core : ∀ {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop),
    Nat.card (TowerGraphs C header marks)=closedTowerCore
      (closedTowerPoolSize vertices header marks false) (closedTowerPoolSize vertices header marks true)
  rootDivisible : ∀ {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (sigma arity sing : Nat),
    let plain := closedTowerPoolSize vertices header marks false
    let proper := closedTowerPoolSize vertices header marks true
    sigma<proper+1 → arity<proper+1 → sing<plain+1 → closedTowerRootNumerator plain proper sigma arity sing % arity.factorial=0

end ReducibleFlow.Statement
