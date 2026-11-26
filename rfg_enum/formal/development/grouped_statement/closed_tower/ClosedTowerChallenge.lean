module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
universe q u v w

section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
def bitValue : Bool → Nat
  | false => 0
  | true => 1

abbrev MarkedTowerNumericChildRow := Nat × Nat × Bool

structure MarkedTowerNumericReturnedProfileLoop (plain marks : Nat) where
  sing : Nat
  sigma : Nat
  children : List MarkedTowerNumericChildRow
  plainTotal : sing+1+(children.map (fun row => row.1-row.2.1)).sum=plain
  markTotal : sigma+(children.map (fun row => row.2.1)).sum=marks
  guards : ∀ row ∈ children,2≤row.1 ∧ bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1

def Binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => Binomial n k + Binomial n (k + 1)

def numericSequentialMultinomial : Nat → List Nat → Nat
  | _, [] => 1
  | total, first :: rest =>
      Binomial total first * numericSequentialMultinomial (total - first) rest

abbrev MarkedTowerNumericRootProfileLoop (plain marks : Nat) :=
  MarkedTowerNumericReturnedProfileLoop (plain+1) marks

def markedTowerNumericRootOrderedAllocationFactor {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) : Nat :=
  Binomial plain loop.sing *
    numericSequentialMultinomial (plain-loop.sing) (loop.children.map (fun row => row.1-row.2.1)) *
    (Binomial marks loop.sigma *
      numericSequentialMultinomial (marks-loop.sigma) (loop.children.map (fun row => row.2.1)))

def MarkedTowerReturnedArithmeticLoopCandidateValid (plain marks : Nat)
    (candidate : Nat×Nat×List MarkedTowerNumericChildRow) : Prop :=
  candidate.1+1+(candidate.2.2.map (fun row => row.1-row.2.1)).sum=plain ∧
  candidate.2.1+(candidate.2.2.map (fun row => row.2.1)).sum=marks ∧
  ∀ row ∈ candidate.2.2,2≤row.1 ∧ bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1

def markedTowerReturnedArithmeticLoopFromRaw {plain marks : Nat}
    (code : {candidate : Nat×Nat×List MarkedTowerNumericChildRow //
      MarkedTowerReturnedArithmeticLoopCandidateValid plain marks candidate}) :
    MarkedTowerNumericReturnedProfileLoop plain marks :=
  ⟨code.val.1,code.val.2.1,code.val.2.2,code.property.1,code.property.2.1,code.property.2.2⟩

abbrev MarkedTowerNumericWTable := ∀ _size _marks : Nat,Bool → (depth : Nat) → (Fin depth → Nat) → Nat

def markedTowerNumericWParentLabelFactor (size marks : Nat) (entryMarked : Bool) (sigma sing : Nat) : Nat :=
  Binomial (size-marks) (sing+bitValue (!entryMarked))*
    Binomial (marks-bitValue entryMarked) sigma*(if entryMarked then 1 else sing+1)

abbrev LevelBoundedDegreeShot (k : Nat) := Fin (k + 1) × Bool

abbrev LevelChildDegreeWord (parentSize chi : Nat) := Fin chi → LevelBoundedDegreeShot parentSize

def markedTowerOrderedNumericParentSize {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) : Nat :=
  loop.sing+loop.sigma+loop.children.length+1

abbrev MarkedTowerOrderedNumericFullKey {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :=
  LevelChildDegreeWord (markedTowerOrderedNumericParentSize loop) loop.children.length ×
    Fin (markedTowerOrderedNumericParentSize loop+1)

def markedTowerOrderedNumericFullKeySourceInputs {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (key : MarkedTowerOrderedNumericFullKey loop)
    (i : Fin loop.children.length) : Nat×Bool :=
  ((key.1 i).1.val-bitValue (key.1 i).2,(key.1 i).2)


theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

abbrev LevelFiniteRefinedKey (k childBudget : Nat) :=
  LevelBoundedDegreeShot k × ((LevelBoundedDegreeShot k → Fin (childBudget + 1)) × Fin (k + 1))

def levelFiniteFullChildHistogram {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi)
    (tag : LevelBoundedDegreeShot parentSize) : Nat :=
  if feasible : bitValue tag.2 ≤ tag.1.val then
    (key.2.1 (⟨tag.1.val - bitValue tag.2, by have bound := tag.1.isLt; omega⟩, tag.2)).val
  else 0

inductive LevelSlotRootColor where
  | mark
  | child
  | filler

def levelSlotRootMarkFlag : LevelSlotRootColor → Bool
  | .mark => true
  | .child => false
  | .filler => false

def levelSlotRootChildFlag : LevelSlotRootColor → Bool
  | .mark => false
  | .child => true
  | .filler => false

structure LevelSlotSignature where
  size : Nat
  markCount : Nat
  childCount : Nat
  absorbed : Bool
  rootColor : LevelSlotRootColor

def levelSlotRecursiveChildBudget (signature : LevelSlotSignature) : Nat :=
  signature.childCount - bitValue (levelSlotRootChildFlag signature.rootColor)

abbrev LevelSlotRecursiveKey (signature : LevelSlotSignature) :=
  LevelFiniteRefinedKey (signature.size - 1) (levelSlotRecursiveChildBudget signature)

def levelSlotRecursiveMarkBudget (signature : LevelSlotSignature) : Nat :=
  signature.markCount - bitValue (levelSlotRootMarkFlag signature.rootColor)

abbrev LevelBoundedSlotSignature (k : Nat) :=
  {signature : LevelSlotSignature // signature.size ≤ k ∧ signature.markCount ≤ k ∧ signature.childCount ≤ k}

abbrev LevelSlotSignatureWord (k c : Nat) :=
  {word : Fin c → LevelBoundedSlotSignature k //
    ∀ i, 0 < (word i).val.size ∧
      (word i).val.markCount + (word i).val.childCount + bitValue (word i).val.absorbed ≤ (word i).val.size}

def levelSlotSignatureWordList {k c : Nat} (word : LevelSlotSignatureWord k c) : List LevelSlotSignature :=
  List.ofFn (fun i => (word.val i).val)

def levelSlotSignatureFiller (signature : LevelSlotSignature) : Nat :=
  signature.size - signature.markCount - signature.childCount - bitValue signature.absorbed

def levelOrderedSlotBudgetGuard (mu chi : Nat) (present : Bool)
    (markCounts childCounts : List Nat) (absorbed : List Bool) : Bool :=
  decide (markCounts.sum = mu) && decide (childCounts.sum = chi) &&
    decide ((absorbed.map bitValue).sum ≤ bitValue present)

def levelSlotSignatureBudgetGuard (mu chi : Nat) (present : Bool) (signatures : List LevelSlotSignature) : Bool :=
  levelOrderedSlotBudgetGuard mu chi present (signatures.map LevelSlotSignature.markCount)
    (signatures.map LevelSlotSignature.childCount) (signatures.map LevelSlotSignature.absorbed)

abbrev LevelAssemblyFinitePlainKey (cones frees : Nat) := Fin (cones + frees + 1) × Fin (frees + 1) × Bool

def levelAssemblyFinitePlainKeyValue {cones frees : Nat} (key : LevelAssemblyFinitePlainKey cones frees) : Nat × Nat × Bool :=
  (key.1.val, key.2.1.val, key.2.2)

structure LayerPlainRegimeSummary where
  previousTargets : Nat
  olderTargets : Nat
  previousReturn : Bool
  olderReturn : Bool
  direct : Nat
  returnDirect : Nat
  deriving DecidableEq

def layerPlainProductionShiftLookup (offset key : Nat × Nat × Bool)
    (lookup : (Nat × Nat × Bool) → Int) : Int :=
  if offset.fst ≤ key.fst ∧ offset.snd.fst ≤ key.snd.fst then
    let direct := key.fst - offset.fst
    let indegree := key.snd.fst - offset.snd.fst
    if offset.snd.snd then
      if key.snd.snd then lookup (direct, indegree, false) + lookup (direct, indegree, true) else 0
    else lookup (direct, indegree, key.snd.snd)
  else 0

def AlternatingSign (n : Nat) : Int := (-1 : Int) ^ n

inductive LayerConePickerKind where
  | plain
  | single
  | late
  deriving DecidableEq

abbrev LayerConePickerKey := Nat × Nat × Nat

def layerConePickerKeyAdd (first second : LayerConePickerKey) : LayerConePickerKey :=
  (first.fst + second.fst, first.snd.fst + second.snd.fst, first.snd.snd + second.snd.snd)

abbrev LayerFreshPacketCounts := Bool × Bool → Nat

def layerReturnPacketOlder (key : LayerConePickerKey) : Bool := decide (0 < key.fst + key.snd.fst)

def layerFreshPacketPinned (counts : LayerFreshPacketCounts) : Nat :=
  counts (true, false) + counts (true, true)

def layerReturnPacketPrevious (key : LayerConePickerKey) : Bool := decide (0 < key.fst)

def layerFreshPacketDirect (counts : LayerFreshPacketCounts) : Nat :=
  counts (false, true) + counts (true, true)

def layerFreshPacketPrevious (counts : LayerFreshPacketCounts) : Nat :=
  counts (false, false) + counts (false, true)

def layerFreshPacketOlder (counts : LayerFreshPacketCounts) : Nat :=
  counts (false, false) + counts (false, true) + counts (true, false) + counts (true, true)

def layerPlainPacketSummary (cone : LayerConePickerKey) (fresh : LayerFreshPacketCounts)
    (previousReturn olderReturn : Bool) (returnDirect : Nat) : LayerPlainRegimeSummary where
  previousTargets := cone.fst + layerFreshPacketPrevious fresh
  olderTargets := cone.fst + cone.snd.fst + layerFreshPacketOlder fresh
  previousReturn := previousReturn
  olderReturn := olderReturn
  direct := cone.snd.snd + layerFreshPacketDirect fresh + returnDirect
  returnDirect := returnDirect

def layerConePickerKindCount (kind : LayerConePickerKind) (kinds : List LayerConePickerKind) : Nat :=
  kinds.countP (fun other => decide (other = kind))

def layerNumericPlainCellCoefficient (targets : Nat) (oldClass eligible : Bool) (cell : Bool × Bool) : Nat :=
  if cell.snd = true → eligible = true then
    (if oldClass then (if cell.fst then 2 ^ targets else 0)
      else (if cell.fst then 2 ^ targets - 1 else 1))
  else 0

def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n


def levelFiniteRefinedReturn {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) : Nat := key.2.2.val

def levelRecursiveArithmeticEntry (assemblyKey : Nat × Nat × Bool) : Nat × Bool :=
  (assemblyKey.1, assemblyKey.2.2)

def levelRecursiveArithmeticRootKey (contentKey : Nat × Bool) (ownEscape : Bool) : Nat × Bool :=
  (contentKey.1 - bitValue contentKey.2 + bitValue ownEscape, contentKey.2)

def levelFiniteRefinedEntry {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) : Nat × Bool :=
  (key.1.1.val, key.1.2)

def markedTowerNumericReturnedProfileRow {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (i : Fin loop.children.length) :
    MarkedTowerNumericChildRow := loop.children[i.val]'i.isLt

abbrev MarkedTowerOrderedNumericChildFullSignatures {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat) :=
  ∀ i : Fin loop.children.length,Fin (depth+1) → Fin ((markedTowerNumericReturnedProfileRow loop i).1+2)

def markedTowerNumericChildRemainingPoolProduct {I : Type}
    (rows : List I) (free marks : Nat) (profile : I → MarkedTowerNumericChildRow) (weight : I → Int) : Int :=
  match rows with
  | [] => 1
  | i::rest =>
    ((Binomial free ((profile i).1-(profile i).2.1)*Binomial marks (profile i).2.1 : Nat) : Int)*weight i*
      markedTowerNumericChildRemainingPoolProduct rest
        (free-((profile i).1-(profile i).2.1)) (marks-(profile i).2.1) profile weight

def markedTowerReturnedPointedCellMarks {C : Type} (entry : C) (marks : C → Prop) : Option C → Prop
  | none => False
  | some a => marks a ∧ a≠entry

section
variable {A : Type u}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

end

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

def levelChildDegreeWordShots {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi) : Nat :=
  ((finListing chi).elements.map (fun child => bitValue (word child).2)).sum

def IntPrefixSum (n : Nat) (weight : Nat → Int) : Int :=
  ((finListing n).elements.map (fun i => weight i.val)).sum

def standaloneSelfcoreLift (t a b : Nat) : Int :=
  IntPrefixSum (t + 1) (fun v =>
    AlternatingSign (t - v) * (Binomial t v : Int) * ((2 ^ (v * a) : Nat) : Int) *
      (((2 ^ v - 1) ^ b : Nat) : Int))

def markedTowerFullExitSignaturePrefix (depth : Nat) (signature : Fin (depth+1) → Nat) : Nat :=
  ((finListing depth).elements.map (fun i => signature i.castSucc)).sum

section
variable {c : Nat}
def levelSlotRecursiveFreeCount (parentSize : Nat) (signatures : Fin c → LevelSlotSignature) : Nat :=
  parentSize - ((finListing c).elements.map (fun i => (signatures i).size - 1)).sum - c

def levelSlotRecursiveAbsorbedCount (signatures : Fin c → LevelSlotSignature) : Nat :=
  ((finListing c).elements.map (fun i => bitValue (signatures i).absorbed)).sum

def levelSlotRecursiveResidualReturn (parentReturn : Bool) (signatures : Fin c → LevelSlotSignature) : Bool :=
  decide (bitValue parentReturn - levelSlotRecursiveAbsorbedCount signatures = 1)

end

section
variable {C : Type u}
structure LayerPlainProductionCacheData (C : Type u) where
  previousCones : C → Bool
  olderCones : C → Bool
  previousPhysical : Nat
  olderPhysical : Bool → Nat
  unplacedPhysical : Nat
  returnStatus : Nat

def layerPlainProductionRootCache (C : Type u) (physical : Nat) (returnPresent : Bool) :
    LayerPlainProductionCacheData C where
  previousCones := fun _ => false
  olderCones := fun _ => false
  previousPhysical := 0
  olderPhysical := fun _ => 0
  unplacedPhysical := physical
  returnStatus := if returnPresent then 1 else 0

abbrev LayerPlainProductionRawRecord (cache : LayerPlainProductionCacheData C) :=
  ((C → Bool) × Bool) × Fin (cache.unplacedPhysical + 1)


def layerPlainProductionSelectionCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : Bool :=
  (cones.elements.all (fun c => decide (chosen c = true →
    cache.previousCones c = false ∧ cache.olderCones c = false))) &&
  ((cones.elements.all (fun a => cones.elements.all (fun c =>
    decide (focus a = some c → chosen c = true →
      cache.previousCones a = true ∨ cache.olderCones a = true)))) &&
  (decide (pickedReturn = true → cache.returnStatus = 1) &&
  (decide (fresh ≤ cache.unplacedPhysical) &&
    (cones.elements.any chosen || (pickedReturn || decide (0 < fresh))))))

def layerPlainProductionRecordCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) : Bool :=
  layerPlainProductionSelectionCheck cones focus cache record.fst.fst record.snd.val record.fst.snd

abbrev LayerPlainProductionRecord [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :=
  {record : LayerPlainProductionRawRecord cache // layerPlainProductionRecordCheck cones focus cache record = true}


def layerPlainProductionCacheFirstCheck (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Bool :=
  cones.elements.all (fun c => decide (cache.previousCones c = false ∧ cache.olderCones c = false)) &&
    decide (cache.previousPhysical = 0 ∧ cache.olderPhysical false = 0 ∧
      cache.olderPhysical true = 0 ∧ cache.returnStatus ≠ 2)

def layerPlainProductionForcedPreviousCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (target : C) : Bool :=
  cones.elements.any (fun a => decide (focus a = some target) && cache.previousCones a)


def layerPlainProductionUnfedRecordCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) : Bool :=
  decide (record.snd.val = 0) && !record.fst.snd &&
    cones.elements.all (fun c => !record.fst.fst c ||
      layerPlainProductionForcedPreviousCheck cones focus cache c)


def layerPlainProductionFedRecordCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) : Bool :=
  layerPlainProductionCacheFirstCheck cones cache ||
    decide (0 < cache.previousPhysical) ||
    layerPlainProductionUnfedRecordCheck cones focus cache record

def layerPlainProductionCacheNext (old : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (merged : Bool → Nat) (returnChosen : Bool) :
    LayerPlainProductionCacheData C where
  previousCones := chosen
  olderCones c := old.previousCones c || old.olderCones c
  previousPhysical := fresh
  olderPhysical := merged
  unplacedPhysical := old.unplacedPhysical - fresh
  returnStatus := if returnChosen then 2 else old.returnStatus

def layerPlainProductionSelectedSize (cones : FiniteListing C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : Nat :=
  (cones.elements.filter chosen).length + fresh + (if pickedReturn then 1 else 0)


def layerPlainProductionInitialTransition (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) :
    LayerPlainProductionCacheData C × (Nat × Nat × Bool) :=
  (layerPlainProductionCacheNext cache chosen fresh (fun _ => 0) pickedReturn,
    (layerPlainProductionSelectedSize cones chosen fresh pickedReturn, 0, pickedReturn))

def layerPlainProductionSingletonForcedCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (target : C) : Bool :=
  cones.elements.any (fun c => decide (focus c = some target) &&
    cones.elements.all (fun a => decide (focus a = some target → a = c)))

def layerPlainProductionCacheConeKind [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (target : C) :
    LayerConePickerKind :=
  if layerPlainProductionForcedPreviousCheck cones focus cache target then
    if layerPlainProductionSingletonForcedCheck cones focus target then .single else .plain
  else .late

def layerPlainProductionCacheConeKinds [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) :
    List LayerConePickerKind :=
  (cones.elements.filter chosen).map (layerPlainProductionCacheConeKind cones focus cache)


def layerPlainProductionCacheTerminalCheck (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Bool :=
  cones.elements.all (fun c => cache.previousCones c || cache.olderCones c) &&
    decide (cache.unplacedPhysical = 0 ∧ cache.returnStatus ≠ 1)

def layerPlainProductionCacheTerminalWeight (cache : LayerPlainProductionCacheData C) : Nat :=
  2 ^ cache.olderPhysical true

def layerPlainProductionCacheRemaining (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Nat :=
  (cones.elements.filter (fun c => !(cache.previousCones c || cache.olderCones c))).length +
    cache.unplacedPhysical + (if cache.returnStatus = 1 then 1 else 0)

end

section
variable {I : Type u}
abbrev NumericPopulationVector (total : Nat) (I : Type u) := I → Fin (total + 1)

abbrev NumericPopulationRow (total : Nat) (classes : FiniteListing I) :=
  {counts : NumericPopulationVector total I //
    (classes.elements.map (fun i => (counts i).val)).sum = total}

end

section
variable {I : Type w}
def numericColorPopulationCoefficient (total : Nat) (classes : List I) (counts : I → Nat) : Nat :=
  if (classes.map counts).sum = total then
    Factorial total / (classes.map (fun i => Factorial (counts i))).prod else 0

end

section
variable {V : Type u}
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

def RootedFocusForest (V : Type u) :=
  {focus : V → Option V // Acyclic (fun a b => focus a = some b)}

noncomputable def selectionSize (labels : List V) (selected : V → Prop) : Nat := by
  classical
  exact (labels.filter (fun v => decide (selected v))).length

def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def dropLoop (E : V → V → Prop) (x a b : V) : Prop :=
  E a b ∧ ¬ (a = x ∧ b = x)

abbrev Survivors (v : V) := {x : V // x ≠ v}

noncomputable def mergeMap (u v : V) (different : u ≠ v) : V → Survivors v := by
  classical
  exact fun x => if h : x = v then ⟨u, different⟩ else ⟨x, h⟩

def contractRelation (E : V → V → Prop) (u v : V) (different : u ≠ v)
    (a b : Survivors v) : Prop :=
  ∃ x y, E x y ∧ mergeMap u v different x = a ∧ mergeMap u v different y = b

inductive T1T2Collapse : {V : Type u} → (V → V → Prop) → V → Prop where
  | terminal {V : Type u} {E : V → V → Prop} {root : V}
      (single : ∀ v, v = root) (empty : ∀ a b, ¬ E a b) : T1T2Collapse E root
  | loop {V : Type u} {E : V → V → Prop} {root x : V}
      (edge : E x x) (rest : T1T2Collapse (dropLoop E x) root) : T1T2Collapse E root
  | merge {V : Type u} {E : V → V → Prop} {root u v : V}
      (edge : E u v) (different : u ≠ v) (notRoot : root ≠ v)
      (unique : ∀ x, E x v → x = u)
      (rest : T1T2Collapse (contractRelation E u v different) ⟨root, notRoot⟩) :
      T1T2Collapse E root

def SameSCC (E : V → V → Prop) (a b : V) : Prop :=
  Reach E a b ∧ Reach E b a

def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


def DeletedSCC (E : V → V → Prop) (root t v : V) : Prop :=
  v ≠ root ∧ SameSCC (deleteVertex E root) t v

def inside (E : V → V → Prop) (S : V → Prop) (a b : V) : Prop :=
  S a ∧ S b ∧ E a b


def ChildRegion (E : V → V → Prop) (S : V → Prop) (root t v : V) : Prop :=
  S v ∧ DeletedSCC (inside E S) root t v

inductive EntryHierarchy (E : V → V → Prop) : (V → Prop) → V → Prop where
  | node {S root}
      (rootIn : S root)
      (entry : ∀ u v, ¬ S u → S v → E u v → v = root)
      (header : V → V)
      (headerIn : ∀ t, S t → t ≠ root → ChildRegion E S root t (header t))
      (children : ∀ t, S t → t ≠ root →
        EntryHierarchy E (ChildRegion E S root t) (header t)) :
      EntryHierarchy E S root

inductive HierarchyDescent (E : V → V → Prop) (S : V → Prop) (root : V) :
    (V → Prop) → V → Prop where
  | self : HierarchyDescent E S root S root
  | child {P : V → Prop} {p t e : V}
      (parent : HierarchyDescent E S root P p)
      (member : P t) (different : t ≠ p)
      (headerIn : ChildRegion E P p t e)
      (certificate : EntryHierarchy E (ChildRegion E P p t) e) :
      HierarchyDescent E S root (ChildRegion E P p t) e

def StrongRootedGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ T1T2Collapse E h}

def inducedRelation (E : V → V → Prop) (S : V → Prop)
    (a b : {v : V // S v}) : Prop := E a.val b.val

end

section
variable {R : Type u}
def levelRecursiveArithmeticReturn (roots : List R) (assemblyKey : Nat × Nat × Bool) (contentReturn : R → Nat) : Nat :=
  bitValue assemblyKey.2.2 + (roots.map contentReturn).sum + assemblyKey.2.1

def levelRecursiveArithmeticChildren (roots : List R) (isChild : R → Bool)
    (contentKey : R → Nat × Bool) (interior : R → (Nat × Bool) → Nat)
    (ownEscape : R → Bool) (tag : Nat × Bool) : Nat :=
  (roots.map (fun root => interior root tag + bitValue (decide
    (isChild root = true ∧ levelRecursiveArithmeticRootKey (contentKey root) (ownEscape root) = tag)))).sum

end

def levelFiniteRefinedHistogram {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) (tag : Nat × Bool) : Nat :=
  if inside : tag.1 ≤ k then (key.2.1 (⟨tag.1, Nat.lt_succ_of_le inside⟩, tag.2)).val else 0

noncomputable def markedTowerOrderedNumericSignatureHardResidual {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat) (hist : Fin depth → Nat)
    (hard : Nat) (signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth) : Nat :=
  let prefixCount := fun j : Fin depth => ((finListing loop.children.length).elements.map
    (fun i => (signatures i j.castSucc).val)).sum
  if ∀ j,prefixCount j≤hist j then
    numericColorPopulationCoefficient hard (finListing depth).elements (fun j => hist j-prefixCount j)
  else 0

def TowerPhysicalJointCore {C : Type u} (E : C → C → Prop) (header : C) (marks : C → Prop) : Prop :=
  (∀ a,marks a → T1T2Collapse E a) ∧
  (∀ T b,HierarchyDescent E (fun _ => True) header T b →
    ¬ T header → (∀ a,T a → ¬ marks a) → ∃ a,T=fun b => b=a)

section
variable {V : Type u} {Q : Type v}
def quotientRelation (E : V → V → Prop) (f : V → Q) (a b : Q) : Prop :=
  a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ E x y

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
def closedTowerChildren (plain marks : Nat) : List MarkedTowerNumericChildRow :=
  (List.range (plain+marks+1)).flatMap (fun size =>
    (List.range (marks+1)).flatMap (fun marked => [false,true].map (fun bit => (size,marked,bit))))


def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

def towerWords {A : Type} (alphabet : List A) (length : Nat) : List (List A) :=
  Nat.rec [[]] (fun _ prior => alphabet.flatMap (fun a => prior.map (fun rest => a::rest))) length


def recursiveChildHistogram {dimension children : Nat} (word : LevelChildDegreeWord dimension children)
    (tag : LevelBoundedDegreeShot dimension) : Nat := Nat.card {child : Fin children // word child=tag}

def recursiveWordMultiplicity {dimension children : Nat} (word : LevelChildDegreeWord dimension children) : Nat :=
  Nat.card {candidate : LevelChildDegreeWord dimension children //
    ∀ tag, recursiveChildHistogram candidate tag=recursiveChildHistogram word tag}

def recursiveChildReturnCheck {dimension children : Nat} (word : LevelChildDegreeWord dimension children)
    (returnIn : Nat) (key : LevelFiniteRefinedKey dimension children) : Bool :=
  decide ((∀ tag, levelFiniteFullChildHistogram key tag=recursiveChildHistogram word tag) ∧ key.2.2.val=returnIn)

abbrev RecursiveLevelLookup := ∀ parentSize marks children : Nat, ∀ returned : Bool,
  LevelFiniteRefinedKey parentSize children → Nat


theorem recursive_signatures_finite (bound cones : Nat) : Finite (LevelSlotSignatureWord bound cones) := by sorry

def recursiveSlotLabelWeight (marks children fillers : Nat) (present : Bool) (signature : LevelSlotSignature) : Nat :=
  let m := signature.markCount
  let x := signature.childCount
  let z := levelSlotSignatureFiller signature
  if m+x+bitValue signature.absorbed≤signature.size ∧ (!signature.absorbed || present)=true then
    Binomial marks m * Binomial children x * Binomial fillers z *
      LevelSlotRootColor.casesOn signature.rootColor m x z else 0

def recursiveSequentialLabels (marks children fillers : Nat) (present : Bool) (signatures : List LevelSlotSignature) : Nat :=
  List.rec (fun _ _ _ => 1)
    (fun signature _ prior a b c => recursiveSlotLabelWeight a b c present signature *
      prior (a-signature.markCount) (b-signature.childCount) (c-levelSlotSignatureFiller signature))
    signatures marks children fillers

def recursiveCompleteLabels (marks children fillers : Nat) (present : Bool) (signatures : List LevelSlotSignature) : Nat :=
  if levelSlotSignatureBudgetGuard marks children present signatures=true then
    recursiveSequentialLabels marks children fillers present signatures else 0

abbrev ScalarPlainLookup (C : Type u) := LayerPlainProductionCacheData C → (Nat×Nat×Bool) → Int

def scalarCells : FiniteListing (Bool×Bool) :=
  ⟨[(false,false),(false,true),(true,false),(true,true)],by decide,by
    rintro ⟨first,second⟩
    cases first <;> cases second <;> simp⟩

theorem scalar_four_rows_finite (total : Nat) : Finite (NumericPopulationRow total scalarCells) := by sorry

def scalarPickerCell (kind : LayerConePickerKind) (base : Nat×Nat×Nat)
    (observe : (Nat×Nat×Nat) → Int) : Int :=
  let unrestricted := observe (layerConePickerKeyAdd base (1,0,0)) +
    observe (layerConePickerKeyAdd base (1,0,1))
  LayerConePickerKind.casesOn kind unrestricted (unrestricted-observe base)
    (unrestricted-observe (layerConePickerKeyAdd base (0,1,0))-
      observe (layerConePickerKeyAdd base (0,1,1)))


def scalarPickerFold (kinds : List LayerConePickerKind) (observe : (Nat×Nat×Nat) → Int) : Int :=
  List.rec (fun value => value (0,0,0))
    (fun kind _ prior value => prior (fun base => scalarPickerCell kind base value)) kinds observe

def scalarPacketTransition (plain single late : Nat) (returnPresent : Bool)
    (fresh : LayerFreshPacketCounts) (observe : LayerPlainRegimeSummary → Int) : Int :=
  scalarPickerFold (List.replicate plain .plain ++ List.replicate single .single ++ List.replicate late .late)
    (fun cone =>
      let continuation := fun ret => AlternatingSign (layerFreshPacketPinned fresh) *
        observe (layerPlainPacketSummary cone fresh (layerReturnPacketPrevious ret)
          (layerReturnPacketOlder ret) ret.snd.snd)
      if returnPresent then scalarPickerCell .late (0,0,0) continuation else continuation (0,0,0))

def scalarIncomingMass {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (observe : LayerPlainRegimeSummary → Int) : Int :=
  let kinds := layerPlainProductionCacheConeKinds cones focus cache chosen
  letI := scalar_four_rows_finite fresh
  populationSum (fun row : NumericPopulationRow fresh scalarCells =>
    (numericSequentialMultinomial fresh (scalarCells.elements.map (fun code => (row.val code).val)) : Int) *
      scalarPacketTransition (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds)
        (layerConePickerKindCount .late kinds) pickedReturn (fun code => (row.val code).val) observe)

def scalarPairCounts {zeroTotal oneTotal : Nat} (first : NumericPopulationVector zeroTotal (Bool×Bool))
    (second : NumericPopulationVector oneTotal (Bool×Bool)) (old : Bool) (cell : Bool×Bool) : Nat :=
  Bool.rec (first cell).val (second cell).val old


def scalarFourRowCoefficient (total targets : Nat) (oldClass eligible : Bool)
    (row : NumericPopulationRow total scalarCells) : Nat :=
  numericColorPopulationCoefficient total scalarCells.elements (fun cell => (row.val cell).val) *
    (scalarCells.elements.map (fun cell => layerNumericPlainCellCoefficient targets oldClass eligible cell ^
      (row.val cell).val)).prod

def scalarClassVectorMass (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (observe : (Bool → Nat) → Nat → Int) : Int :=
  letI := scalar_four_rows_finite (populations false)
  letI := scalar_four_rows_finite (populations true)
  populationSum (fun first : NumericPopulationRow (populations false) scalarCells =>
    populationSum (fun second : NumericPopulationRow (populations true) scalarCells =>
      ((scalarFourRowCoefficient (populations false) targets false eligible first *
        scalarFourRowCoefficient (populations true) targets true eligible second : Nat) : Int) *
      let counts := scalarPairCounts first.val second.val
      observe (fun positive => counts false (positive,false)+counts false (positive,true)+
        counts true (positive,false)+counts true (positive,true))
        (counts false (false,true)+counts false (true,true)+counts true (false,true)+counts true (true,true))))

def scalarVectorClassStep {C : Type u} (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  scalarClassVectorMass (fun positive => if positive then 0 else cache.previousPhysical)
    summary.previousTargets summary.previousReturn (fun previous previousShot =>
      scalarClassVectorMass cache.olderPhysical summary.olderTargets summary.olderReturn (fun older olderShot =>
        layerPlainProductionShiftLookup (summary.direct,previousShot+olderShot,summary.returnDirect != 0) key
          (lookup (layerPlainProductionCacheNext cache chosen fresh (fun flag => previous flag+older flag) pickedReturn))))

def towerScalarRecord {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (record : LayerPlainProductionRecord cones focus cache)
    (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  if layerPlainProductionCacheFirstCheck cones cache=true then
    let transition := layerPlainProductionInitialTransition cones cache chosen fresh pickedReturn
    layerPlainProductionShiftLookup transition.snd key (lookup transition.fst)
  else scalarIncomingMass cones focus cache chosen fresh pickedReturn (fun summary =>
    scalarVectorClassStep cache chosen fresh pickedReturn summary lookup key)

theorem scalar_records_finite {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) : Finite (LayerPlainProductionRecord cones focus cache) := by sorry

def towerScalarStep {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  letI := scalar_records_finite cones focus cache
  populationSum (fun record : LayerPlainProductionRecord cones focus cache =>
    if layerPlainProductionFedRecordCheck cones focus cache record.val=true then
      (Binomial cache.unplacedPhysical record.val.snd.val : Int)*
        towerScalarRecord cones focus cache record lookup key else 0)

def scalarTerminalValue {C : Type u} (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C)
    (key : Nat×Nat×Bool) : Int :=
  if layerPlainProductionCacheTerminalCheck cones cache=true ∧ key=(0,0,false)
    then (layerPlainProductionCacheTerminalWeight cache : Int) else 0

def towerScalarFuel {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (fuel : Nat) : ScalarPlainLookup C :=
  Nat.rec (fun cache key => scalarTerminalValue cones cache key)
    (fun _ prior cache key => scalarTerminalValue cones cache key+towerScalarStep cones focus cache prior key) fuel

def towerScalarValue {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (key : Nat×Nat×Bool) : Int :=
  towerScalarFuel cones focus (layerPlainProductionCacheRemaining cones cache) cache key

def towerMaskedFocus {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (forest : RootedFocusForest C) (allowed up : C → Bool) (physical : Nat)
    (returned : Bool) (key : Nat×Nat×Bool) : Int :=
  if ∀ c, ¬ allowed c=true → ∃ a,forest.val a=some c then
    if (fun c => forest.val c=none)=(fun c => up c=true) then
      towerScalarValue cones forest.val (layerPlainProductionRootCache C physical returned) key else 0 else 0

theorem focus_forests_finite {C : Type u} (cones : FiniteListing C) : Finite (RootedFocusForest C) := by sorry

def towerAllFocus {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (allowed up : C → Bool) (physical : Nat) (returned : Bool) (key : Nat×Nat×Bool) : Int :=
  letI := focus_forests_finite cones
  populationSum (fun forest : RootedFocusForest C => towerMaskedFocus cones forest allowed up physical returned key)

def towerForcedAssembly (cones : Nat) (allowed forced : Fin cones → Bool)
    (physical : Nat) (returned : Bool) (key : Nat×Nat×Bool) : Nat :=
  (populationSum (fun up : Fin cones → Bool => if ∀ c,forced c=true → up c=true then
    towerAllFocus (finListing cones) allowed up physical returned key else 0)).toNat

def towerSlotAssembly {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returned : Bool) (key : Nat×Nat×Bool) : Nat :=
  towerForcedAssembly c
    (fun i => levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)
    (fun i => (signatures i).absorbed) (freeCount-bitValue returned) returned key

def populationProduct {A : Type u} [Finite A] {R : Type v} [CommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∏ a, weight a

def RecursiveOwnSelection {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (assemblyKey : Nat×Nat×Bool) (word : ∀ i, LevelSlotRecursiveKey (signatures i))
    {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) (own : Fin c → Bool) : Prop :=
  (∀ i, (levelFiniteRefinedEntry (word i)).1-bitValue (levelFiniteRefinedEntry (word i)).2=0 → own i=true) ∧
  ((levelRecursiveArithmeticEntry assemblyKey=levelFiniteRefinedEntry target ∧
    ∀ tag : LevelBoundedDegreeShot bound,
      levelRecursiveArithmeticChildren (finListing c).elements (fun i => levelSlotRootChildFlag (signatures i).rootColor)
        (fun i => levelFiniteRefinedEntry (word i)) (fun i => levelFiniteRefinedHistogram (word i)) own
        (tag.1.val,tag.2)=levelFiniteRefinedHistogram target (tag.1.val,tag.2)) ∧
    levelRecursiveArithmeticReturn (finListing c).elements assemblyKey
      (fun i => levelFiniteRefinedReturn (word i))=levelFiniteRefinedReturn target)


def recursiveOwnMass {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (assemblyKey : Nat×Nat×Bool) (word : ∀ i, LevelSlotRecursiveKey (signatures i))
    {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) : Nat :=
  Nat.card {own : Fin c → Bool // RecursiveOwnSelection signatures assemblyKey word target own}

def towerLevelConvolution {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returned : Bool) {bound childBudget : Nat}
    (target : LevelFiniteRefinedKey bound childBudget)
    (coefficients : ∀ i,LevelSlotRecursiveKey (signatures i) → Nat) : Nat :=
  populationSum (fun key : LevelAssemblyFinitePlainKey c freeCount =>
    towerSlotAssembly signatures freeCount returned (levelAssemblyFinitePlainKeyValue key)*
      populationSum (fun word : ∀ i,LevelSlotRecursiveKey (signatures i) =>
        populationProduct (fun i : Fin c => coefficients i (word i))*
          recursiveOwnMass signatures (levelAssemblyFinitePlainKeyValue key) word target))

def towerLevelStratum (parentSize marks children : Nat) (returned : Bool) (cones : Nat)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ word : LevelSlotSignatureWord parentSize cones,
      ∀ i,LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  letI := recursive_signatures_finite parentSize cones
  populationSum (fun word : LevelSlotSignatureWord parentSize cones =>
    recursiveCompleteLabels marks children (parentSize-marks-children-bitValue returned)
      returned (levelSlotSignatureWordList word)*
    towerLevelConvolution (fun i => (word.val i).val)
      (levelSlotRecursiveFreeCount parentSize (fun i => (word.val i).val))
      (levelSlotRecursiveResidualReturn returned (fun i => (word.val i).val)) target (coefficients word))/cones.factorial

def towerLevelOuter (parentSize marks children : Nat) (returned : Bool)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ cones : Fin (parentSize+1),∀ word : LevelSlotSignatureWord parentSize cones.val,
      ∀ i,LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  populationSum (fun cones : Fin (parentSize+1) =>
    towerLevelStratum parentSize marks children returned cones.val target (coefficients cones))

def towerLevelStep (prior : RecursiveLevelLookup) : RecursiveLevelLookup :=
  fun parentSize marks children returned target => if marks+children+bitValue returned≤parentSize then
    towerLevelOuter parentSize marks children returned target (fun _ word i key =>
      prior ((word.val i).val.size-1) (levelSlotRecursiveMarkBudget (word.val i).val)
        (levelSlotRecursiveChildBudget (word.val i).val) (word.val i).val.absorbed key) else 0

def towerLevelFuel (fuel : Nat) : RecursiveLevelLookup :=
  Nat.rec (fun _ _ _ _ _ => 0) (fun _ prior => towerLevelStep prior) fuel

def towerLevelMarginal (dimension marks children : Nat) (returned : Bool)
    (selected : LevelFiniteRefinedKey dimension children → Bool) : Nat :=
  populationSum (fun key : LevelFiniteRefinedKey dimension children =>
    if selected key then towerLevelFuel (dimension+1) dimension marks children returned key else 0)


def towerNamedCoefficient (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (returnIn : Nat) : Nat :=
  towerLevelMarginal dimension marks children returned (recursiveChildReturnCheck word returnIn)/recursiveWordMultiplicity word

def towerSignatureLift {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (depth : Nat) (inputs : Fin loop.children.length → Nat×Bool)
    (signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth) (i : Fin loop.children.length) : Int :=
  let signature := fun j => (signatures i j).val
  let prefixTotal := markedTowerFullExitSignaturePrefix depth signature
  if (0 < prefixTotal ↔ (inputs i).2=true) then
    standaloneSelfcoreLift (inputs i).1 prefixTotal (signature (Fin.last depth)) else 0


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

def closedTowerNumerator (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (sigma arity sing depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((towerWords (closedTowerChildren
    (size-marks-bitValue (!entry)+1) (marks-bitValue entry)) arity).map
    (fun rows => if valid : MarkedTowerReturnedArithmeticLoopCandidateValid
        (size-marks-bitValue (!entry)+1) (marks-bitValue entry) (sing,sigma,rows) then
      closedTowerTerm table size marks entry (markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩)
        depth hist else 0)).sum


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


def closedTowerW : MarkedTowerNumericWTable :=
  fun size marks entry depth hist => closedTowerFuel size size marks entry depth hist

def towerRootLevelCoefficient (vertices children marks : Nat) (degrees : Fin children → Fin (vertices-1+1)) : Nat :=
  if vertices=0 then 0 else towerNamedCoefficient (vertices-1) marks children false (fun child => (degrees child,false)) 0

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


def closedTowerCore (plain proper : Nat) : Nat :=
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (proper+1)).map (fun arity =>
      ((List.range (plain+1)).map (fun sing => closedTowerRootNumerator plain proper sigma arity sing / arity.factorial)).sum)).sum)).sum

abbrev TowerGraphs (C : Type u) (header : C) (marks : C → Prop) :=
  {graph : StrongRootedGraph C header // TowerPhysicalJointCore graph.val header marks}


def closedTowerPoolSize {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (color : Bool) : Nat :=
  Nat.card {a : C // a≠header ∧ decide (marks a)=color}

theorem closed_tower_scc_equivalence {C : Type} (E : C → C → Prop) : Equivalence (SameSCC E) := by sorry

def closedTowerComponentOf {C : Type} (E : C → C → Prop) (vertex : C) :=
  Quotient.mk (⟨SameSCC E,closed_tower_scc_equivalence E⟩ : Setoid C) vertex


def ClosedTowerQuotientReturn {C : Type} (E : C → C → Prop) (header : C) (marks : C → Prop) (fresh : C) : Prop :=
  let label := closedTowerComponentOf (deleteVertex E header)
  let relation := quotientRelation E label
  label fresh≠label header ∧ (∀ a,marks a → label a≠label fresh) ∧
    Strong (inducedRelation relation (fun v => v≠label fresh)) ∧
      ∀ v,relation (label fresh) v ↔ v=label header

abbrev ClosedTowerTagFiber {C : Type} (_vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :=
  Sigma (fun graph : {graph : TowerGraphs (Option C) (some entry) (markedTowerReturnedPointedCellMarks entry marks) //
      ClosedTowerQuotientReturn graph.val.val (some entry) (markedTowerReturnedPointedCellMarks entry marks) none} =>
    {tag : Option C → Option (Fin (depth+1)) //
      (∀ a,graph.val.val.val a none ↔ tag a≠none) ∧
        ∀ i,Nat.card {a : Option C // tag a=some i}=hist i})


abbrev ClosedTowerReturnedStock {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :=
  Sigma (fun chosen : {a : C // if marks entry then a=entry else ¬ marks a} =>
    ClosedTowerTagFiber vertices chosen.val marks depth hist)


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

theorem closed_tower_package : ClosedTowerSpecification := by sorry

end ReducibleFlow.Statement
