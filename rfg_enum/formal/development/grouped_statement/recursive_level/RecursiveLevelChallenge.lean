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
abbrev LevelBoundedDegreeShot (k : Nat) := Fin (k + 1) × Bool

abbrev LevelFiniteRefinedKey (k childBudget : Nat) :=
  LevelBoundedDegreeShot k × ((LevelBoundedDegreeShot k → Fin (childBudget + 1)) × Fin (k + 1))

def levelFiniteRefinedReturn {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) : Nat := key.2.2.val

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

def bitValue : Bool → Nat
  | false => 0
  | true => 1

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

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

def levelSlotSignatureFiller (signature : LevelSlotSignature) : Nat :=
  signature.size - signature.markCount - signature.childCount - bitValue signature.absorbed

def Binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => Binomial n k + Binomial n (k + 1)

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

inductive LayerConePickerKind where
  | plain
  | single
  | late
  deriving DecidableEq

def layerConePickerKindCount (kind : LayerConePickerKind) (kinds : List LayerConePickerKind) : Nat :=
  kinds.countP (fun other => decide (other = kind))

def numericSequentialMultinomial : Nat → List Nat → Nat
  | _, [] => 1
  | total, first :: rest =>
      Binomial total first * numericSequentialMultinomial (total - first) rest

def AlternatingSign (n : Nat) : Int := (-1 : Int) ^ n

inductive LayerIncomingRegime where
  | first
  | unconstrained (direct : Bool)
  | pinned (direct : Bool)
  | singleton
  deriving DecidableEq

abbrev LayerConePickerKey := Nat × Nat × Nat

def layerConePickerKeyAdd (first second : LayerConePickerKey) : LayerConePickerKey :=
  (first.fst + second.fst, first.snd.fst + second.snd.fst, first.snd.snd + second.snd.snd)

def layerReturnPacketPrevious (key : LayerConePickerKey) : Bool := decide (0 < key.fst)

abbrev LayerFreshPacketCounts := Bool × Bool → Nat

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

def layerReturnPacketOlder (key : LayerConePickerKey) : Bool := decide (0 < key.fst + key.snd.fst)

def layerFreshPacketPinned (counts : LayerFreshPacketCounts) : Nat :=
  counts (true, false) + counts (true, true)

abbrev LayerPlainProductionClassKey := List (Bool × Nat) × Nat

def layerPlainProductionClassList (counts : Bool → Nat) : List (Bool × Nat) :=
  (if counts false = 0 then [] else [(false, counts false)]) ++
    (if counts true = 0 then [] else [(true, counts true)])

def layerNumericPlainCellCoefficient (targets : Nat) (oldClass eligible : Bool) (cell : Bool × Bool) : Nat :=
  if cell.snd = true → eligible = true then
    (if oldClass then (if cell.fst then 2 ^ targets else 0)
      else (if cell.fst then 2 ^ targets - 1 else 1))
  else 0

def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n


def layerPlainProductionClassLookup (classes : List (Bool × Nat)) (positive : Bool) : Nat :=
  (classes.map (fun entry => if entry.fst = positive then entry.snd else 0)).sum

def layerPlainProductionMergeClasses (first second : List (Bool × Nat)) : List (Bool × Nat) :=
  layerPlainProductionClassList (fun positive =>
    layerPlainProductionClassLookup first positive + layerPlainProductionClassLookup second positive)

def layerPlainProductionBothClassKey (previous older : LayerPlainProductionClassKey) :
    LayerPlainProductionClassKey :=
  (layerPlainProductionMergeClasses previous.fst older.fst, previous.snd + older.snd)

def levelRecursiveArithmeticEntry (assemblyKey : Nat × Nat × Bool) : Nat × Bool :=
  (assemblyKey.1, assemblyKey.2.2)

def levelRecursiveArithmeticRootKey (contentKey : Nat × Bool) (ownEscape : Bool) : Nat × Bool :=
  (contentKey.1 - bitValue contentKey.2 + bitValue ownEscape, contentKey.2)

def levelFiniteRefinedEntry {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) : Nat × Bool :=
  (key.1.1.val, key.1.2)

def levelFiniteRefinedHistogram {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) (tag : Nat × Bool) : Nat :=
  if inside : tag.1 ≤ k then (key.2.1 (⟨tag.1, Nat.lt_succ_of_le inside⟩, tag.2)).val else 0

abbrev LevelChildDegreeWord (parentSize chi : Nat) := Fin chi → LevelBoundedDegreeShot parentSize

def levelFiniteFullChildHistogram {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi)
    (tag : LevelBoundedDegreeShot parentSize) : Nat :=
  if feasible : bitValue tag.2 ≤ tag.1.val then
    (key.2.1 (⟨tag.1.val - bitValue tag.2, by have bound := tag.1.isLt; omega⟩, tag.2)).val
  else 0

abbrev LevelNumericInputColor := Sum Bool (Option Bool)

def levelNumericInputPopulation (dimension markBudget childBudget : Nat) (returned : Bool) : LevelNumericInputColor → Nat
  | .inl false => 1
  | .inl true => bitValue returned
  | .inr none => dimension - markBudget - childBudget - bitValue returned
  | .inr (some false) => markBudget
  | .inr (some true) => childBudget

abbrev LevelNumericInputVertex (dimension markBudget childBudget : Nat) (returned : Bool) :=
  Sigma (fun color => Fin (levelNumericInputPopulation dimension markBudget childBudget returned color))

def LevelNumericInputChild {dimension markBudget childBudget : Nat} {returned : Bool}
    (vertex : LevelNumericInputVertex dimension markBudget childBudget returned) : Prop := vertex.fst = .inr (some true)

def LevelNumericInputMark {dimension markBudget childBudget : Nat} {returned : Bool}
    (vertex : LevelNumericInputVertex dimension markBudget childBudget returned) : Prop := vertex.fst = .inr (some false)

def levelNumericInputEntry (dimension markBudget childBudget : Nat) (returned : Bool) :
    LevelNumericInputVertex dimension markBudget childBudget returned := ⟨.inl false, ⟨0, Nat.zero_lt_succ 0⟩⟩

def levelNumericChildVertex (parentSize mu chi : Nat) (parentReturn : Bool) (child : Fin chi) :
    LevelNumericInputVertex parentSize mu chi parentReturn := ⟨.inr (some true), child⟩

section
variable {A : Type u}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

end

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

def boolListing : FiniteListing Bool where
  elements := [false, true]
  nodup := by simp
  complete := by intro b; cases b <;> simp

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

def layerPlainProductionCacheTerminalCheck (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Bool :=
  cones.elements.all (fun c => cache.previousCones c || cache.olderCones c) &&
    decide (cache.unplacedPhysical = 0 ∧ cache.returnStatus ≠ 1)

def layerPlainProductionCacheTerminalWeight (cache : LayerPlainProductionCacheData C) : Nat :=
  2 ^ cache.olderPhysical true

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


def layerPlainProductionClassTransition (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (outcome : LayerPlainProductionClassKey) :
    LayerPlainProductionCacheData C × (Nat × Nat × Bool) :=
  (layerPlainProductionCacheNext cache chosen fresh
    (fun positive => layerPlainProductionClassLookup outcome.fst positive) pickedReturn,
    (summary.direct, outcome.snd, summary.returnDirect != 0))

def layerPlainProductionCacheRemaining (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Nat :=
  (cones.elements.filter (fun c => !(cache.previousCones c || cache.olderCones c))).length +
    cache.unplacedPhysical + (if cache.returnStatus = 1 then 1 else 0)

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

structure LevelSlotColorSpec (h : V) (marks children : V → Prop) (ret : Option V) : Prop where
  markNonroot : ∀ v, marks v → v ≠ h
  childNonroot : ∀ v, children v → v ≠ h
  disjoint : ∀ v, marks v → ¬ children v
  properReturn : ∀ r, ret = some r → r ≠ h ∧ ¬ marks r ∧ ¬ children r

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

def inducedRelation (E : V → V → Prop) (S : V → Prop)
    (a b : {v : V // S v}) : Prop := E a.val b.val

def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


structure LevelMarkedFlatSpec (E : V → V → Prop) (h : V) (seeds : V → Prop) (ret : Option V) : Prop where
  seedNonroot : ∀ s, seeds s → s ≠ h
  properReturn : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r
  strong : Strong E
  flat : Acyclic (deleteVertex E h)
  loopless : Loopless E
  marked : ∀ s, seeds s → T1T2Collapse E s
  physical : ∀ r, ret = some r → Strong (inducedRelation E (fun v => v ≠ r)) ∧
    (∀ v, E r v ↔ v = h)

abbrev LevelMarkedFlatGraph (V : Type u) (h : V) (seeds : V → Prop) (ret : Option V) :=
  {E : V → V → Prop // LevelMarkedFlatSpec E h seeds ret}

noncomputable def levelActualNonReturnDegree (listing : FiniteListing V) (E : V → V → Prop)
    (ret : Option V) (a : V) : Nat :=
  selectionSize listing.elements (fun b => ret ≠ some b ∧ E a b)

noncomputable def levelActualReturnShot (E : V → V → Prop) (ret : Option V) (a : V) : Bool :=
  decide (∃ r, ret = some r ∧ E a r)

noncomputable def levelActualChildKeyHistogram (listing : FiniteListing V) (E : V → V → Prop)
    (ret : Option V) (children : V → Prop) (tag : Nat × Bool) : Nat :=
  selectionSize listing.elements (fun v => children v ∧
    (levelActualNonReturnDegree listing E ret v, levelActualReturnShot E ret v) = tag)

noncomputable def graphInDegree (vertices : FiniteListing V) (E : V → V → Prop) (r : V) : Nat :=
  selectionSize vertices.elements (fun a => E a r)

noncomputable def levelActualReturnInDegree (listing : FiniteListing V) (E : V → V → Prop) (ret : Option V) : Nat :=
  match ret with
  | none => 0
  | some r => graphInDegree listing E r

end

section
variable {K : Type u}
abbrev FiniteWeightedTable (K : Type u) := List (K × Int)

def weightedTableObservation (table : FiniteWeightedTable K) (observe : K → Int) : Int :=
  (table.map (fun entry => entry.snd * observe entry.fst)).sum

def weightedTableLookup [DecidableEq K] (table : FiniteWeightedTable K) (key : K) : Int :=
  weightedTableObservation table (fun candidate => if candidate = key then 1 else 0)


def weightedTableInsert [DecidableEq K] (added : K × Int) : FiniteWeightedTable K → FiniteWeightedTable K
  | [] => [added]
  | entry :: rest =>
      if entry.fst = added.fst then (entry.fst, entry.snd + added.snd) :: rest
      else entry :: weightedTableInsert added rest

def weightedTableCoalesce [DecidableEq K] : FiniteWeightedTable K → FiniteWeightedTable K
  | [] => []
  | entry :: rest => weightedTableInsert entry (weightedTableCoalesce rest)

def weightedTableRemoveZeros : FiniteWeightedTable K → FiniteWeightedTable K
  | [] => []
  | entry :: rest =>
      if entry.snd = 0 then weightedTableRemoveZeros rest
      else entry :: weightedTableRemoveZeros rest

def weightedTableCompact [DecidableEq K] (table : FiniteWeightedTable K) : FiniteWeightedTable K :=
  weightedTableRemoveZeros (weightedTableCoalesce table)

end

section
variable {C : Type u}
def layerPlainProductionCacheTerminalTable (cache : LayerPlainProductionCacheData C) :
    FiniteWeightedTable (Nat × Nat × Bool) :=
  [((0, 0, false), (layerPlainProductionCacheTerminalWeight cache : Int))]

def layerPlainProductionZeroLookup (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C)
    (key : Nat × Nat × Bool) : Int :=
  if layerPlainProductionCacheTerminalCheck cones cache = true then
    weightedTableLookup (layerPlainProductionCacheTerminalTable cache) key
  else 0

end

section
variable {I : Type u}
abbrev NumericPopulationVector (total : Nat) (I : Type u) := I → Fin (total + 1)

abbrev NumericPopulationRow (total : Nat) (classes : FiniteListing I) :=
  {counts : NumericPopulationVector total I //
    (classes.elements.map (fun i => (counts i).val)).sum = total}

end

section
variable {A : Type u} {B : Type w}
def listProduct (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap (fun a => ys.map (fun b => (a, b)))

theorem listProduct_nodup {xs : List A} {ys : List B} (xNodup : xs.Nodup)
    (yNodup : ys.Nodup) : (listProduct xs ys).Nodup := by sorry

theorem mem_listProduct {xs : List A} {ys : List B} {a : A} {b : B} :
    (a, b) ∈ listProduct xs ys ↔ a ∈ xs ∧ b ∈ ys := by sorry

def productListing (first : FiniteListing A) (second : FiniteListing B) : FiniteListing (A × B) :=
  ⟨listProduct first.elements second.elements, listProduct_nodup first.nodup second.nodup,
    fun pair => mem_listProduct.mpr ⟨first.complete pair.1, second.complete pair.2⟩⟩

end

def layerOutgoingCellClasses : FiniteListing (Bool × Bool) :=
  productListing boolListing boolListing

def layerConePickerRawConvolve (first second : FiniteWeightedTable LayerConePickerKey) :
    FiniteWeightedTable LayerConePickerKey :=
  first.flatMap (fun entry => second.map (fun other =>
    (layerConePickerKeyAdd entry.fst other.fst, entry.snd * other.snd)))


def layerConePickerConvolve (first second : FiniteWeightedTable LayerConePickerKey) :
    FiniteWeightedTable LayerConePickerKey :=
  weightedTableCompact (layerConePickerRawConvolve first second)

section
variable {I : Type w}
def numericColorPopulationCoefficient (total : Nat) (classes : List I) (counts : I → Nat) : Nat :=
  if (classes.map counts).sum = total then
    Factorial total / (classes.map (fun i => Factorial (counts i))).prod else 0

end

def layerPlainFourRowCoefficient (total targets : Nat) (oldClass eligible : Bool)
    (row : NumericPopulationRow total layerOutgoingCellClasses) : Nat :=
  numericColorPopulationCoefficient total layerOutgoingCellClasses.elements
    (fun cell => (row.val cell).val) *
    (layerOutgoingCellClasses.elements.map (fun cell =>
      layerNumericPlainCellCoefficient targets oldClass eligible cell ^ (row.val cell).val)).prod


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

section
variable {R : Type u} {T : Type w}
noncomputable def bipartiteOutDegree (targets : FiniteListing T) (edges : R → T → Prop) (r : R) : Nat :=
  selectionSize targets.elements (edges r)

end

section
variable {V : Type u}
def levelActualRefinedKeySelection (listing : FiniteListing V) (h : V) (children : V → Prop) (ret : Option V)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) (E : V → V → Prop) : Prop :=
  (bipartiteOutDegree listing E h, levelActualReturnShot E ret h) = entryKey ∧
    (∀ tag, levelActualChildKeyHistogram listing E ret children tag = childHistogram tag) ∧
    levelActualReturnInDegree listing E ret = returnIn

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
abbrev RecursiveLevelLookup := ∀ parentSize marks children : Nat, ∀ returned : Bool,
  LevelFiniteRefinedKey parentSize children → Nat


def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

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

theorem scalar_records_finite {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) : Finite (LayerPlainProductionRecord cones focus cache) := by sorry

theorem refined_fresh_rows_finite (fresh : Nat) :
    Finite (NumericPopulationRow fresh layerOutgoingCellClasses) := by sorry

def plainPickerKey (regime : LayerIncomingRegime) : Nat×Nat×Nat :=
  LayerIncomingRegime.casesOn regime (0,0,1)
    (fun direct => (1,0,bitValue direct)) (fun direct => (0,1,bitValue direct)) (0,0,0)

def plainPickerSign (regime : LayerIncomingRegime) : Int :=
  LayerIncomingRegime.casesOn regime 1 (fun _ => 1) (fun _ => -1) (-1)

def plainPickerRegimes (kind : LayerConePickerKind) : List LayerIncomingRegime :=
  LayerConePickerKind.casesOn kind
    [.unconstrained false,.unconstrained true]
    [.unconstrained false,.unconstrained true,.singleton]
    [.unconstrained false,.unconstrained true,.pinned false,.pinned true]

def plainPickerCells (kind : LayerConePickerKind) : FiniteWeightedTable LayerConePickerKey :=
  (plainPickerRegimes kind).map (fun regime => (plainPickerKey regime,plainPickerSign regime))

def plainReturnTable (present : Bool) : FiniteWeightedTable LayerConePickerKey :=
  Bool.rec [((0,0,0),1)] (plainPickerCells .late) present

def plainPickerFold (kinds : List LayerConePickerKind) : FiniteWeightedTable LayerConePickerKey :=
  kinds.foldr (fun kind tail => layerConePickerConvolve tail (plainPickerCells kind)) [((0,0,0),1)]

def plainPickerGroups (plain single late : Nat) : FiniteWeightedTable LayerConePickerKey :=
  plainPickerFold (List.replicate plain .plain ++ List.replicate single .single ++ List.replicate late .late)

def plainPacketTransition (plain single late : Nat) (returnPresent : Bool)
    (fresh : LayerFreshPacketCounts) (continuation : LayerPlainRegimeSummary → Int) : Int :=
  weightedTableObservation (plainPickerGroups plain single late) (fun cone =>
    weightedTableObservation (plainReturnTable returnPresent) (fun ret =>
      AlternatingSign (layerFreshPacketPinned fresh) * continuation
        (layerPlainPacketSummary cone fresh (layerReturnPacketPrevious ret) (layerReturnPacketOlder ret) ret.snd.snd)))

def refinedIncomingMass {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (observe : LayerPlainRegimeSummary → Int) : Int :=
  let kinds := layerPlainProductionCacheConeKinds cones focus cache chosen
  letI := refined_fresh_rows_finite fresh
  populationSum (fun row : NumericPopulationRow fresh layerOutgoingCellClasses =>
    (numericSequentialMultinomial fresh (layerOutgoingCellClasses.elements.map (fun code => (row.val code).val)) : Int) *
      plainPacketTransition (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds)
        (layerConePickerKindCount .late kinds) pickedReturn (fun code => (row.val code).val) observe)

def scalarDenseClassKey (counts : Bool → Bool×Bool → Nat) : LayerPlainProductionClassKey :=
  (layerPlainProductionClassList (fun positive => counts false (positive,false) + counts false (positive,true) +
    counts true (positive,false) + counts true (positive,true)),
    counts false (false,true) + counts false (true,true) + counts true (false,true) + counts true (true,true))


def scalarPairCounts {zeroTotal oneTotal : Nat} (first : NumericPopulationVector zeroTotal (Bool×Bool))
    (second : NumericPopulationVector oneTotal (Bool×Bool)) (old : Bool) (cell : Bool×Bool) : Nat :=
  Bool.rec (first cell).val (second cell).val old


def scalarDenseClassMass (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (observe : LayerPlainProductionClassKey → Int) : Int :=
  letI := refined_fresh_rows_finite (populations false)
  letI := refined_fresh_rows_finite (populations true)
  populationSum (fun first : NumericPopulationRow (populations false) layerOutgoingCellClasses =>
    populationSum (fun second : NumericPopulationRow (populations true) layerOutgoingCellClasses =>
      ((layerPlainFourRowCoefficient (populations false) targets false eligible first *
        layerPlainFourRowCoefficient (populations true) targets true eligible second : Nat) : Int) *
          observe (scalarDenseClassKey (scalarPairCounts first.val second.val))))

def scalarDenseBothMass {C : Type u} (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary) (observe : LayerPlainProductionClassKey → Int) : Int :=
  scalarDenseClassMass (fun positive => if positive then 0 else cache.previousPhysical)
    summary.previousTargets summary.previousReturn (fun previous =>
      scalarDenseClassMass cache.olderPhysical summary.olderTargets summary.olderReturn (fun older =>
        observe (layerPlainProductionBothClassKey previous older)))

def scalarBothMass {C : Type u} (cache : LayerPlainProductionCacheData C) (summary : LayerPlainRegimeSummary)
    (observe : LayerPlainProductionClassKey → Int) : Int :=
  scalarDenseBothMass cache summary observe

def scalarClassStep {C : Type u} (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  scalarBothMass cache summary (fun outcome =>
    let transition := layerPlainProductionClassTransition cache chosen fresh pickedReturn summary outcome
    layerPlainProductionShiftLookup transition.snd key (lookup transition.fst))

def scalarRecordStep {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRecord cones focus cache) (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  if layerPlainProductionCacheFirstCheck cones cache=true then
    let transition := layerPlainProductionInitialTransition cones cache chosen fresh pickedReturn
    layerPlainProductionShiftLookup transition.snd key (lookup transition.fst)
  else refinedIncomingMass cones focus cache chosen fresh pickedReturn (fun summary =>
    scalarClassStep cache chosen fresh pickedReturn summary lookup key)

def scalarCheckedStep {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  letI := scalar_records_finite cones focus cache
  populationSum (fun record : LayerPlainProductionRecord cones focus cache =>
    if layerPlainProductionFedRecordCheck cones focus cache record.val=true then
      (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
        scalarRecordStep cones focus cache record lookup key else 0)

def scalarPlainFuel {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (fuel : Nat) : ScalarPlainLookup C :=
  Nat.rec (fun cache key => layerPlainProductionZeroLookup cones cache key)
    (fun _ prior cache key => layerPlainProductionZeroLookup cones cache key +
      scalarCheckedStep cones focus cache prior key) fuel

def scalarPlainValue {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (key : Nat×Nat×Bool) : Int :=
  scalarPlainFuel cones focus (layerPlainProductionCacheRemaining cones cache) cache key

def recursiveMaskedFocus {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (forest : RootedFocusForest C) (allowed up : C → Bool) (physical : Nat)
    (returned : Bool) (key : Nat×Nat×Bool) : Int :=
  if ∀ c, ¬ allowed c=true → ∃ a, forest.val a=some c then
    if (fun c => forest.val c=none)=(fun c => up c=true) then
      scalarPlainValue cones forest.val (layerPlainProductionRootCache C physical returned)
        key else 0 else 0

theorem focus_forests_finite {C : Type u} (cones : FiniteListing C) : Finite (RootedFocusForest C) := by sorry

def recursiveAllFocus {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (allowed up : C → Bool) (physical : Nat) (returned : Bool) (key : Nat×Nat×Bool) : Int :=
  letI := focus_forests_finite cones
  populationSum (fun forest : RootedFocusForest C =>
    recursiveMaskedFocus cones forest allowed up physical returned key)


def recursiveForcedAssemblyCount (cones : Nat) (allowed forced : Fin cones → Bool)
    (physical : Nat) (returned : Bool) (key : Nat×Nat×Bool) : Nat :=
  (populationSum (fun up : Fin cones → Bool =>
    if ∀ c, forced c=true → up c=true then
      recursiveAllFocus (finListing cones) allowed up physical returned key else 0)).toNat

def recursiveSlotAssembly {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returned : Bool) (key : Nat×Nat×Bool) : Nat :=
  recursiveForcedAssemblyCount c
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

def recursiveConvolution {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returned : Bool) {bound childBudget : Nat}
    (target : LevelFiniteRefinedKey bound childBudget)
    (coefficients : ∀ i, LevelSlotRecursiveKey (signatures i) → Nat) : Nat :=
  populationSum (fun key : LevelAssemblyFinitePlainKey c freeCount =>
    recursiveSlotAssembly signatures freeCount returned (levelAssemblyFinitePlainKeyValue key) *
      populationSum (fun word : ∀ i, LevelSlotRecursiveKey (signatures i) =>
        populationProduct (fun i : Fin c => coefficients i (word i)) *
          recursiveOwnMass signatures (levelAssemblyFinitePlainKeyValue key) word target))

def recursiveStratum (parentSize marks children : Nat) (returned : Bool) (cones : Nat)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ word : LevelSlotSignatureWord parentSize cones,
      ∀ i, LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  letI := recursive_signatures_finite parentSize cones
  populationSum (fun word : LevelSlotSignatureWord parentSize cones =>
    recursiveCompleteLabels marks children (parentSize-marks-children-bitValue returned)
      returned (levelSlotSignatureWordList word) *
    recursiveConvolution (fun i => (word.val i).val)
      (levelSlotRecursiveFreeCount parentSize (fun i => (word.val i).val))
      (levelSlotRecursiveResidualReturn returned (fun i => (word.val i).val)) target (coefficients word)) / cones.factorial

def recursiveOuter (parentSize marks children : Nat) (returned : Bool)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ cones : Fin (parentSize+1), ∀ word : LevelSlotSignatureWord parentSize cones.val,
      ∀ i, LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  populationSum (fun cones : Fin (parentSize+1) =>
    recursiveStratum parentSize marks children returned cones.val target (coefficients cones))

def recursiveLevelStep (prior : RecursiveLevelLookup) : RecursiveLevelLookup :=
  fun parentSize marks children returned target =>
    if marks+children+bitValue returned≤parentSize then
      recursiveOuter parentSize marks children returned target (fun _ word i key =>
        prior ((word.val i).val.size-1) (levelSlotRecursiveMarkBudget (word.val i).val)
          (levelSlotRecursiveChildBudget (word.val i).val) (word.val i).val.absorbed key)
    else 0


def recursiveLevelFuel (fuel : Nat) : RecursiveLevelLookup :=
  Nat.rec (fun _ _ _ _ _ => 0) (fun _ prior => recursiveLevelStep prior) fuel


def recursiveLevelValue (parentSize marks children : Nat) (returned : Bool)
    (target : LevelFiniteRefinedKey parentSize children) : Nat :=
  recursiveLevelFuel (parentSize+1) parentSize marks children returned target

def recursiveChildHistogram {dimension children : Nat} (word : LevelChildDegreeWord dimension children)
    (tag : LevelBoundedDegreeShot dimension) : Nat := Nat.card {child : Fin children // word child=tag}

def recursiveChildReturnCheck {dimension children : Nat} (word : LevelChildDegreeWord dimension children)
    (returnIn : Nat) (key : LevelFiniteRefinedKey dimension children) : Bool :=
  decide ((∀ tag, levelFiniteFullChildHistogram key tag=recursiveChildHistogram word tag) ∧ key.2.2.val=returnIn)

def recursiveLevelMarginal (dimension marks children : Nat) (returned : Bool)
    (selected : LevelFiniteRefinedKey dimension children → Bool) : Nat :=
  populationSum (fun key : LevelFiniteRefinedKey dimension children =>
    if selected key then recursiveLevelValue dimension marks children returned key else 0)

def recursiveWordMultiplicity {dimension children : Nat} (word : LevelChildDegreeWord dimension children) : Nat :=
  Nat.card {candidate : LevelChildDegreeWord dimension children //
    ∀ tag, recursiveChildHistogram candidate tag=recursiveChildHistogram word tag}

def recursiveNamedCoefficient (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (returnIn : Nat) : Nat :=
  recursiveLevelMarginal dimension marks children returned (recursiveChildReturnCheck word returnIn) /
    recursiveWordMultiplicity word

theorem tower_return_vertex_bound (dimension marks children : Nat) :
    0 < levelNumericInputPopulation dimension marks children true (.inl true) := by sorry

def towerLevelReturn (dimension marks children : Nat) (returned : Bool) :
    Option (LevelNumericInputVertex dimension marks children returned) :=
  Bool.rec (motive := fun flag => Option (LevelNumericInputVertex dimension marks children flag))
    none (some ⟨.inl true,⟨0,tower_return_vertex_bound dimension marks children⟩⟩) returned


abbrev TowerLevelGraph (dimension marks children : Nat) (returned : Bool) :=
  LevelMarkedFlatGraph (LevelNumericInputVertex dimension marks children returned)
    (levelNumericInputEntry dimension marks children returned)
    (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
    (towerLevelReturn dimension marks children returned)


def TowerLevelSelection (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (q : Nat)
    (edges : LevelNumericInputVertex dimension marks children returned →
      LevelNumericInputVertex dimension marks children returned → Prop) : Prop :=
  (∀ child, (Nat.card {target // edges (levelNumericChildVertex dimension marks children returned child) target},
    decide (∃ r, towerLevelReturn dimension marks children returned=some r ∧
      edges (levelNumericChildVertex dimension marks children returned child) r)) =
      ((word child).1.val,(word child).2)) ∧
  Nat.card {source // ∃ r, towerLevelReturn dimension marks children returned=some r ∧ edges source r}=q


abbrev TowerLevelFiber (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (q : Nat) :=
  {graph : TowerLevelGraph dimension marks children returned //
    TowerLevelSelection dimension marks children returned word q graph.val}


def towerLevelCoefficient (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (q : Nat) : Nat :=
  if marks+children+returned.toNat≤dimension then
    Nat.card (TowerLevelFiber dimension marks children returned word q) else 0


def towerRootCoefficient (vertices children marks : Nat)
    (degrees : Fin children → Fin (vertices-1+1)) : Nat :=
  if vertices=0 then 0 else towerLevelCoefficient (vertices-1) marks children false
    (fun child => (degrees child,false)) 0

def recursiveRootCoefficient (vertices children marks : Nat)
    (degrees : Fin children → Fin (vertices-1+1)) : Nat :=
  if vertices=0 then 0 else recursiveNamedCoefficient (vertices-1) marks children false
    (fun child => (degrees child,false)) 0

structure RecursiveLevelSpecification : Prop where
  recurrence : ∀ dimension marks children returned target,
    recursiveLevelValue dimension marks children returned target=
      recursiveLevelStep recursiveLevelValue dimension marks children returned target
  smaller : ∀ dimension marks children returned target (first second : RecursiveLevelLookup),
    (∀ size, size<dimension → ∀ a b flag key, first size a b flag key=second size a b flag key) →
    recursiveLevelStep first dimension marks children returned target=
      recursiveLevelStep second dimension marks children returned target
  fuel : ∀ fuel dimension, dimension<fuel → ∀ marks children returned target,
    recursiveLevelFuel fuel dimension marks children returned target=
      recursiveLevelValue dimension marks children returned target
  invalid : ∀ dimension marks children returned target,
    ¬ marks+children+bitValue returned≤dimension → recursiveLevelValue dimension marks children returned target=0
  graph : ∀ {V : Type u} (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V},
    LevelSlotColorSpec h marks children ret →
    ∀ target : LevelFiniteRefinedKey (listing.elements.length-1) (selectionSize listing.elements children),
    Nat.card {graph : LevelMarkedFlatGraph V h (fun vertex => marks vertex ∨ children vertex) ret //
      levelActualRefinedKeySelection listing h children ret (levelFiniteRefinedEntry target)
        (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) graph.val} =
      recursiveLevelValue (listing.elements.length-1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome target
  named : ∀ dimension marks children returned word returnIn,
    recursiveNamedCoefficient dimension marks children returned word returnIn=
      towerLevelCoefficient dimension marks children returned word returnIn
  root : ∀ vertices children marks degrees,
    recursiveRootCoefficient vertices children marks degrees=towerRootCoefficient vertices children marks degrees
  orbit_positive : ∀ {dimension children : Nat} (word : LevelChildDegreeWord dimension children),
    0<recursiveWordMultiplicity word
  exact_division : ∀ dimension marks children returned word returnIn,
    marks+children+bitValue returned≤dimension → recursiveWordMultiplicity word ∣
      recursiveLevelMarginal dimension marks children returned (recursiveChildReturnCheck word returnIn)

theorem recursive_level_package : RecursiveLevelSpecification.{u} := by sorry

end ReducibleFlow.Statement
