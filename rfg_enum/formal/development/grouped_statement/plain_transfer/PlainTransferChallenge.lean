module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
universe q u v w z

section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
section
variable {C : Type u}
structure LayerPlainProductionCacheData (C : Type u) where
  previousCones : C → Bool
  olderCones : C → Bool
  previousPhysical : Nat
  olderPhysical : Bool → Nat
  unplacedPhysical : Nat
  returnStatus : Nat

def layerPlainProductionCacheTerminalWeight (cache : LayerPlainProductionCacheData C) : Nat :=
  2 ^ cache.olderPhysical true

def LayerPlainProductionCacheFirst (cache : LayerPlainProductionCacheData C) : Prop :=
  (∀ c, cache.previousCones c = false ∧ cache.olderCones c = false) ∧
    cache.previousPhysical = 0 ∧ cache.olderPhysical false = 0 ∧
      cache.olderPhysical true = 0 ∧ cache.returnStatus ≠ 2

structure LayerPlainProductionCacheValid (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) : Prop where
  disjoint : ∀ c, cache.previousCones c = true → cache.olderCones c = false
  focusOlder : ∀ a c, focus a = some c →
    (cache.previousCones c = true ∨ cache.olderCones c = true) → cache.olderCones a = true
  returnBound : cache.returnStatus ≤ 2
  occupied : LayerPlainProductionCacheFirst cache ∨ (∃ c, cache.previousCones c = true) ∨
    0 < cache.previousPhysical ∨ cache.returnStatus = 2

def layerPlainProductionRootCache (C : Type u) (physical : Nat) (returnPresent : Bool) :
    LayerPlainProductionCacheData C where
  previousCones := fun _ => false
  olderCones := fun _ => false
  previousPhysical := 0
  olderPhysical := fun _ => 0
  unplacedPhysical := physical
  returnStatus := if returnPresent then 1 else 0

abbrev LayerPlainProductionLookup (focus : C → Option C) :=
  ∀ cache : LayerPlainProductionCacheData C, LayerPlainProductionCacheValid focus cache →
    (Nat × Nat × Bool) → Int


abbrev LayerPlainProductionRawRecord (cache : LayerPlainProductionCacheData C) :=
  ((C → Bool) × Bool) × Fin (cache.unplacedPhysical + 1)


def layerPlainProductionCacheNext (old : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (merged : Bool → Nat) (returnChosen : Bool) :
    LayerPlainProductionCacheData C where
  previousCones := chosen
  olderCones c := old.previousCones c || old.olderCones c
  previousPhysical := fresh
  olderPhysical := merged
  unplacedPhysical := old.unplacedPhysical - fresh
  returnStatus := if returnChosen then 2 else old.returnStatus

structure LayerPlainProductionSelectionSpec (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : Prop where
  conesUnplaced : ∀ c, chosen c = true → cache.previousCones c = false ∧ cache.olderCones c = false
  conesReady : ∀ a c, focus a = some c → chosen c = true →
    cache.previousCones a = true ∨ cache.olderCones a = true
  returnPending : pickedReturn = true → cache.returnStatus = 1
  freshBound : fresh ≤ cache.unplacedPhysical
  nonempty : (∃ c, chosen c = true) ∨ pickedReturn = true ∨ 0 < fresh

theorem layer_plain_cache_next_valid (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (merged : Bool → Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn) :
    LayerPlainProductionCacheValid focus
      (layerPlainProductionCacheNext cache chosen fresh merged pickedReturn) := by sorry

theorem layer_plain_raw_root_cache_valid (focus : C → Option C) (physical : Nat) (returnPresent : Bool) :
    LayerPlainProductionCacheValid focus (layerPlainProductionRootCache C physical returnPresent) := by sorry

end

section
variable {A : Type u}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

theorem sum_map_single_weight [DecidableEq A] {labels : List A} (nodup : labels.Nodup)
    (a : A) (member : a ∈ labels) (weight : Nat) :
    (labels.map (fun b => if b = a then weight else 0)).sum = weight := by sorry

end

section
variable {C : Type u}
def layerPlainProductionCacheTerminalCheck (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Bool :=
  cones.elements.all (fun c => cache.previousCones c || cache.olderCones c) &&
    decide (cache.unplacedPhysical = 0 ∧ cache.returnStatus ≠ 1)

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

def layerPlainProductionSingletonForcedCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (target : C) : Bool :=
  cones.elements.any (fun c => decide (focus c = some target) &&
    cones.elements.all (fun a => decide (focus a = some target → a = c)))

def layerPlainProductionSelectedSize (cones : FiniteListing C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : Nat :=
  (cones.elements.filter chosen).length + fresh + (if pickedReturn then 1 else 0)


def layerPlainProductionInitialTransition (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) :
    LayerPlainProductionCacheData C × (Nat × Nat × Bool) :=
  (layerPlainProductionCacheNext cache chosen fresh (fun _ => 0) pickedReturn,
    (layerPlainProductionSelectedSize cones chosen fresh pickedReturn, 0, pickedReturn))

theorem layer_plain_cache_record_legal [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRecord cones focus cache) :
    LayerPlainProductionSelectionSpec focus cache record.val.fst.fst record.val.snd.val record.val.fst.snd := by sorry

def layerPlainProductionCacheRemaining (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Nat :=
  (cones.elements.filter (fun c => !(cache.previousCones c || cache.olderCones c))).length +
    cache.unplacedPhysical + (if cache.returnStatus = 1 then 1 else 0)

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

def bitValue : Bool → Nat
  | false => 0
  | true => 1

def boolListing : FiniteListing Bool where
  elements := [false, true]
  nodup := by simp
  complete := by intro b; cases b <;> simp

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

def numericWeakCompositions : Nat → Nat → List (List Nat)
  | 0, total => if total = 0 then [[]] else []
  | 1, total => [[total]]
  | arity + 2, total => (List.range (total + 1)).flatMap (fun first =>
      (numericWeakCompositions (arity + 1) (total - first)).map (fun rest => first :: rest))

structure LayerPlainRegimeSummary where
  previousTargets : Nat
  olderTargets : Nat
  previousReturn : Bool
  olderReturn : Bool
  direct : Nat
  returnDirect : Nat
  deriving DecidableEq

inductive LayerConePickerKind where
  | plain
  | single
  | late
  deriving DecidableEq

def layerConePickerKindCount (kind : LayerConePickerKind) (kinds : List LayerConePickerKind) : Nat :=
  kinds.countP (fun other => decide (other = kind))

def Binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => Binomial n k + Binomial n (k + 1)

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

def layerConePickerRawConvolve (first second : FiniteWeightedTable LayerConePickerKey) :
    FiniteWeightedTable LayerConePickerKey :=
  first.flatMap (fun entry => second.map (fun other =>
    (layerConePickerKeyAdd entry.fst other.fst, entry.snd * other.snd)))


def layerConePickerConvolve (first second : FiniteWeightedTable LayerConePickerKey) :
    FiniteWeightedTable LayerConePickerKey :=
  weightedTableCompact (layerConePickerRawConvolve first second)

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

def layerPlainProductionShiftLookup (offset key : Nat × Nat × Bool)
    (lookup : (Nat × Nat × Bool) → Int) : Int :=
  if offset.fst ≤ key.fst ∧ offset.snd.fst ≤ key.snd.fst then
    let direct := key.fst - offset.fst
    let indegree := key.snd.fst - offset.snd.fst
    if offset.snd.snd then
      if key.snd.snd then lookup (direct, indegree, false) + lookup (direct, indegree, true) else 0
    else lookup (direct, indegree, key.snd.snd)
  else 0

abbrev LayerPlainProductionClassKey := List (Bool × Nat) × Nat

def layerPlainProductionCells (targets : Nat) (oldClass eligible : Bool) : List (Bool × Bool) :=
  let oneReturn (bit : Bool) :=
    if oldClass then [(true, bit)]
    else [(false, bit)] ++ if targets = 0 then [] else [(true, bit)]
  oneReturn false ++ if eligible then oneReturn true else []

def layerNumericPlainCellCoefficient (targets : Nat) (oldClass eligible : Bool) (cell : Bool × Bool) : Nat :=
  if cell.snd = true → eligible = true then
    (if oldClass then (if cell.fst then 2 ^ targets else 0)
      else (if cell.fst then 2 ^ targets - 1 else 1))
  else 0

theorem layer_plain_production_cells_support (targets : Nat) (oldClass eligible : Bool) (cell : Bool × Bool) :
    cell ∈ layerPlainProductionCells targets oldClass eligible ↔
      layerNumericPlainCellCoefficient targets oldClass eligible cell ≠ 0 := by sorry

abbrev LayerPlainProductionCell (targets : Nat) (oldClass eligible : Bool) :=
  {cell : Bool × Bool // layerNumericPlainCellCoefficient targets oldClass eligible cell ≠ 0}


def layerPlainProductionClassLookup (classes : List (Bool × Nat)) (positive : Bool) : Nat :=
  (classes.map (fun entry => if entry.fst = positive then entry.snd else 0)).sum

def layerPlainProductionClassList (counts : Bool → Nat) : List (Bool × Nat) :=
  (if counts false = 0 then [] else [(false, counts false)]) ++
    (if counts true = 0 then [] else [(true, counts true)])

def layerPlainProductionMergeClasses (first second : List (Bool × Nat)) : List (Bool × Nat) :=
  layerPlainProductionClassList (fun positive =>
    layerPlainProductionClassLookup first positive + layerPlainProductionClassLookup second positive)

def layerPlainProductionBothClassKey (previous older : LayerPlainProductionClassKey) :
    LayerPlainProductionClassKey :=
  (layerPlainProductionMergeClasses previous.fst older.fst, previous.snd + older.snd)

theorem layer_plain_production_cells_nodup (targets : Nat) (oldClass eligible : Bool) :
    (layerPlainProductionCells targets oldClass eligible).Nodup := by sorry

def layerPlainProductionCellListing (targets : Nat) (oldClass eligible : Bool) :
    FiniteListing (LayerPlainProductionCell targets oldClass eligible) where
  elements := (layerPlainProductionCells targets oldClass eligible).attach.map (fun cell =>
    ⟨cell.val, (layer_plain_production_cells_support targets oldClass eligible cell.val).mp cell.property⟩)
  nodup := by
    have attached : (layerPlainProductionCells targets oldClass eligible).attach.Nodup := by
      have mapped : ((layerPlainProductionCells targets oldClass eligible).attach.map Subtype.val).Nodup := by
        rw [List.attach_map_subtype_val]
        exact layer_plain_production_cells_nodup targets oldClass eligible
      exact List.Pairwise.of_map Subtype.val (fun first second different same =>
        different (congrArg Subtype.val same)) mapped
    apply List.Pairwise.map _ _ attached
    intro first second different same
    apply different
    exact Subtype.ext (congrArg (fun cell : LayerPlainProductionCell targets oldClass eligible => cell.val) same)
  complete cell := by
    have member := (layer_plain_production_cells_support targets oldClass eligible cell.val).mpr cell.property
    exact List.mem_map.mpr ⟨⟨cell.val, member⟩, List.mem_attach _ _, Subtype.ext rfl⟩

theorem numeric_weak_compositions_nodup (arity total : Nat) :
    (numericWeakCompositions arity total).Nodup := by sorry

theorem numeric_weak_compositions_mem (arity total : Nat) (row : List Nat) :
    row ∈ numericWeakCompositions arity total ↔ row.length = arity ∧ row.sum = total := by sorry

theorem nat_member_le_list_sum {n : Nat} {values : List Nat} (member : n ∈ values) : n ≤ values.sum := by sorry

theorem layerPlainProductionFirstCell._proof_1 (targets : Nat) (oldClass eligible : Bool) :
    layerNumericPlainCellCoefficient targets oldClass eligible (oldClass, false) ≠ 0 := by sorry

def layerPlainProductionFirstCell (targets : Nat) (oldClass eligible : Bool) :
    LayerPlainProductionCell targets oldClass eligible :=
  ⟨(oldClass, false), layerPlainProductionFirstCell._proof_1 targets oldClass eligible⟩

section
variable {V : Type u}
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

def RootedFocusForest (V : Type u) :=
  {focus : V → Option V // Acyclic (fun a b => focus a = some b)}

def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v


def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


def ConeAvoidCoverage (E : V → V → Prop) (root : V) (cones : V → Prop) : Prop :=
  Flow E root ∧ ∀ i, cones i → ∀ v, v ≠ i → Reach (deleteVertex E i) root v

noncomputable def selectionSize (labels : List V) (selected : V → Prop) : Nat := by
  classical
  exact (labels.filter (fun v => decide (selected v))).length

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

section
variable {A : Type u} {B : A → Type w}
def piSet [DecidableEq A] (g : ∀ a, B a) (a : A) (b : B a) (x : A) : B x :=
  if same : x = a then same.symm ▸ b else g x

def piCandidates [DecidableEq A] (values : ∀ a, List (B a)) (defaultValue : ∀ a, B a) :
    List A → List (∀ a, B a)
  | [] => [defaultValue]
  | a :: xs => (piCandidates values defaultValue xs).flatMap
      (fun g => (values a).map (fun b => piSet g a b))

theorem piCandidates_nodup [DecidableEq A] (values : ∀ a, List (B a)) (defaultValue : ∀ a, B a)
    {xs : List A} (nodup : xs.Nodup) (rowNodup : ∀ a, (values a).Nodup) :
    (piCandidates values defaultValue xs).Nodup := by sorry

theorem piCandidates_cover [DecidableEq A] (values : ∀ a, List (B a))
    (defaultValue : ∀ a, B a) (complete : ∀ a b, b ∈ values a) (xs : List A) (f : ∀ a, B a) :
    ∃ g, g ∈ piCandidates values defaultValue xs ∧ ∀ a, a ∈ xs → g a = f a := by sorry

def computablePiListing [DecidableEq A] (domain : FiniteListing A)
    (fibers : ∀ a, FiniteListing (B a)) (fallback : ∀ a, B a) : FiniteListing (∀ a, B a) where
  elements := piCandidates (fun a => (fibers a).elements) fallback domain.elements
  nodup := piCandidates_nodup _ _ domain.nodup (fun a => (fibers a).nodup)
  complete := by
    intro f
    obtain ⟨g, member, agrees⟩ := piCandidates_cover (fun a => (fibers a).elements)
      fallback (fun a => (fibers a).complete) domain.elements f
    have same : g = f := funext (fun a => agrees a (domain.complete a))
    exact same ▸ member

end

section
variable {C : Type u}
def layerPlainProductionRawRecordListing [DecidableEq C] (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : FiniteListing (LayerPlainProductionRawRecord cache) :=
  productListing
    (productListing (computablePiListing cones (fun _ => boolListing) (fun _ => false)) boolListing)
    (finListing (cache.unplacedPhysical + 1))

def layerPlainProductionRecordListing [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :
    FiniteListing (LayerPlainProductionRecord cones focus cache) where
  elements := ((layerPlainProductionRawRecordListing cones cache).elements.filter
    (layerPlainProductionRecordCheck cones focus cache)).attach.map
      (fun record => ⟨record.val, (List.mem_filter.mp record.property).2⟩)
  nodup := by
    let filtered := (layerPlainProductionRawRecordListing cones cache).elements.filter
      (layerPlainProductionRecordCheck cones focus cache)
    have clean : filtered.Nodup := (layerPlainProductionRawRecordListing cones cache).nodup.filter _
    have attached : filtered.attach.Nodup := by
      have mapped : (filtered.attach.map Subtype.val).Nodup := by
        rw [List.attach_map_subtype_val]
        exact clean
      exact List.Pairwise.of_map Subtype.val
        (fun first second different same => different (congrArg Subtype.val same)) mapped
    apply List.Pairwise.map _ _ attached
    intro first second different same
    apply different
    exact Subtype.ext (congrArg (fun record : LayerPlainProductionRecord cones focus cache => record.val) same)
  complete record := by
    have member := List.mem_filter.mpr
      ⟨(layerPlainProductionRawRecordListing cones cache).complete record.val, record.property⟩
    exact List.mem_map.mpr ⟨⟨record.val, member⟩, List.mem_attach _ _, Subtype.ext rfl⟩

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

theorem layer_plain_class_transition_valid (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary) (outcome : LayerPlainProductionClassKey) :
    LayerPlainProductionCacheValid focus
      (layerPlainProductionClassTransition cache chosen fresh pickedReturn summary outcome).fst := by sorry

end

section
variable {I : Type u}
abbrev NumericPopulationVector (total : Nat) (I : Type u) := I → Fin (total + 1)

abbrev NumericPopulationRow (total : Nat) (classes : FiniteListing I) :=
  {counts : NumericPopulationVector total I //
    (classes.elements.map (fun i => (counts i).val)).sum = total}

abbrev NumericCompositionRow (total : Nat) (classes : FiniteListing I) :=
  {parts : List Nat // parts ∈ numericWeakCompositions classes.elements.length total}


def numericCompositionRowListing (total : Nat) (classes : FiniteListing I) :
    FiniteListing (NumericCompositionRow total classes) where
  elements := (numericWeakCompositions classes.elements.length total).attach
  nodup := by
    have mapped : ((numericWeakCompositions classes.elements.length total).attach.map Subtype.val).Nodup := by
      rw [List.attach_map_subtype_val]
      exact numeric_weak_compositions_nodup classes.elements.length total
    exact List.Pairwise.of_map Subtype.val (fun first second different same =>
      different (congrArg Subtype.val same)) mapped
  complete := List.mem_attach _


def numericCompositionVector [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (row : NumericCompositionRow total classes) : NumericPopulationVector total I := fun i =>
  let bound : classes.elements.idxOf i < row.val.length := by
    rw [((numeric_weak_compositions_mem classes.elements.length total row.val).mp row.property).1]
    exact List.idxOf_lt_length_of_mem (classes.complete i)
  ⟨row.val[classes.elements.idxOf i]'bound, by
    have member : row.val[classes.elements.idxOf i]'bound ∈ row.val := List.getElem_mem bound
    have below := nat_member_le_list_sum member
    rw [((numeric_weak_compositions_mem classes.elements.length total row.val).mp row.property).2] at below
    omega⟩

def numericPopulationParts (total : Nat) (classes : FiniteListing I)
    (counts : NumericPopulationRow total classes) : NumericCompositionRow total classes :=
  ⟨classes.elements.map (fun i => (counts.val i).val),
    (numeric_weak_compositions_mem classes.elements.length total _).mpr
      ⟨List.length_map (fun i => (counts.val i).val), counts.property⟩⟩

theorem numeric_composition_vector_parts [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (row : NumericCompositionRow total classes) :
    (classes.elements.map (fun i => (numericCompositionVector total classes row i).val)) = row.val := by sorry

def numericCompositionPopulation [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (row : NumericCompositionRow total classes) : NumericPopulationRow total classes :=
  ⟨numericCompositionVector total classes row, by
    rw [numeric_composition_vector_parts]
    exact ((numeric_weak_compositions_mem classes.elements.length total row.val).mp row.property).2⟩

theorem numeric_composition_population_inverse [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (row : NumericCompositionRow total classes) :
    numericPopulationParts total classes (numericCompositionPopulation total classes row) = row := by sorry

theorem numeric_population_parts_inverse [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (counts : NumericPopulationRow total classes) :
    numericCompositionPopulation total classes (numericPopulationParts total classes counts) = counts := by sorry

def numericPopulationRowListing [DecidableEq I] (total : Nat) (classes : FiniteListing I) :
    FiniteListing (NumericPopulationRow total classes) where
  elements := (numericCompositionRowListing total classes).elements.map (numericCompositionPopulation total classes)
  nodup := by
    apply List.Pairwise.map (numericCompositionPopulation total classes) _ (numericCompositionRowListing total classes).nodup
    intro first second different same
    apply different
    have decoded := congrArg (numericPopulationParts total classes) same
    rw [numeric_composition_population_inverse, numeric_composition_population_inverse] at decoded
    exact decoded
  complete counts := List.mem_map.mpr ⟨numericPopulationParts total classes counts,
    (numericCompositionRowListing total classes).complete _, numeric_population_parts_inverse total classes counts⟩

end

def layerOutgoingCellClasses : FiniteListing (Bool × Bool) :=
  productListing boolListing boolListing

abbrev LayerPlainPrunedRow (total targets : Nat) (oldClass eligible : Bool) :=
  NumericPopulationRow total (layerPlainProductionCellListing targets oldClass eligible)

def layerPlainPrunedRowFallback (total targets : Nat) (oldClass eligible : Bool) :
    LayerPlainPrunedRow total targets oldClass eligible :=
  ⟨fun cell => ⟨if cell = layerPlainProductionFirstCell targets oldClass eligible then total else 0,
    by split <;> omega⟩, by
    change ((layerPlainProductionCellListing targets oldClass eligible).elements.map
      (fun cell => if cell = layerPlainProductionFirstCell targets oldClass eligible then total else 0)).sum = total
    exact sum_map_single_weight (layerPlainProductionCellListing targets oldClass eligible).nodup
      (layerPlainProductionFirstCell targets oldClass eligible)
      ((layerPlainProductionCellListing targets oldClass eligible).complete _) total⟩

abbrev LayerPlainProductionClassRows (populations : Bool → Nat) (targets : Nat) (eligible : Bool) :=
  ∀ positive : Bool, LayerPlainPrunedRow (populations positive) targets positive eligible

def layerPlainProductionClassRowsListing (populations : Bool → Nat) (targets : Nat) (eligible : Bool) :
    FiniteListing (LayerPlainProductionClassRows populations targets eligible) :=
  computablePiListing boolListing
    (fun positive => numericPopulationRowListing (populations positive)
      (layerPlainProductionCellListing targets positive eligible))
    (fun positive => layerPlainPrunedRowFallback (populations positive) targets positive eligible)

abbrev LayerPlainProductionBothRows (previous older : Bool → Nat) (previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) :=
  LayerPlainProductionClassRows previous previousTargets previousReturn ×
    LayerPlainProductionClassRows older olderTargets olderReturn

def layerPlainProductionBothRowsListing (previous older : Bool → Nat) (previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) :
    FiniteListing (LayerPlainProductionBothRows previous older previousTargets olderTargets previousReturn olderReturn) :=
  productListing (layerPlainProductionClassRowsListing previous previousTargets previousReturn)
    (layerPlainProductionClassRowsListing older olderTargets olderReturn)


def layerPlainPrunedRowCoefficient (total targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainPrunedRow total targets oldClass eligible) : Nat :=
  numericSequentialMultinomial total
    (numericPopulationParts total (layerPlainProductionCellListing targets oldClass eligible) row).val *
    ((layerPlainProductionCellListing targets oldClass eligible).elements.map (fun cell =>
      layerNumericPlainCellCoefficient targets oldClass eligible cell.val ^ (row.val cell).val)).prod

def layerPlainProductionClassCoefficient (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) : Nat :=
  (boolListing.elements.map (fun positive =>
    layerPlainPrunedRowCoefficient (populations positive) targets positive eligible (rows positive))).prod

def layerPlainPrunedVector (total targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainPrunedRow total targets oldClass eligible) : NumericPopulationVector total (Bool × Bool) :=
  fun cell => if hit : cell ∈ layerPlainProductionCells targets oldClass eligible then
    row.val ⟨cell, (layer_plain_production_cells_support targets oldClass eligible cell).mp hit⟩
  else ⟨0, Nat.zero_lt_succ total⟩

def layerPlainProductionClassRowCount (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) (oldPositive : Bool)
    (cell : Bool × Bool) : Nat :=
  (layerPlainPrunedVector (populations oldPositive) targets oldPositive eligible (rows oldPositive) cell).val

def layerPlainProductionClassReturnIncrement (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) : Nat :=
  layerPlainProductionClassRowCount populations targets eligible rows false (false, true) +
    layerPlainProductionClassRowCount populations targets eligible rows false (true, true) +
    layerPlainProductionClassRowCount populations targets eligible rows true (false, true) +
    layerPlainProductionClassRowCount populations targets eligible rows true (true, true)

def layerPlainProductionClassOutput (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) (positive : Bool) : Nat :=
  layerPlainProductionClassRowCount populations targets eligible rows false (positive, false) +
    layerPlainProductionClassRowCount populations targets eligible rows false (positive, true) +
    layerPlainProductionClassRowCount populations targets eligible rows true (positive, false) +
    layerPlainProductionClassRowCount populations targets eligible rows true (positive, true)

def layerPlainProductionClassOutputKey (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) : LayerPlainProductionClassKey :=
  (layerPlainProductionClassList (layerPlainProductionClassOutput populations targets eligible rows),
    layerPlainProductionClassReturnIncrement populations targets eligible rows)

def layerPlainProductionBothRawTable (previous older : Bool → Nat) (previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) : FiniteWeightedTable LayerPlainProductionClassKey :=
  (layerPlainProductionBothRowsListing previous older previousTargets olderTargets previousReturn olderReturn).elements.map
    (fun rows =>
      (layerPlainProductionBothClassKey
        (layerPlainProductionClassOutputKey previous previousTargets previousReturn rows.fst)
        (layerPlainProductionClassOutputKey older olderTargets olderReturn rows.snd),
        ((layerPlainProductionClassCoefficient previous previousTargets previousReturn rows.fst *
          layerPlainProductionClassCoefficient older olderTargets olderReturn rows.snd : Nat) : Int)))

def layerPlainProductionBothTable (previous older : Bool → Nat) (previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) : FiniteWeightedTable LayerPlainProductionClassKey :=
  weightedTableCompact (layerPlainProductionBothRawTable previous older previousTargets olderTargets previousReturn olderReturn)

section
variable {C : Type u}
def layerPlainProductionBothCacheTable (cache : LayerPlainProductionCacheData C) (summary : LayerPlainRegimeSummary) :
    FiniteWeightedTable LayerPlainProductionClassKey :=
  layerPlainProductionBothTable (fun positive => if positive then 0 else cache.previousPhysical)
    cache.olderPhysical summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn

def layerPlainProductionClassLookupStep [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary) (continuation : LayerPlainProductionLookup focus)
    (key : Nat × Nat × Bool) : Int :=
  weightedTableObservation (layerPlainProductionBothCacheTable cache summary) (fun outcome =>
    let transition := layerPlainProductionClassTransition cache chosen fresh pickedReturn summary outcome
    layerPlainProductionShiftLookup transition.snd key
      (continuation transition.fst
        (layer_plain_class_transition_valid focus cache valid chosen fresh pickedReturn legal summary outcome)))


end

section
variable {C : Type u} {F : Type w}
structure LevelAssemblyData (C : Type u) (F : Type w) where
  focus : C → Option C
  freeEdges : F → Sum C F → Prop
  direct : Sum C F → Prop

def LevelConeNode : Option (Sum C F) → Prop
  | some (.inl _) => True
  | _ => False


def levelFreeRelation (data : LevelAssemblyData C F) (a b : F) : Prop :=
  data.freeEdges a (.inr b)

def levelFocusRelation (data : LevelAssemblyData C F) (a b : C) : Prop :=
  data.focus a = some b

def levelInternalRelation (data : LevelAssemblyData C F) :
    Sum C F → Sum C F → Prop
  | .inl a, .inl b => levelFocusRelation data a b
  | .inl _, .inr _ => False
  | .inr a, b => data.freeEdges a b

def levelFedRelation (data : LevelAssemblyData C F) :
    Option (Sum C F) → Option (Sum C F) → Prop
  | none, some b => data.direct b
  | some a, some b => levelInternalRelation data a b
  | _, none => False

def LevelAssemblySpec (data : LevelAssemblyData C F) (allowed : C → Prop)
    (ret : Option F) : Prop :=
  Acyclic (levelFocusRelation data) ∧
  Acyclic (levelFreeRelation data) ∧
  (∀ r, ret = some r → ∀ v, ¬ data.freeEdges r v) ∧
  (∀ c, ¬ allowed c → ∃ a, data.focus a = some c) ∧
  ConeAvoidCoverage (levelFedRelation data) none LevelConeNode

abbrev LevelAssembly (C : Type u) (F : Type w) (allowed : C → Prop) (ret : Option F) :=
  {data : LevelAssemblyData C F // LevelAssemblySpec data allowed ret}

abbrev FixedFocusLevelAssembly (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :=
  {assembly : LevelAssembly C F allowed ret // assembly.val.focus = forest.val}

def LevelPhysicalNode (ret : Option F) : Sum C F → Prop
  | .inl _ => True
  | .inr f => ret ≠ some f

noncomputable def levelFreePlainClass (data : LevelAssemblyData C F) (ret : Option F) (f : F) : Bool :=
  decide (∃ v, LevelPhysicalNode ret v ∧ data.freeEdges f v)

noncomputable def levelPlainTerminalWeight (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : Nat :=
  2 ^ selectionSize frees.elements (fun f => levelFreePlainClass data ret f = true)


end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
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

def plainCacheIncoming {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) (continuation : LayerPlainRegimeSummary → Int) : Int :=
  let kinds := layerPlainProductionCacheConeKinds cones focus cache chosen
  ((numericPopulationRowListing fresh layerOutgoingCellClasses).elements.map (fun row =>
    (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val : Int) *
      plainPacketTransition (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds)
        (layerConePickerKindCount .late kinds) pickedReturn (fun code => (row.val code).val) continuation)).sum

def plainRecordStep {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (record : LayerPlainProductionRecord cones focus cache)
    (continuation : LayerPlainProductionLookup focus) (key : Nat×Nat×Bool) : Int :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  let legal := layer_plain_cache_record_legal cones focus cache record
  if layerPlainProductionCacheFirstCheck cones cache=true then
    let transition := layerPlainProductionInitialTransition cones cache chosen fresh pickedReturn
    layerPlainProductionShiftLookup transition.snd key (continuation transition.fst
      (layer_plain_cache_next_valid focus cache valid chosen fresh (fun _ => 0) pickedReturn legal))
  else plainCacheIncoming cones focus cache chosen fresh pickedReturn (fun summary =>
    layerPlainProductionClassLookupStep cones focus cache valid chosen fresh pickedReturn legal summary continuation key)

def plainCheckedStep {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (lookup : LayerPlainProductionLookup focus) (key : Nat×Nat×Bool) : Int :=
  ((layerPlainProductionRecordListing cones focus cache).elements.map (fun record =>
    if layerPlainProductionFedRecordCheck cones focus cache record.val=true then
      (Binomial cache.unplacedPhysical record.val.snd.val : Int) * plainRecordStep cones focus cache valid record lookup key
    else 0)).sum

def plainTransferFuel {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (fuel : Nat) : LayerPlainProductionLookup focus :=
  Nat.rec (fun cache _ key => layerPlainProductionZeroLookup cones cache key)
    (fun _ prior cache valid key => layerPlainProductionZeroLookup cones cache key +
      plainCheckedStep cones focus cache valid prior key) fuel


def plainTransferValue {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat×Nat×Bool) : Int :=
  plainTransferFuel cones focus (layerPlainProductionCacheRemaining cones cache) cache valid key


def plainTransferRoot {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) (key : Nat×Nat×Bool) : Int :=
  if ∀ c, ¬ allowed c → ∃ a, forest.val a=some c then
    plainTransferValue cones forest.val
      (layerPlainProductionRootCache C (frees.elements.length-bitValue ret.isSome) ret.isSome)
      (layer_plain_raw_root_cache_valid forest.val _ _) key else 0


def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

theorem layer_assemblies_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :
    Finite (FixedFocusLevelAssembly forest allowed ret) := by sorry

def layerAssemblyMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyData C F → Int) : Int :=
  letI := layer_assemblies_finite cones frees forest allowed ret
  populationSum (fun assembly : FixedFocusLevelAssembly forest allowed ret => weight assembly.val.val)


def plainOutputKey {C : Type u} {F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : Nat×Nat×Bool :=
  (selectionSize cones.elements (fun c => data.direct (.inl c)) +
      selectionSize frees.elements (fun f => data.direct (.inr f)),
    Option.rec 0 (fun r => selectionSize frees.elements (fun f => data.freeEdges f (.inr r))) ret,
    Option.rec false (fun r => decide (data.direct (.inr r))) ret)


def plainOutputWeight {C : Type u} {F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (ret : Option F) (key : Nat×Nat×Bool) (data : LevelAssemblyData C F) : Int :=
  if plainOutputKey cones frees data ret=key then (levelPlainTerminalWeight frees data ret : Int) else 0


structure PlainTransferSpecification : Prop where
  recurrence : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) →
    ∀ (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key,
      plainTransferValue cones focus cache valid key=layerPlainProductionZeroLookup cones cache key +
        plainCheckedStep cones focus cache valid (plainTransferValue cones focus) key
  fuel : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) →
    ∀ fuel (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key,
      layerPlainProductionCacheRemaining cones cache≤fuel →
        plainTransferFuel cones focus fuel cache valid key=plainTransferValue cones focus cache valid key
  smaller : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (first second : LayerPlainProductionLookup focus),
    (∀ child childValid leaf, layerPlainProductionCacheRemaining cones child<layerPlainProductionCacheRemaining cones cache →
      first child childValid leaf=second child childValid leaf) →
    ∀ key, plainCheckedStep cones focus cache valid first key=
      plainCheckedStep cones focus cache valid second key
  root : ∀ {C : Type u} {F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) key,
    plainTransferRoot cones frees forest allowed ret key=
      layerAssemblyMass cones frees forest allowed ret (plainOutputWeight cones frees ret key)

theorem plain_transfer_package : PlainTransferSpecification.{u} := by sorry

end ReducibleFlow.Statement
