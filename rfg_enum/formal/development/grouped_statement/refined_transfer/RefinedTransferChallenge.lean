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
abbrev LayerRefinedProductionClasses := List ((Nat × Bool) × Nat)

def layerRefinedProductionPreviousClasses (previous : Nat) : LayerRefinedProductionClasses :=
  if previous = 0 then [] else [((0, false), previous)]

def layerRefinedProductionClassHistogram (classes : LayerRefinedProductionClasses)
    (output : Nat × Bool) : Nat :=
  (classes.map (fun entry => if entry.fst = output then entry.snd else 0)).sum

def layerRefinedProductionEscapeSplit (degree total : Nat) (shot : Bool) (picked : Nat) :
    LayerRefinedProductionClasses :=
  [((degree, shot), total - picked), ((degree + 1, shot), picked)]

def layerRefinedProductionEscapeForced (total : Nat) (shot : Bool) :
    LayerRefinedProductionClasses := [((1, shot), total)]


def Binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => Binomial n k + Binomial n (k + 1)

def layerRefinedProductionClassWeightedTotal (classes : LayerRefinedProductionClasses)
    (weight : Nat × Bool → Nat) : Nat :=
  (classes.map (fun entry => entry.snd * weight entry.fst)).sum


def layerRefinedProductionPlainCounts (classes : LayerRefinedProductionClasses)
    (positive : Bool) : Nat :=
  layerRefinedProductionClassWeightedTotal classes
    (fun tag => if (tag.fst != 0) = positive then 1 else 0)

def bitValue : Bool → Nat
  | false => 0
  | true => 1

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

structure LayerPlainRegimeSummary where
  previousTargets : Nat
  olderTargets : Nat
  previousReturn : Bool
  olderReturn : Bool
  direct : Nat
  returnDirect : Nat
  deriving DecidableEq

abbrev LayerRefinedProductionClassKey := List ((Nat × Bool) × Nat) × Nat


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

def layerPlainProductionShiftLookup (offset key : Nat × Nat × Bool)
    (lookup : (Nat × Nat × Bool) → Int) : Int :=
  if offset.fst ≤ key.fst ∧ offset.snd.fst ≤ key.snd.fst then
    let direct := key.fst - offset.fst
    let indegree := key.snd.fst - offset.snd.fst
    if offset.snd.snd then
      if key.snd.snd then lookup (direct, indegree, false) + lookup (direct, indegree, true) else 0
    else lookup (direct, indegree, key.snd.snd)
  else 0

def layerRefinedProductionDropZeroClasses (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClasses :=
  classes.filter (fun entry => entry.snd != 0)

abbrev LayerEscapeClass (cap : Nat) := Fin (cap + 1) × Bool

def layerEscapeTagBefore {cap : Nat} (tag : LayerEscapeClass cap) : Nat × Bool := (tag.fst.val, tag.snd)

abbrev LayerRefinedProductionDegreeCell (targets : Nat) (oldShot eligible : Bool) :=
  {cell : Fin (targets + 1) × Bool //
    cell.snd = true → oldShot = false ∧ eligible = true}


def layerRefinedProductionDegreeCellWeight {targets : Nat} {oldShot eligible : Bool}
    (cell : LayerRefinedProductionDegreeCell targets oldShot eligible) : Nat :=
  Binomial targets cell.val.fst.val

def layerRefinedProductionDegreeCellClass (oldDegree : Nat) (oldShot : Bool)
    {targets : Nat} {eligible : Bool}
    (cell : LayerRefinedProductionDegreeCell targets oldShot eligible) : Nat × Bool :=
  (oldDegree + cell.val.fst.val, oldShot || cell.val.snd)

def layerRefinedProductionJoinClassKeys
    (first second : LayerRefinedProductionClassKey) : LayerRefinedProductionClassKey :=
  (first.fst ++ second.fst, first.snd + second.snd)

def LayerRefinedProductionClassesBounded (classes : LayerRefinedProductionClasses) (cap : Nat) : Prop :=
  ∀ entry, entry ∈ classes → entry.fst.fst ≤ cap

def LayerRefinedProductionClassesPositive (classes : LayerRefinedProductionClasses) : Prop :=
  ∀ entry, entry ∈ classes → 0 < entry.snd

def LayerRefinedProductionClassesUnique (classes : LayerRefinedProductionClasses) : Prop :=
  classes.Pairwise (fun first second => first.fst ≠ second.fst)

def LayerRefinedProductionClassReturnSupport (classes : LayerRefinedProductionClasses)
    (returnStatus : Nat) : Prop :=
  ∀ entry, entry ∈ classes → 0 < entry.snd → entry.fst.snd = true → returnStatus = 2

section
variable {C : Type u}
structure LayerPlainProductionCacheData (C : Type u) where
  previousCones : C → Bool
  olderCones : C → Bool
  previousPhysical : Nat
  olderPhysical : Bool → Nat
  unplacedPhysical : Nat
  returnStatus : Nat

structure LayerRefinedProductionCacheData (C : Type u) where
  previousCones : C → Bool
  olderCones : C → Bool
  previousPhysical : Nat
  olderPhysical : LayerRefinedProductionClasses
  unplacedPhysical : Nat
  returnStatus : Nat

def layerRefinedProductionCacheClasses (cache : LayerRefinedProductionCacheData C) :
    LayerRefinedProductionClasses :=
  layerRefinedProductionPreviousClasses cache.previousPhysical ++ cache.olderPhysical

def layerRefinedProductionCachePlain (cache : LayerRefinedProductionCacheData C) :
    LayerPlainProductionCacheData C where
  previousCones := cache.previousCones
  olderCones := cache.olderCones
  previousPhysical := cache.previousPhysical
  olderPhysical := layerRefinedProductionPlainCounts cache.olderPhysical
  unplacedPhysical := cache.unplacedPhysical
  returnStatus := cache.returnStatus

def layerRefinedProductionRootCache (C : Type u) (physical : Nat) (returnPresent : Bool) :
    LayerRefinedProductionCacheData C where
  previousCones := fun _ => false
  olderCones := fun _ => false
  previousPhysical := 0
  olderPhysical := []
  unplacedPhysical := physical
  returnStatus := if returnPresent then 1 else 0

abbrev LayerPlainProductionRawRecord (cache : LayerPlainProductionCacheData C) :=
  ((C → Bool) × Bool) × Fin (cache.unplacedPhysical + 1)


def layerRefinedProductionCacheNext (old : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (merged : LayerRefinedProductionClasses)
    (pickedReturn : Bool) : LayerRefinedProductionCacheData C where
  previousCones := chosen
  olderCones c := old.previousCones c || old.olderCones c
  previousPhysical := fresh
  olderPhysical := merged
  unplacedPhysical := old.unplacedPhysical - fresh
  returnStatus := if pickedReturn then 2 else old.returnStatus

def layerRefinedProductionClassTransition (cache : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (outcome : LayerRefinedProductionClassKey) :
    LayerRefinedProductionCacheData C × (Nat × Nat × Bool) :=
  (layerRefinedProductionCacheNext cache chosen fresh outcome.fst pickedReturn,
    (summary.direct, outcome.snd, summary.returnDirect != 0))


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

end

section
variable {A : Type u}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

def computableSubtypeListing (source : FiniteListing A) (allowed : A → Prop)
    [DecidablePred allowed] : FiniteListing {a : A // allowed a} where
  elements := (source.elements.filter (fun a => decide (allowed a))).attach.map (fun a =>
    (⟨a.val, by
      have hit : decide (allowed a.val) = true := (List.mem_filter.mp a.property).2
      exact of_decide_eq_true hit⟩ : {a : A // allowed a}))
  nodup := by
    have filtered := source.nodup.filter (fun a => decide (allowed a))
    have attached : (source.elements.filter (fun a => decide (allowed a))).attach.Nodup := by
      have mapped : ((source.elements.filter (fun a => decide (allowed a))).attach.map Subtype.val).Nodup := by
        rw [List.attach_map_subtype_val]
        exact filtered
      exact List.Pairwise.of_map Subtype.val (fun first second different same =>
        different (congrArg Subtype.val same)) mapped
    apply List.Pairwise.map _ _ attached
    intro first second different same
    apply different
    exact Subtype.ext (congrArg (fun a : {a : A // allowed a} => a.val) same)
  complete a := by
    have member : a.val ∈ source.elements.filter (fun a => decide (allowed a)) :=
      List.mem_filter.mpr ⟨source.complete a.val, decide_eq_true a.property⟩
    exact List.mem_map.mpr ⟨⟨a.val, member⟩, List.mem_attach _ _, Subtype.ext rfl⟩

noncomputable def uniqueList (xs : List A) : List A := by
  classical
  exact xs.foldr (fun a tail => if a ∈ tail then tail else a :: tail) []

theorem uniqueList_nodup (xs : List A) : (uniqueList xs).Nodup := by sorry

theorem mem_uniqueList {a : A} {xs : List A} : a ∈ uniqueList xs ↔ a ∈ xs := by sorry

noncomputable def listingFromCover (xs : List A) (complete : ∀ a, a ∈ xs) : FiniteListing A :=
  ⟨uniqueList xs, uniqueList_nodup xs, fun a => mem_uniqueList.mpr (complete a)⟩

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

def layerPlainProductionCacheRemaining (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Nat :=
  (cones.elements.filter (fun c => !(cache.previousCones c || cache.olderCones c))).length +
    cache.unplacedPhysical + (if cache.returnStatus = 1 then 1 else 0)

def layerRefinedProductionCacheRemaining (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) : Nat :=
  layerPlainProductionCacheRemaining cones (layerRefinedProductionCachePlain cache)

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


def layerPlainProductionSelectedSize (cones : FiniteListing C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : Nat :=
  (cones.elements.filter chosen).length + fresh + (if pickedReturn then 1 else 0)


def layerRefinedProductionInitialTransition (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool)
    (fresh : Nat) (pickedReturn : Bool) :
    LayerRefinedProductionCacheData C × (Nat × Nat × Bool) :=
  (layerRefinedProductionCacheNext cache chosen fresh [] pickedReturn,
    (layerPlainProductionSelectedSize cones chosen fresh pickedReturn, 0, pickedReturn))

def layerPlainProductionSingletonForcedCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (target : C) : Bool :=
  cones.elements.any (fun c => decide (focus c = some target) &&
    cones.elements.all (fun a => decide (focus a = some target → a = c)))

def layerPlainProductionForcedPreviousCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (target : C) : Bool :=
  cones.elements.any (fun a => decide (focus a = some target) && cache.previousCones a)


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


def layerPlainProductionCacheFirstCheck (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Bool :=
  cones.elements.all (fun c => decide (cache.previousCones c = false ∧ cache.olderCones c = false)) &&
    decide (cache.previousPhysical = 0 ∧ cache.olderPhysical false = 0 ∧
      cache.olderPhysical true = 0 ∧ cache.returnStatus ≠ 2)

def layerRefinedProductionFixedChildCap (cones : FiniteListing C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool) (fresh : Nat)
    (pickedReturn : Bool) : Nat :=
  ownerWidth - layerRefinedProductionCacheRemaining cones
    (layerRefinedProductionCacheNext cache chosen fresh [] pickedReturn)

structure LayerRefinedProductionCacheValid (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C) : Prop where
  plain : LayerPlainProductionCacheValid focus (layerRefinedProductionCachePlain cache)
  positive : LayerRefinedProductionClassesPositive cache.olderPhysical
  unique : LayerRefinedProductionClassesUnique cache.olderPhysical
  returnSupport : LayerRefinedProductionClassReturnSupport cache.olderPhysical cache.returnStatus
  remainingBound : layerRefinedProductionCacheRemaining cones cache ≤ ownerWidth
  degreeBound : LayerRefinedProductionClassesBounded cache.olderPhysical
    (ownerWidth - layerRefinedProductionCacheRemaining cones cache)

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

def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v


def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


def ConeAvoidCoverage (E : V → V → Prop) (root : V) (cones : V → Prop) : Prop :=
  Flow E root ∧ ∀ i, cones i → ∀ v, v ≠ i → Reach (deleteVertex E i) root v

noncomputable def selectionSize (labels : List V) (selected : V → Prop) : Nat := by
  classical
  exact (labels.filter (fun v => decide (selected v))).length

noncomputable def subtypeVertices (S : V → Prop) (vertices : List V) :
    List {v : V // S v} := by
  classical
  exact vertices.filterMap (fun v => if h : S v then some ⟨v, h⟩ else none)

theorem subtypeVertices_complete {S : V → Prop} (vertices : List V)
    (cover : ∀ v, S v → v ∈ vertices) :
    ∀ w : {v : V // S v}, w ∈ subtypeVertices S vertices := by sorry

end

def boolListing : FiniteListing Bool where
  elements := [false, true]
  nodup := by simp
  complete := by intro b; cases b <;> simp

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

section
variable {A : Type u} {B : Type w}
def listProduct (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap (fun a => ys.map (fun b => (a, b)))

theorem nodup_map_on {xs : List A} {f : A → B} (nodup : xs.Nodup)
    (injective : ∀ a, a ∈ xs → ∀ b, b ∈ xs → f a = f b → a = b) :
    (xs.map f).Nodup := by sorry

def sumListing (first : FiniteListing A) (second : FiniteListing B) : FiniteListing (Sum A B) where
  elements := first.elements.map Sum.inl ++ second.elements.map Sum.inr
  nodup := by
    apply List.nodup_append.mpr
    refine ⟨nodup_map_on first.nodup (fun _ _ _ _ same => Sum.inl.inj same),
      nodup_map_on second.nodup (fun _ _ _ _ same => Sum.inr.inj same), ?_⟩
    intro x left y right same
    obtain ⟨a, _, aEq⟩ := List.mem_map.mp left
    obtain ⟨b, _, bEq⟩ := List.mem_map.mp right
    have impossible := aEq.trans (same.trans bEq.symm)
    cases impossible
  complete := by
    intro value
    cases value with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a, first.complete a, rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.mpr ⟨b, second.complete b, rfl⟩)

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

end

section
variable {I : Type u}
abbrev NumericPopulationVector (total : Nat) (I : Type u) := I → Fin (total + 1)

abbrev NumericPopulationRow (total : Nat) (classes : FiniteListing I) :=
  {counts : NumericPopulationVector total I //
    (classes.elements.map (fun i => (counts i).val)).sum = total}

end

def layerOutgoingCellClasses : FiniteListing (Bool × Bool) :=
  productListing boolListing boolListing

def layerEscapeClassListing (cap : Nat) : FiniteListing (LayerEscapeClass cap) :=
  productListing (finListing (cap + 1)) boolListing

def layerRefinedProductionRawCanonicalClasses (cap : Nat) (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClasses :=
  (layerEscapeClassListing cap).elements.map (fun tag =>
    (layerEscapeTagBefore tag, layerRefinedProductionClassHistogram classes (layerEscapeTagBefore tag)))

def layerRefinedProductionCanonicalClasses (cap : Nat)
    (classes : LayerRefinedProductionClasses) : LayerRefinedProductionClasses :=
  layerRefinedProductionDropZeroClasses (layerRefinedProductionRawCanonicalClasses cap classes)

def layerRefinedProductionCanonicalClassKey (cap : Nat) (key : LayerRefinedProductionClassKey) :
    LayerRefinedProductionClassKey := (layerRefinedProductionCanonicalClasses cap key.fst, key.snd)

def layerRefinedProductionDegreeCellListing (targets : Nat) (oldShot eligible : Bool) :
    FiniteListing (LayerRefinedProductionDegreeCell targets oldShot eligible) :=
  computableSubtypeListing (productListing (finListing (targets + 1)) boolListing) _

abbrev LayerRefinedProductionDegreeRow (total targets : Nat) (oldShot eligible : Bool) :=
  NumericPopulationRow total (layerRefinedProductionDegreeCellListing targets oldShot eligible)

def layerRefinedProductionDegreeRowClasses (oldDegree : Nat) (total targets : Nat)
    (oldShot eligible : Bool) (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) :
    List ((Nat × Bool) × Nat) :=
  (layerRefinedProductionDegreeCellListing targets oldShot eligible).elements.map
    (fun cell => (layerRefinedProductionDegreeCellClass oldDegree oldShot cell, (row.val cell).val))

def layerRefinedProductionDegreeRowShots (total targets : Nat) (oldShot eligible : Bool)
    (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) : Nat :=
  ((layerRefinedProductionDegreeCellListing targets oldShot eligible).elements.map
    (fun cell => bitValue cell.val.snd * (row.val cell).val)).sum

section
variable {K : Type u}
abbrev FiniteWeightedTable (K : Type u) := List (K × Int)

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

def weightedTableObservation (table : FiniteWeightedTable K) (observe : K → Int) : Int :=
  (table.map (fun entry => entry.snd * observe entry.fst)).sum

end

def layerConePickerRawConvolve (first second : FiniteWeightedTable LayerConePickerKey) :
    FiniteWeightedTable LayerConePickerKey :=
  first.flatMap (fun entry => second.map (fun other =>
    (layerConePickerKeyAdd entry.fst other.fst, entry.snd * other.snd)))


def layerConePickerConvolve (first second : FiniteWeightedTable LayerConePickerKey) :
    FiniteWeightedTable LayerConePickerKey :=
  weightedTableCompact (layerConePickerRawConvolve first second)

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

end

section
variable {A : Type u}
noncomputable def subtypeListing (listing : FiniteListing A) (P : A → Prop) :
    FiniteListing {a // P a} :=
  listingFromCover (subtypeVertices P listing.elements)
    (subtypeVertices_complete listing.elements (fun a _ => listing.complete a))

end

section
variable {C : Type u} {F : Type w}
noncomputable def levelPhysicalNodeListing (cones : FiniteListing C) (frees : FiniteListing F)
    (ret : Option F) : FiniteListing {v : Sum C F // LevelPhysicalNode ret v} :=
  subtypeListing (sumListing cones frees) (LevelPhysicalNode ret)

noncomputable def levelNonReturnDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (f : F) : Nat :=
  selectionSize (levelPhysicalNodeListing cones frees ret).elements (fun v => data.freeEdges f v.val)

def LevelFreeEscapeRule (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (escape : F → Bool) : Prop :=
  ∀ f, levelNonReturnDegree cones frees data ret f = 0 → escape f = true

abbrev LevelFreeEscapeBits (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) :=
  {escape : F → Bool // LevelFreeEscapeRule cones frees data ret escape}

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
def refinedReturnBin {C : Type u} (cache : LayerRefinedProductionCacheData C) (tag : Nat×Bool) : Nat :=
  if cache.returnStatus=1 ∨ cache.returnStatus=2 then if tag=(1,false) then 1 else 0 else 0

def refinedTerminalHistogram {C : Type u} (cache : LayerRefinedProductionCacheData C)
    (physical : LayerRefinedProductionClasses) : (Nat×Bool) → Nat :=
  fun tag => layerRefinedProductionClassHistogram physical tag + refinedReturnBin cache tag


def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

def refinedEscapeMass (classes : LayerRefinedProductionClasses)
    (observe : LayerRefinedProductionClasses → Int) : Int :=
  classes.foldr (fun entry prior observe =>
    if entry.fst.fst=0 then prior (fun tail => observe (layerRefinedProductionEscapeForced entry.snd entry.fst.snd ++ tail))
    else populationSum (fun picked : Fin (entry.snd+1) =>
      (Binomial entry.snd picked.val : Int) * prior (fun tail =>
        observe (layerRefinedProductionEscapeSplit entry.fst.fst entry.snd entry.fst.snd picked.val ++ tail))))
    (fun observe => observe []) observe

def refinedTerminalValue {C : Type u} (cones : FiniteListing C) (cache : LayerRefinedProductionCacheData C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  if layerPlainProductionCacheTerminalCheck cones (layerRefinedProductionCachePlain cache)=true then
    refinedEscapeMass (layerRefinedProductionCacheClasses cache) (fun physical =>
      if (0,0,false)=key then if refinedTerminalHistogram cache physical=histogram then 1 else 0 else 0)
  else 0

def refinedTransferZero {C : Type u} (cones : FiniteListing C) (cache : LayerRefinedProductionCacheData C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  refinedTerminalValue cones cache key histogram


abbrev RefinedRawLookup (C : Type u) := LayerRefinedProductionCacheData C →
  (Nat×Nat×Bool) → ((Nat×Bool) → Nat) → Int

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

def refinedRawObservation {C : Type u} (lookup : RefinedRawLookup C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat)
    (data : LayerRefinedProductionCacheData C×(Nat×Nat×Bool)) : Int :=
  layerPlainProductionShiftLookup data.snd key (fun leaf => lookup data.fst leaf histogram)


def refinedDegreeWeight (total targets : Nat) (oldShot eligible : Bool)
    (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) : Nat :=
  let cells := layerRefinedProductionDegreeCellListing targets oldShot eligible
  numericSequentialMultinomial total (cells.elements.map (fun cell => (row.val cell).val)) *
    (cells.elements.map (fun cell => layerRefinedProductionDegreeCellWeight cell ^ (row.val cell).val)).prod


theorem layer_assemblies_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :
    Finite (FixedFocusLevelAssembly forest allowed ret) := by sorry

def layerAssemblyMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyData C F → Int) : Int :=
  letI := layer_assemblies_finite cones frees forest allowed ret
  populationSum (fun assembly : FixedFocusLevelAssembly forest allowed ret => weight assembly.val.val)


theorem refined_escapes_finite {C : Type u} {F : Type} (cones : FiniteListing C)
    (frees : FiniteListing F) (data : LevelAssemblyData C F) (ret : Option F) :
    Finite (LevelFreeEscapeBits cones frees data ret) := by sorry

def plainOutputKey {C : Type u} {F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : Nat×Nat×Bool :=
  (selectionSize cones.elements (fun c => data.direct (.inl c)) +
      selectionSize frees.elements (fun f => data.direct (.inr f)),
    Option.rec 0 (fun r => selectionSize frees.elements (fun f => data.freeEdges f (.inr r))) ret,
    Option.rec false (fun r => decide (data.direct (.inr r))) ret)


def refinedGraphHistogram {C : Type u} {F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (escape : LevelFreeEscapeBits cones frees data ret) : (Nat×Bool) → Nat :=
  fun tag => selectionSize frees.elements (fun f =>
    (levelNonReturnDegree cones frees data ret f+bitValue (escape.val f),
      Option.rec false (fun r => decide (data.freeEdges f (.inr r))) ret)=tag)


def refinedGraphWeight {C : Type u} {F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (ret : Option F) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) (data : LevelAssemblyData C F) : Int :=
  letI := refined_escapes_finite cones frees data ret
  if plainOutputKey cones frees data ret=key then
    populationSum (fun escape : LevelFreeEscapeBits cones frees data ret =>
      if refinedGraphHistogram cones frees data ret escape=histogram then (1 : Int) else 0)
  else 0


theorem refined_degree_rows_finite (total targets : Nat) (oldShot eligible : Bool) :
    Finite (LayerRefinedProductionDegreeRow total targets oldShot eligible) := by sorry

def refinedClassMass (targets : Nat) (eligible : Bool) (classes : LayerRefinedProductionClasses)
    (observe : LayerRefinedProductionClassKey → Int) : Int :=
  classes.foldr (fun entry prior observe =>
    letI := refined_degree_rows_finite entry.snd targets entry.fst.snd eligible
    populationSum (fun row : LayerRefinedProductionDegreeRow entry.snd targets entry.fst.snd eligible =>
      (refinedDegreeWeight entry.snd targets entry.fst.snd eligible row : Int) * prior
        (fun tail => observe (layerRefinedProductionJoinClassKeys
          (layerRefinedProductionDegreeRowClasses entry.fst.fst entry.snd targets entry.fst.snd eligible row,
            layerRefinedProductionDegreeRowShots entry.snd targets entry.fst.snd eligible row) tail))))
    (fun observe => observe ([],0)) observe

def refinedFixedClassMass {C : Type u} (cones : FiniteListing C) (width : Nat)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (observe : LayerRefinedProductionClassKey → Int) : Int :=
  let oldCap := width-layerRefinedProductionCacheRemaining cones cache
  let jointCap := oldCap+max summary.previousTargets summary.olderTargets
  let childCap := layerRefinedProductionFixedChildCap cones width cache chosen fresh pickedReturn
  refinedClassMass summary.previousTargets summary.previousReturn
    (layerRefinedProductionPreviousClasses cache.previousPhysical) (fun previous =>
      refinedClassMass summary.olderTargets summary.olderReturn cache.olderPhysical (fun older =>
        observe (layerRefinedProductionCanonicalClassKey childCap
          (layerRefinedProductionCanonicalClassKey jointCap (layerRefinedProductionJoinClassKeys previous older)))))

def refinedRecordMass {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (width : Nat) (cache : LayerRefinedProductionCacheData C)
    (record : LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache))
    (lookup : RefinedRawLookup C) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  if layerPlainProductionCacheFirstCheck cones (layerRefinedProductionCachePlain cache)=true then
    refinedRawObservation lookup key histogram
      (layerRefinedProductionInitialTransition cones cache chosen fresh pickedReturn)
  else refinedIncomingMass cones focus (layerRefinedProductionCachePlain cache) chosen fresh pickedReturn
    (fun summary => refinedFixedClassMass cones width cache chosen fresh pickedReturn summary
      (fun outcome => refinedRawObservation lookup key histogram
        (layerRefinedProductionClassTransition cache chosen fresh pickedReturn summary outcome)))


def refinedRawStep {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (width : Nat) (cache : LayerRefinedProductionCacheData C) (lookup : RefinedRawLookup C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  ((layerPlainProductionRecordListing cones focus (layerRefinedProductionCachePlain cache)).elements.map
    (fun record => (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
      refinedRecordMass cones focus width cache record lookup key histogram)).sum

def refinedTransferFuel {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (fuel : Nat) : RefinedRawLookup C :=
  Nat.rec (fun cache key histogram => refinedTransferZero cones cache key histogram)
    (fun _ prior cache key histogram => refinedTransferZero cones cache key histogram +
      refinedRawStep cones focus width cache prior key histogram) fuel

def refinedTransferValue {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : LayerRefinedProductionCacheData C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  refinedTransferFuel cones focus width (layerRefinedProductionCacheRemaining cones cache) cache key histogram


def refinedTransferRoot {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  let cache := layerRefinedProductionRootCache C (frees.elements.length-bitValue ret.isSome) ret.isSome
  if ∀ c, ¬ allowed c → ∃ a, forest.val a=some c then
    refinedTransferValue cones forest.val (layerRefinedProductionCacheRemaining cones cache) cache key histogram else 0

structure RefinedTransferSpecification : Prop where
  recurrence : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) → ∀ width (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus width cache) key histogram,
    refinedTransferValue cones focus width cache key histogram=refinedTransferZero cones cache key histogram +
      refinedRawStep cones focus width cache (refinedTransferValue cones focus width) key histogram
  fuel : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) → ∀ width fuel (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus width cache) key histogram,
    layerRefinedProductionCacheRemaining cones cache≤fuel →
      refinedTransferFuel cones focus width fuel cache key histogram=
        refinedTransferValue cones focus width cache key histogram
  smaller : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) width
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    (first second : RefinedRawLookup C),
    (∀ child (childValid : LayerRefinedProductionCacheValid cones focus width child),
      layerRefinedProductionCacheRemaining cones child<layerRefinedProductionCacheRemaining cones cache →
      ∀ key histogram, first child key histogram=second child key histogram) →
    ∀ key histogram, refinedRawStep cones focus width cache first key histogram=
      refinedRawStep cones focus width cache second key histogram
  root : ∀ {C : Type u} {F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) key histogram,
    refinedTransferRoot cones frees forest allowed ret key histogram=
      layerAssemblyMass cones frees forest allowed ret (refinedGraphWeight cones frees ret key histogram)

theorem refined_transfer_package : RefinedTransferSpecification.{u} := by sorry

end ReducibleFlow.Statement
