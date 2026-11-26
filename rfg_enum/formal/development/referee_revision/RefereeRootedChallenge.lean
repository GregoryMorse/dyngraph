module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

@[expose] public section
noncomputable section
universe u v w

section NativeArithmeticInstances
namespace ReducibleFlow.Formal
open Classical

def Loopless {V : Type u} (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

inductive Reach {V : Type u}
    (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Strong {V : Type u} (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def dropLoop {V : Type u} (E : V → V → Prop) (x a b : V) : Prop :=
  E a b ∧ ¬ (a = x ∧ b = x)

abbrev Survivors {V : Type u} (v : V) := {x : V // x ≠ v}

noncomputable def mergeMap {V : Type u} (u v : V) (different : u ≠ v) : V → Survivors v := by
  classical
  exact fun x => if h : x = v then ⟨u, different⟩ else ⟨x, h⟩

def contractRelation {V : Type u} (E : V → V → Prop) (u v : V) (different : u ≠ v)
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

inductive LabeledTableAddress where
  | binomial : Nat → Nat → LabeledTableAddress
  | dyadic : Nat → LabeledTableAddress
  | strong : Nat → LabeledTableAddress
  | blocks : Nat → Nat → LabeledTableAddress
  | acyclic : Nat → Nat → LabeledTableAddress
  | reachable : Nat → Nat → Nat → LabeledTableAddress
  | marked : Nat → Nat → Nat → LabeledTableAddress
  | markedReachable : Nat → Nat → Nat → Nat → LabeledTableAddress
  | source : Nat → LabeledTableAddress
  | rooted : Nat → LabeledTableAddress
  deriving DecidableEq

inductive CachedIntExpr (Address : Type u) where
  | literal : Int → CachedIntExpr Address
  | read : Address → CachedIntExpr Address
  | add : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address
  | sub : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address
  | mul : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address

def CachedIntExpr.eval {Address : Type u} (values : Address → Int) : CachedIntExpr Address → Int
  | .literal value => value
  | .read address => values address
  | .add first second => first.eval values + second.eval values
  | .sub first second => first.eval values - second.eval values
  | .mul first second => first.eval values * second.eval values

def CachedIntExpr.operations {Address : Type u} : CachedIntExpr Address → Nat
  | .literal _ => 0
  | .read _ => 0
  | .add first second => first.operations + second.operations + 1
  | .sub first second => first.operations + second.operations + 1
  | .mul first second => first.operations + second.operations + 1

structure NumericCycleProfile where
  bound : Nat
  multiplicity : Nat → Nat
  zero : multiplicity 0 = 0
  outside : ∀ length, bound < length → multiplicity length = 0

local notation "natPower" => (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat _)))
local notation "intPower" => (@HPow.hPow Int Nat Int (@instHPow Int Nat (@instPowNat Int _)))

def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n

def numericCycleCentralizerFactor (profile : NumericCycleProfile) : Nat :=
  (@List.prod Nat _ (@One.ofOfNat1 Nat _) ((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val)))) *
  (@List.prod Nat _ (@One.ofOfNat1 Nat _) ((List.finRange (profile.bound + 1)).map
    (fun length => natPower length.val (profile.multiplicity length.val))))

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

def singletonOrbitInventory (length : Nat) : Nat → Nat := fun i => if length = i then 1 else 0

def numericCycleProfileSum (first second : NumericCycleProfile) : NumericCycleProfile where
  bound := max first.bound second.bound
  multiplicity := fun length => first.multiplicity length + second.multiplicity length
  zero := by rw [first.zero, second.zero]
  outside := by
    intro length beyond
    have firstBeyond : first.bound < length := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) beyond
    have secondBeyond : second.bound < length := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) beyond
    rw [first.outside length firstBeyond, second.outside length secondBeyond]

def Binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => Binomial n k + Binomial n (k + 1)

abbrev NumericCycleSelectionVector (profile : NumericCycleProfile) :=
  ∀ length : Fin (profile.bound + 1), Fin (profile.multiplicity length.val + 1)

def numericCycleSelectionMultiplicity (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Nat) : Nat :=
  if within : length ≤ profile.bound then (selected ⟨length, Nat.lt_succ_of_le within⟩).val else 0

theorem numeric_cycle_selection_multiplicity_outside (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Nat) (above : profile.bound < length) : numericCycleSelectionMultiplicity profile selected length = 0 := by sorry

theorem numeric_cycle_selection_multiplicity_zero (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    numericCycleSelectionMultiplicity profile selected 0 = 0 := by sorry

def numericCycleSelectedProfile (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := numericCycleSelectionMultiplicity profile selected
  zero := numeric_cycle_selection_multiplicity_zero profile selected
  outside := numeric_cycle_selection_multiplicity_outside profile selected

def numericCycleRemainderProfile (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity length := profile.multiplicity length - numericCycleSelectionMultiplicity profile selected length
  zero := by rw [profile.zero]; exact Nat.zero_sub _
  outside length above := by rw [profile.outside length above]; exact Nat.zero_sub _

abbrev NumericCycleProfileIndex (profile : NumericCycleProfile) :=
  Sigma (fun length : Fin (profile.bound + 1) => Fin (profile.multiplicity length.val))

theorem numeric_anchor_index_cycle_present (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) : 0 < profile.multiplicity anchor.fst.val := by sorry

def numericCycleAnchorSelection (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length) : NumericCycleSelectionVector profile :=
  fun index => if same : length = index.val then
    ⟨1, by
      have counts := congrArg profile.multiplicity same
      rw [← counts]
      omega⟩
  else ⟨0, Nat.zero_lt_succ _⟩

def numericCycleAnchorRemainder (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length) : NumericCycleProfile :=
  numericCycleRemainderProfile profile (numericCycleAnchorSelection profile length present)

def numericAnchorIndexRemainder (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) : NumericCycleProfile :=
  numericCycleAnchorRemainder profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor)

def numericAnchoredRemainderProfile (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length)
    (selected : NumericCycleSelectionVector (numericCycleAnchorRemainder profile length present)) : NumericCycleProfile :=
  numericCycleRemainderProfile (numericCycleAnchorRemainder profile length present) selected

def numericAnchoredSelectedProfile (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length)
    (selected : NumericCycleSelectionVector (numericCycleAnchorRemainder profile length present)) : NumericCycleProfile :=
  numericCycleProfileSum (numericCycleSelectedProfile profile (numericCycleAnchorSelection profile length present))
    (numericCycleSelectedProfile (numericCycleAnchorRemainder profile length present) selected)

def NumericCycleProfileDivisible (profile : NumericCycleProfile) (period : Nat) : Prop :=
  ∀ length : Fin (profile.bound + 1), 0 < profile.multiplicity length.val → period ∣ length.val

def removeOrbitInventory (inventory : Nat → Nat) (length : Nat) : Nat → Nat :=
  fun i => if length = i then inventory i - 1 else inventory i

def numericCycleProfileRemoveUnit (profile : NumericCycleProfile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := removeOrbitInventory profile.multiplicity 1
  zero := by simp [removeOrbitInventory, profile.zero]
  outside length above := by
    have zero := profile.outside length above
    simp [removeOrbitInventory, zero]

def numericCycleProfileQuotient (profile : NumericCycleProfile) (period : Nat)
    (periodPositive : 0 < period) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := fun length => profile.multiplicity (period * length)
  zero := by simp only [Nat.mul_zero, profile.zero]
  outside length above := by
    have lower := Nat.mul_le_mul_right length (Nat.succ_le_of_lt periodPositive)
    simp only [Nat.one_mul] at lower
    exact profile.outside (period * length) (Nat.lt_of_lt_of_le above lower)

def numericInventoryRemoveCycle (profile : NumericCycleProfile) (length : Nat) (positive : 0 < length) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := removeOrbitInventory profile.multiplicity length
  zero := by
    have different : length ≠ 0 := by omega
    simp [removeOrbitInventory, different, profile.zero]
  outside := by
    intro target beyond
    simp [removeOrbitInventory, profile.outside target beyond]

def numericCycleAnchorFromList (profile : NumericCycleProfile) :
    List (Fin (profile.bound + 1)) → Option (NumericCycleProfileIndex profile)
  | [] => none
  | length :: rest =>
    if positive : 0 < profile.multiplicity length.val then
      some ⟨length, ⟨0, positive⟩⟩
    else numericCycleAnchorFromList profile rest

def numericFirstCycleAnchor (profile : NumericCycleProfile) : Option (NumericCycleProfileIndex profile) :=
  numericCycleAnchorFromList profile (List.finRange (profile.bound + 1))

def numericCycleInventoryEqual (first second : NumericCycleProfile) : Bool :=
  decide (∀ length : Fin (max first.bound second.bound + 1),
    first.multiplicity length.val = second.multiplicity length.val)

def AlternatingSign (n : Nat) : Int := intPower (-1 : Int) n

def nonemptySourceSign (k : Nat) : Int := if k = 0 then 0 else AlternatingSign (k + 1)

abbrev RationalSeries := Nat → Rat

def unitPoolNumericProfile : NumericCycleProfile where
  bound := 1
  multiplicity := singletonOrbitInventory 1
  zero := rfl
  outside := by
    intro length beyond
    have different : 1 ≠ length := by omega
    simp [singletonOrbitInventory, different]

abbrev numericFixedRootProfile := unitPoolNumericProfile

def numericRootPoolProfile (selected : NumericCycleProfile) : NumericCycleProfile :=
  numericCycleProfileSum numericFixedRootProfile selected

section
variable {V : Type u}
def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v

def RootedReducible (root : V) (E : V → V → Prop) : Prop :=
  Flow E root ∧ T1T2Collapse E root

def Source (E : V → V → Prop) (root : V) : Prop := ∀ v, ¬ E v root

def RootedSource (root : V) (E : V → V → Prop) : Prop :=
  RootedReducible root E ∧ Source E root

abbrev SimpleCoreFamily (Q : (V → V → Prop) → Prop) :=
  {E : V → V → Prop // Loopless E ∧ Q E}

def StrongRootedGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ T1T2Collapse E h}

def Sink (E : V → V → Prop) (sink : V) : Prop := ∀ v, ¬ E sink v

def RootedSourceSink (root sink : V) (E : V → V → Prop) : Prop :=
  RootedReducible root E ∧ Source E root ∧ Sink E sink ∧ ∀ v, Reach E v sink

abbrev FreshSourceSinkGraph (V : Type u) (h : V) :=
  {edges : Option V → Option V → Prop // Loopless edges ∧ RootedSourceSink (some h) none edges}

def RootedExit (h exit : V) (E : V → V → Prop) : Prop :=
  RootedReducible h E ∧ ∀ v, Reach E v exit

def encodeEntryLoops (E : V → V → Prop) (root a b : V) : Prop :=
  b ≠ root ∧ ((a = b ∧ E a root) ∨ (a ≠ b ∧ E a b))

def decodeEntryLoops (F : V → V → Prop) (root a b : V) : Prop :=
  a ≠ b ∧ ((b = root ∧ F a a) ∨ (b ≠ root ∧ F a b))

end

section
variable {V : Type u} {W : Type w}
structure GraphIso (E : V → V → Prop) (F : W → W → Prop) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w
  edge_iff : ∀ a b, E a b ↔ F (forward a) (forward b)

end

section
variable {V : Type u}
def RootedIsomorphic (root : V) (E F : V → V → Prop) : Prop :=
  ∃ iso : GraphIso E F, iso.forward root = root

theorem rooted_iso_refl (root : V) (E : V → V → Prop) : RootedIsomorphic root E E := by sorry

theorem rooted_iso_symm {root : V} {E F : V → V → Prop}
    (isomorphic : RootedIsomorphic root E F) : RootedIsomorphic root F E := by sorry

theorem rooted_iso_trans {root : V} {E F G : V → V → Prop}
    (first : RootedIsomorphic root E F) (second : RootedIsomorphic root F G) :
    RootedIsomorphic root E G := by sorry

def rootedFamilySetoid (root : V) (P : (V → V → Prop) → Prop) : Setoid {E // P E} where
  r := fun a b => RootedIsomorphic root a.val b.val
  iseqv := ⟨fun a => rooted_iso_refl root a.val, rooted_iso_symm, rooted_iso_trans⟩

def SimpleReducibleOrbits (root : V) := Quotient (rootedFamilySetoid root
  (fun E => Loopless E ∧ Flow E root ∧ T1T2Collapse E root))

def LoopySourceOrbits (root : V) := Quotient (rootedFamilySetoid root
  (fun F => Source F root ∧ Flow F root ∧ T1T2Collapse F root))

def RootExitIsomorphic (root exit : V) (edges target : V → V → Prop) : Prop :=
  ∃ labels : GraphIso edges target, labels.forward root = root ∧ labels.forward exit = exit

theorem root_exit_iso_refl (root exit : V) (edges : V → V → Prop) :
    RootExitIsomorphic root exit edges edges := by sorry

theorem root_exit_iso_symm {root exit : V} {edges target : V → V → Prop}
    (related : RootExitIsomorphic root exit edges target) : RootExitIsomorphic root exit target edges := by sorry

theorem root_exit_iso_trans {root exit : V} {edges middle target : V → V → Prop}
    (first : RootExitIsomorphic root exit edges middle) (second : RootExitIsomorphic root exit middle target) :
    RootExitIsomorphic root exit edges target := by sorry

def rootExitFamilySetoid (root exit : V) (family : (V → V → Prop) → Prop) : Setoid {edges // family edges} where
  r := fun first second => RootExitIsomorphic root exit first.val second.val
  iseqv := ⟨fun graph => root_exit_iso_refl root exit graph.val, root_exit_iso_symm, root_exit_iso_trans⟩

end

section
variable {A : Type u}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

end

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

def numericCycleProfileWeight (profile : NumericCycleProfile) : Nat :=
  @List.sum Nat _ (@Zero.ofOfNat0 Nat _) ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val))

def arithmeticCycleClassWeight (profile : NumericCycleProfile) : Nat :=
  Factorial (numericCycleProfileWeight profile) / numericCycleCentralizerFactor profile

def cyclePartitionWeight (size : Nat) (multiplicity : Nat → Nat) : Nat :=
  @List.sum Nat _ (@Zero.ofOfNat0 Nat _)
    ((finListing (size + 1)).elements.map (fun length => length.val * multiplicity length.val))

abbrev CyclePartition (size : Nat) :=
  {multiplicity : Nat → Nat //
    multiplicity 0 = 0 ∧
      (∀ length, size < length → multiplicity length = 0) ∧
        cyclePartitionWeight size multiplicity = size}

def numericCycleSelectionBinomial (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : Int :=
  @List.prod Int _ (@One.ofOfNat1 Int _) ((finListing (profile.bound + 1)).elements.map (fun length =>
    (Binomial (profile.multiplicity length.val) (selected length).val : Int)))

def NatPrefixSum (n : Nat) (weight : Nat → Nat) : Nat :=
  @List.sum Nat _ (@Zero.ofOfNat0 Nat _) ((finListing n).elements.map (fun i => weight i.val))

def numericCycleProfileCycleCount (profile : NumericCycleProfile) : Nat :=
  NatPrefixSum (numericCycleProfileWeight profile + 1) profile.multiplicity

def singleOrbitContentCell (fixedHeaderValue : NumericCycleProfile → Nat)
    (profile : NumericCycleProfile) (length : Nat) : Nat :=
  let _ : Decidable (NumericCycleProfileDivisible profile (length + 1)) :=
    inferInstanceAs (Decidable (∀ index : Fin (profile.bound + 1),
      0 < profile.multiplicity index.val → length + 1 ∣ index.val))
  if profile.multiplicity (length + 1) = 0 then 0 else
    if NumericCycleProfileDivisible profile (length + 1) then
      natPower (length + 1) (numericCycleProfileCycleCount profile - 1) *
        (profile.multiplicity (length + 1) *
          fixedHeaderValue (numericCycleProfileRemoveUnit
            (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))))
    else 0

def profileAnchorPeriodContentCell (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (selected remainder output : NumericCycleProfile) (period : Nat) : Nat :=
  if 0 < output.multiplicity (period + 1) then
    singleOrbitContentCell headers selected period *
      blocks remainder (numericInventoryRemoveCycle output (period + 1) (Nat.zero_lt_succ period))
  else 0

def profileAnchorContentCell (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (selected remainder output : NumericCycleProfile) : Nat :=
  NatPrefixSum (numericCycleProfileWeight selected)
    (profileAnchorPeriodContentCell headers blocks selected remainder output)

def emptyInventoryCoefficientCell (output : NumericCycleProfile) : Nat :=
  if numericCycleProfileWeight output = 0 then 1 else 0

def OrbitInventoryEdgeKernel (leftBound rightBound : Nat) (leftInventory rightInventory : Nat → Nat) : Nat :=
  NatPrefixSum (leftBound + 1) (fun length => NatPrefixSum (rightBound + 1) (fun other =>
    leftInventory length * (rightInventory other * Nat.gcd length other)))

def poolInventoryKernelCell (pools vertices output : NumericCycleProfile) : Int :=
  (natPower 2 (OrbitInventoryEdgeKernel (numericCycleProfileWeight pools) (numericCycleProfileWeight vertices)
    pools.multiplicity output.multiplicity) : Nat)

def cyclePartitionNumericProfile (size : Nat) (partition : CyclePartition size) : NumericCycleProfile where
  bound := size
  multiplicity := partition.val
  zero := partition.property.1
  outside := partition.property.2.1

def PartitionOneCell {V : Type u} (R : Setoid V) : Prop := ∃ a, ∀ b, R.r b a

def HasUnpointedHeader {V : Type u} (E : V → V → Prop) : Prop := ∃ root, T1T2Collapse E root

def discretePartition (V : Type u) : Setoid V where
  r := Eq
  iseqv := ⟨Eq.refl, Eq.symm, Eq.trans⟩

def PartitionCross {V : Type u} (E : V → V → Prop) (R : Setoid V) (a b : V) : Prop :=
  ¬ R.r a b ∧ ∃ x y, R.r x a ∧ R.r y b ∧ E x y

def PartitionEligible {V : Type u} (E : V → V → Prop) (R : Setoid V) (p v : V) : Prop :=
  PartitionCross E R p v ∧ ∀ x, PartitionCross E R x v → R.r x p

def PartitionNormal {V : Type u} (E : V → V → Prop) (R : Setoid V) : Prop :=
  ∀ p v, ¬ PartitionEligible E R p v

def MergeGroup {V : Type u} (R : Setoid V) (p v x : V) : Prop := R.r x p ∨ R.r x v

def MergeRelation {V : Type u} (R : Setoid V) (p v x y : V) : Prop :=
  R.r x y ∨ (MergeGroup R p v x ∧ MergeGroup R p v y)

theorem merge_group_equiv {V : Type u} {R : Setoid V} {p v x y : V}
    (same : R.r x y) (member : MergeGroup R p v y) : MergeGroup R p v x := by
  rcases member with first | second
  · exact Or.inl (R.trans same first)
  · exact Or.inr (R.trans same second)

def mergePartition {V : Type u} (R : Setoid V) (p v : V) : Setoid V where
  r := MergeRelation R p v
  iseqv := ⟨fun x => Or.inl (R.refl x),
    (fun same => by
      rcases same with old | group
      · exact Or.inl (R.symm old)
      · exact Or.inr ⟨group.2, group.1⟩),
    (fun first second => by
      rcases first with old | group
      · rcases second with old' | group'
        · exact Or.inl (R.trans old old')
        · exact Or.inr ⟨merge_group_equiv old group'.1, group'.2⟩
      · rcases second with old' | group'
        · exact Or.inr ⟨group.1, merge_group_equiv (R.symm old') group.2⟩
        · exact Or.inr ⟨group.1, group'.2⟩)⟩

def PartitionStep {V : Type u} (E : V → V → Prop) (R S : Setoid V) : Prop :=
  ∃ p v, PartitionEligible E R p v ∧ S = mergePartition R p v

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
def programWithin (N : Nat) : LabeledTableAddress → Prop
  | .binomial n k | .blocks n k | .acyclic n k => n≤N ∧ k≤N
  | .dyadic e => e≤N*N
  | .strong n | .source n | .rooted n => n≤N
  | .reachable a n k => a≤N ∧ n≤N ∧ k≤N
  | .marked u v k => u+v≤N ∧ k≤N
  | .markedReachable a u v k => a≤N ∧ u+v≤N ∧ k≤N

instance programWithinDecidable (N : Nat) (address : LabeledTableAddress) :
    Decidable (programWithin N address) := by
  cases address <;> unfold programWithin <;> infer_instance

def programMainRank (N mass stage index : Nat) : Nat :=
  N*N+1+(N+1)*(N+1)+(mass*8+stage)*(N+1)+index

def programRank (N : Nat) : LabeledTableAddress → Nat
  | .binomial n k => N*N+1+n*(N+1)+k
  | .dyadic e => e
  | .strong n => programMainRank N n 0 0
  | .blocks n k => programMainRank N n 1 k
  | .acyclic n k => programMainRank N n 2 k
  | .marked u v k => programMainRank N (u+v) 3 k
  | .reachable _ n k => programMainRank N n 4 k
  | .markedReachable _ u v k => programMainRank N (u+v) 5 k
  | .source n => programMainRank N n 6 0
  | .rooted n => programMainRank N n 7 0

def programProduct (first : List A) (second : List B) : List (A×B) :=
  first.flatMap (fun a => second.map (fun b => (a,b)))

def programRawCells (N : Nat) : List LabeledTableAddress :=
  let points := List.range (N+1)
  let pairs := programProduct points points
  let triples := programProduct points pairs
  let quadruples := programProduct points triples
  ((List.range (N*N+1)).map LabeledTableAddress.dyadic) ++
    pairs.map (fun p => .binomial p.1 p.2) ++ points.map LabeledTableAddress.strong ++
    pairs.map (fun p => .blocks p.1 p.2) ++ pairs.map (fun p => .acyclic p.1 p.2) ++
    triples.map (fun p => .reachable p.1 p.2.1 p.2.2) ++
    triples.map (fun p => .marked p.1 p.2.1 p.2.2) ++
    quadruples.map (fun p => .markedReachable p.1 p.2.1 p.2.2.1 p.2.2.2) ++
    points.map LabeledTableAddress.source ++ points.map LabeledTableAddress.rooted

def programCells (N : Nat) : List LabeledTableAddress :=
  (programRawCells N |>.filter (fun a => decide (programWithin N a))).mergeSort
    (fun a b => decide (programRank N a≤programRank N b))

def programSum : List (CachedIntExpr A) → CachedIntExpr A
  | [] => .literal 0
  | first::rest => .add first (programSum rest)

def programPrefix (n : Nat) (term : Nat → CachedIntExpr A) : CachedIntExpr A :=
  programSum ((List.finRange n).map (fun i => term i.val))

abbrev ProgramExpr := CachedIntExpr LabeledTableAddress

def programSource (size : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal 0) (fun n => programPrefix (n+1) (fun k => .read (.reachable 1 n k)))

def programStrong (size : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal 0) (fun previous => Nat.casesOn previous (.literal 1) (fun n =>
    programPrefix (n+2) (fun m =>
      .mul (.mul (.read (.binomial (n+1) m)) (.read (.dyadic (n+1-m))))
        (programPrefix (n+2) (fun k => .read (.markedReachable 1 (n+1-m) m k))))))

def programDag (n k : Nat) : ProgramExpr :=
  if k=0 then .literal (if n=0 then 1 else 0) else
  if k≤n then programPrefix k (fun j => .mul (.literal ((-1 : Int)^(j+2)))
    (programPrefix (n-k+1) (fun i =>
      .mul (.mul (.mul (.read (.binomial n (j+1+i))) (.read (.blocks (j+1+i) (j+1))))
        (.read (.dyadic ((j+1+i)*(k-(j+1))))))
        (.read (.acyclic (n-(j+1+i)) (k-(j+1))))))) else .literal 0

def programReach (a n k : Nat) : ProgramExpr :=
  if k=0 then .literal (if n=0 then 1 else 0) else
    .sub (.mul (.read (.dyadic (a*k))) (.read (.acyclic n k)))
      (programPrefix k (fun m => programPrefix (n+1) (fun s =>
        .mul (.mul (.mul (.read (.binomial n s)) (.read (.reachable a s m)))
          (.read (.dyadic ((n-s)*m)))) (.read (.acyclic (n-s) (k-m))))))

def programMarked (u v k : Nat) : ProgramExpr :=
  programPrefix (k+1) (fun m =>
    .mul (.mul (.mul (.literal ((-1 : Int)^m)) (.read (.acyclic u (k-m))))
      (.read (.blocks v m))) (.read (.dyadic (u*m))))

def programRooted (size : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal 0) (fun n => .mul (.read (.dyadic n)) (.read (.source (n+1))))

def programMarkedReach (a u v k : Nat) : ProgramExpr :=
  if k=0 then .literal (if u=0 ∧ v=0 then 1 else 0) else
    .sub (.mul (.read (.dyadic (a*k))) (.read (.marked u v k)))
      (programPrefix k (fun m => programPrefix (u+1) (fun i => programPrefix (v+1) (fun j =>
        .mul (.mul (.mul (.mul (.read (.binomial u i)) (.read (.binomial v j)))
          (.read (.markedReachable a i j m))) (.read (.dyadic ((u-i)*m))))
          (.read (.marked (u-i) (v-j) (k-m)))))))

def programBlock (size blocks : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal (if blocks=0 then 1 else 0)) (fun n =>
    Nat.casesOn blocks (.literal 0) (fun k => programPrefix (n+1) (fun i =>
      .mul (.mul (.mul (.read (.binomial n i)) (.literal (i+1))) (.read (.strong (i+1))))
        (.read (.blocks (n-i) k)))))

def programExpression : LabeledTableAddress → ProgramExpr
  | .binomial 0 k => .literal (if k=0 then 1 else 0)
  | .binomial (_+1) 0 => .literal 1
  | .binomial (n+1) (k+1) => .add (.read (.binomial n k)) (.read (.binomial n (k+1)))
  | .dyadic 0 => .literal 1
  | .dyadic (n+1) => .add (.read (.dyadic n)) (.read (.dyadic n))
  | .strong n => programStrong n
  | .blocks n k => programBlock n k
  | .acyclic n k => programDag n k
  | .reachable a n k => programReach a n k
  | .marked u v k => programMarked u v k
  | .markedReachable a u v k => programMarkedReach a u v k
  | .source n => programSource n
  | .rooted n => programRooted n

def programOperations (N : Nat) : Nat :=
  ((programCells N).map (fun a => (programExpression a).operations)).sum

def programBits (N : Nat) := 60*(N+1)*(N+1)+2

def programBitCharge (M : Nat → Nat) (N : Nat) :=
  (2*programOperations N+2*(programCells N).length)*8*M (programBits N)

def source (n : Nat) (h : Fin n) : Nat :=
  Nat.card (SimpleCoreFamily (RootedSource h))

def rooted (n : Nat) (h : Fin n) : Nat :=
  Nat.card (SimpleCoreFamily (RootedReducible h))

def programAddressKey : LabeledTableAddress → Nat×List Nat
  | .binomial n k => (0,[n,k])
  | .dyadic e => (1,[e])
  | .strong n => (2,[n])
  | .blocks n k => (3,[n,k])
  | .acyclic n k => (4,[n,k])
  | .reachable a n k => (5,[a,n,k])
  | .marked u v k => (6,[u,v,k])
  | .markedReachable a u v k => (7,[a,u,v,k])
  | .source n => (8,[n])
  | .rooted n => (9,[n])

def programStore (values : LabeledTableAddress → Int) (target : LabeledTableAddress) (value : Int) :=
  fun address => if programAddressKey address=programAddressKey target then value else values address

def programRun : List LabeledTableAddress → (LabeledTableAddress → Int) → (LabeledTableAddress → Int)
  | [],values => values
  | target::rest,values => programRun rest (programStore values target ((programExpression target).eval values))

def programCache (N : Nat) := programRun (programCells N) (fun _ => 0)

def programOperandValues {Address : Type u} (values : Address → Int) (expression : CachedIntExpr Address) : List Int :=
  expression.recOn (fun value => [value]) (fun address => [values address])
    (fun first second left right => (first.eval values+second.eval values)::(left++right))
    (fun first second left right => (first.eval values-second.eval values)::(left++right))
    (fun first second left right => (first.eval values*second.eval values)::(left++right))

def programIntermediates : List LabeledTableAddress → (LabeledTableAddress → Int) → List Int
  | [],_ => []
  | target::rest,values => programOperandValues values (programExpression target) ++
      programIntermediates rest (programStore values target ((programExpression target).eval values))

def censusStrong (n : Nat) : Nat :=
  Nat.casesOn n 0 (fun previous => Nat.card (StrongRootedGraph (Fin (previous+1)) ⟨0,Nat.zero_lt_succ previous⟩))

structure RootedLabeledSpecification : Prop where
  strong : ∀ N n, 0<N → n≤N → programCache N (.strong n)=(censusStrong n : Int)
  source : ∀ N n, n+1≤N → programCache N (.source (n+1))=(source (n+1) 0 : Int)
  rooted : ∀ N n, n+1≤N → programCache N (.rooted (n+1))=(rooted (n+1) 0 : Int)
  arithmetic : ∀ N, programOperations N≤100*(N+1)^7
  operands : ∀ N, 0<N → ∀ value, value∈programIntermediates (programCells N) (fun _ => 0) →
    value.natAbs<2^(programBits N-1)
  bits : ∀ N, programBits N≤62*(N+1)^2
  bitCost : ∀ M growth, (∀ bits, 0<bits → bits≤M bits) → Monotone M →
    (∀ bits, 0<bits → M (248*bits)≤growth*M bits) → ∀ N, 0<N →
      programBitCharge M N≤(225280*growth)*(N^7*M (N*N))

def programmedReach (a n k : Nat) : Nat :=
  (programCache (a+n+k+1) (.reachable a n k)).toNat

def censusSourceSink (n : Nat) : Nat :=
  Nat.casesOn n 0 (fun rest => Nat.casesOn rest
    (Nat.card (SimpleCoreFamily (RootedSourceSink (0 : Fin 1) (0 : Fin 1))))
    (fun middle => Nat.card (FreshSourceSinkGraph (Fin (middle+1)) ⟨0,Nat.zero_lt_succ middle⟩)))

structure RootedSinkSpecification (A T : Nat → Nat → Nat → Nat) : Prop where
  empty : ∀ a, T a 0 0=1
  step : ∀ a n k, (T a n k : Int)=(2^n : Nat)*(A a n k : Int)-
    ∑ s ∈ Finset.range n, (n.choose s : Int)*∑ m ∈ Finset.range k,
      (T a s m : Int)*(A (a+s) (n-s) (k-m) : Int)
  one : censusSourceSink 1=1
  two : censusSourceSink 2=1
  count : ∀ n, (censusSourceSink (n+3) : Int)=2*∑ k ∈ Finset.range (n+2), (T 1 (n+1) k : Int)
  above : ∀ a n k, n<k → T a n k=0

def censusRootedExit (n : Nat) : Nat :=
  Nat.casesOn n 0 (fun rest => Nat.casesOn rest
    (Nat.card (SimpleCoreFamily (RootedExit (0 : Fin 1) (0 : Fin 1))))
    (fun middle => Nat.card (SimpleCoreFamily (RootedExit (0 : Fin (middle+2)) (1 : Fin (middle+2))))))

structure RootedExitSpecification (A F : Nat → Nat → Nat → Nat) : Prop where
  empty : ∀ a k, F a 0 k=0
  step : ∀ a n k, (F a (n+1) k : Int)=(A a (n+1) k : Int)-
    ∑ s ∈ Finset.range n, (n.choose s : Int)*∑ m ∈ Finset.range (k+1),
      (F a (s+1) m : Int)*(A (a+(s+1)) (n-s) (k-m) : Int)
  one : censusRootedExit 1=1
  count : ∀ n, (censusRootedExit (n+2) : Int)=(censusStrong (n+2) : Int)+
    ∑ m ∈ Finset.range (n+1), (n.choose m : Int)*(censusStrong (m+1) : Int)*
      ∑ k ∈ Finset.range (n+2-(m+1)+1), (F (m+1) (n+2-(m+1)) k : Int)
  above : ∀ a n k, n<k → F a n k=0

structure IdentitySpecification : Prop where
  rootedLoops : ∀ n (h : Fin n), Nat.card {E : Fin n → Fin n → Prop // RootedReducible h E} =
    rooted n h * 2^n
  sourceLoops : ∀ n (h : Fin n), Nat.card {E : Fin n → Fin n → Prop // RootedSource h E} =
    source n h * 2^(n-1)
  endpointLoops : ∀ n (h t : Fin n), Nat.card {E : Fin n → Fin n → Prop // RootedSourceSink h t E} =
    Nat.card (SimpleCoreFamily (RootedSourceSink h t)) * 2^(n-2)
  entryFactor : ∀ n (h : Fin n), rooted n h=2^(n-1)*source n h
  encoding : ∀ n (h : Fin n) (E : Fin n → Fin n → Prop), Loopless E → RootedReducible h E →
    Source (encodeEntryLoops E h) h ∧ Flow (encodeEntryLoops E h) h ∧
      T1T2Collapse (encodeEntryLoops E h) h ∧ decodeEntryLoops (encodeEntryLoops E h) h=E
  decoding : ∀ n (h : Fin n) (E : Fin n → Fin n → Prop), Source E h → Flow E h → T1T2Collapse E h →
    Loopless (decodeEntryLoops E h) ∧ RootedReducible h (decodeEntryLoops E h) ∧
      encodeEntryLoops (decodeEntryLoops E h) h=E
  encodeEquivariant : ∀ n (h : Fin n) (E F : Fin n → Fin n → Prop), RootedIsomorphic h E F →
    RootedIsomorphic h (encodeEntryLoops E h) (encodeEntryLoops F h)
  decodeEquivariant : ∀ n (h : Fin n) (E F : Fin n → Fin n → Prop), RootedIsomorphic h E F →
    RootedIsomorphic h (decodeEntryLoops E h) (decodeEntryLoops F h)
  orbitCount : ∀ n (h : Fin n), Nat.card (SimpleReducibleOrbits h)=Nat.card (LoopySourceOrbits h)

inductive CycleFamily where
  | rooted (loops : Bool)
  | source
  | strong

inductive CycleAddress where
  | block (vertices output : NumericCycleProfile)
  | acyclic (vertices output : NumericCycleProfile)
  | marked (unmarked marked output : NumericCycleProfile)
  | reachable (pools vertices output : NumericCycleProfile)
  | markedReachable (unmarked marked output : NumericCycleProfile)
  | header (vertices : NumericCycleProfile)

def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

theorem cycle_partition_finite (n : Nat) : Finite (CyclePartition n) := by sorry

attribute [local instance] cycle_partition_finite

def cycleMass (p : NumericCycleProfile) : Nat :=
  ((List.finRange (p.bound+1)).map (fun i => i.val*p.multiplicity i.val)).sum

def cycleCount (p : NumericCycleProfile) : Nat :=
  ((List.finRange (cycleMass p+1)).map (fun i => p.multiplicity i.val)).sum

def cycleSplit (p : NumericCycleProfile)
    (term : NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  populationSum (fun v : NumericCycleSelectionVector p =>
    numericCycleSelectionBinomial p v *
      term (numericCycleSelectedProfile p v) (numericCycleRemainderProfile p v))

def censusRank : CycleAddress → Nat :=
  CycleAddress.rec (motive := fun _ => Nat)
    (fun p _ => 6*cycleMass p) (fun p _ => 6*cycleMass p+1)
    (fun p q _ => 6*(cycleMass p+cycleMass q)+2)
    (fun _ p _ => 6*cycleMass p+3)
    (fun p q _ => 6*(cycleMass p+cycleMass q)+4) (fun p => 6*cycleMass p+5)

def inventoryAnchoredBlock (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (p : NumericCycleProfile) (anchor : NumericCycleProfileIndex p) (output : NumericCycleProfile) : Nat :=
  (populationSum (fun v : NumericCycleSelectionVector (numericAnchorIndexRemainder p anchor) =>
    numericCycleSelectionBinomial (numericAnchorIndexRemainder p anchor) v *
      (profileAnchorContentCell headers blocks
        (numericAnchoredSelectedProfile p anchor.fst.val (numeric_anchor_index_cycle_present p anchor) v)
        (numericAnchoredRemainderProfile p anchor.fst.val (numeric_anchor_index_cycle_present p anchor) v)
        output : Int))).toNat

def inventoryBlock (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (p output : NumericCycleProfile) : Nat :=
  match numericFirstCycleAnchor p with
  | none => emptyInventoryCoefficientCell output
  | some anchor => inventoryAnchoredBlock headers blocks p anchor output

def inventoryEdgePower (leftBound rightBound : Nat) (left right : NumericCycleProfile) : Int :=
  (2 ^ OrbitInventoryEdgeKernel leftBound rightBound left.multiplicity right.multiplicity : Nat)

def inventoryMatch (output left right : NumericCycleProfile) (coefficient : Int) : Int :=
  if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true
  then coefficient else 0

def properInventoryMatch (size : Nat) (output left right : NumericCycleProfile)
    (coefficient : Int) : Int :=
  if size = 0 then 0 else inventoryMatch output left right coefficient

def partitionInventorySum (bound : Nat) (weight : NumericCycleProfile → Int) : Int :=
  ((List.range (bound+1)).map (fun size => populationSum
    (fun parts : CyclePartition size => weight (cyclePartitionNumericProfile size parts)))).sum

def inventoryConvolution (leftSize rightSize : Nat) (left right : NumericCycleProfile → Int)
    (kernel : NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  partitionInventorySum leftSize (fun l =>
    partitionInventorySum rightSize (fun r => left l * right r * kernel l r))

def inventoryReachable (acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools p output : NumericCycleProfile) : Nat :=
  ((acyclic p output : Int) * poolInventoryKernelCell pools p output -
    cycleSplit p (fun selected rest =>
      if numericCycleProfileWeight rest = 0 then 0 else
        inventoryConvolution (numericCycleProfileWeight selected) (numericCycleProfileWeight rest)
          (fun l => reachable pools selected l) (fun r => acyclic rest r)
          (fun l r => properInventoryMatch (numericCycleProfileWeight rest) output l r
            (inventoryEdgePower (numericCycleProfileWeight rest)
              (numericCycleProfileWeight selected) rest l)))).toNat

def inventoryMarked (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (unmarked marked output : NumericCycleProfile) : Int :=
  inventoryConvolution (numericCycleProfileWeight marked) (numericCycleProfileWeight unmarked)
    (fun l => blocks marked l) (fun r => acyclic unmarked r)
    (fun l r => inventoryMatch output l r
      (AlternatingSign (NatPrefixSum (numericCycleProfileWeight marked + 1) l.multiplicity) *
        inventoryEdgePower (numericCycleProfileWeight unmarked)
          (numericCycleProfileWeight marked) unmarked l))

def inventoryMarkedReachable
    (acyclic reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (unmarked marked output : NumericCycleProfile) : Int :=
  acyclic unmarked marked output *
    poolInventoryKernelCell unitPoolNumericProfile (numericCycleProfileSum unmarked marked) output -
    cycleSplit unmarked (fun leftU rightU => cycleSplit marked (fun leftM rightM =>
      if numericCycleProfileWeight rightU + numericCycleProfileWeight rightM = 0 then 0 else
        inventoryConvolution (numericCycleProfileWeight leftU + numericCycleProfileWeight leftM)
          (numericCycleProfileWeight rightU + numericCycleProfileWeight rightM)
          (reachable leftU leftM) (acyclic rightU rightM)
          (fun l r => properInventoryMatch
            (numericCycleProfileWeight rightU + numericCycleProfileWeight rightM) output l r
            (inventoryEdgePower (numericCycleProfileWeight rightU)
              (numericCycleProfileWeight leftU + numericCycleProfileWeight leftM) rightU l))))

def inventoryHeader
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (p : NumericCycleProfile) : Nat :=
  (cycleSplit p (fun marked unmarked =>
    (2 ^ numericCycleProfileCycleCount unmarked : Nat) *
      partitionInventorySum (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked)
        (reachable unmarked marked))).toNat

def inventoryAcyclic (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (p output : NumericCycleProfile) : Nat :=
  if numericCycleProfileWeight p = 0 then emptyInventoryCoefficientCell output else
    (cycleSplit p (fun selected rest =>
      if numericCycleProfileWeight selected = 0 then 0 else
        inventoryConvolution (numericCycleProfileWeight selected) (numericCycleProfileWeight rest)
          (fun l => blocks selected l) (fun r => acyclic rest r)
          (fun l r => inventoryMatch output l r
            (nonemptySourceSign (NatPrefixSum (numericCycleProfileWeight selected + 1) l.multiplicity) *
              inventoryEdgePower (numericCycleProfileWeight selected)
                (numericCycleProfileWeight rest) selected r)))).toNat

def inventoryTransition (values : CycleAddress → Int) : CycleAddress → Int
  | .block p o => inventoryBlock
      (fun q => (values (.header q)).toNat) (fun q r => (values (.block q r)).toNat) p o
  | .acyclic p o => inventoryAcyclic
      (fun q r => (values (.block q r)).toNat) (fun q r => (values (.acyclic q r)).toNat) p o
  | .marked p q o => inventoryMarked
      (fun q r => (values (.block q r)).toNat) (fun q r => (values (.acyclic q r)).toNat) p q o
  | .reachable a p o => inventoryReachable
      (fun q r => (values (.acyclic q r)).toNat) (fun a q r => (values (.reachable a q r)).toNat) a p o
  | .markedReachable p q o => inventoryMarkedReachable
      (fun p q r => values (.marked p q r)) (fun p q r => values (.markedReachable p q r)) p q o
  | .header p => inventoryHeader (fun p q r => values (.markedReachable p q r)) p

def inventoryRun : Nat → CycleAddress → Int
  | 0, _ => 0
  | n+1, address => inventoryTransition (inventoryRun n) address

def censusTable (address : CycleAddress) : Int := inventoryRun (censusRank address+1) address

def censusReach (pools vertices : NumericCycleProfile) : Int :=
  partitionInventorySum (cycleMass vertices) (fun output => censusTable (.reachable pools vertices output))

def censusRooted (p : NumericCycleProfile) : Int :=
  cycleSplit p (fun selected rest => censusTable (.header selected) *
    censusReach (numericRootPoolProfile selected) rest)

def censusFixed (kind : CycleFamily) (p : NumericCycleProfile) : Nat :=
  match kind with
  | .rooted loops => (censusRooted p).toNat * (if loops then 2^(cycleCount p+1) else 1)
  | .source => (censusReach unitPoolNumericProfile p).toNat
  | .strong => (censusTable (.header p)).toNat

def censusNumerator (kind : CycleFamily) (n : Nat) : Nat :=
  populationSum (fun parts : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n parts
    arithmeticCycleClassWeight profile * censusFixed kind profile)

abbrev CycleVertices (p : NumericCycleProfile) :=
  (i : (length : Fin (p.bound+1)) × Fin (p.multiplicity length.val)) × Fin i.1.val

def cycleSuccessor (p : NumericCycleProfile) (v : CycleVertices p) : CycleVertices p :=
  ⟨v.1,⟨(v.2.val+1)%v.1.1.val,by sorry⟩⟩

def rootedCycleSuccessor (p : NumericCycleProfile) : Option (CycleVertices p) → Option (CycleVertices p) :=
  Option.map (cycleSuccessor p)

def cycleFixedStrong (p : NumericCycleProfile) : Nat :=
  Nat.card {E : Option (CycleVertices p) → Option (CycleVertices p) → Prop //
    Strong E ∧ Loopless E ∧ T1T2Collapse E none ∧
      ∀ a b, E a b ↔ E (rootedCycleSuccessor p a) (rootedCycleSuccessor p b)}

def endpointPredicate {V : Type} (pointed loops : Bool) (h t : V) : (V → V → Prop) → Prop :=
  if pointed then
    if loops then RootedExit h t else fun E => Loopless E ∧ RootedExit h t E
  else if loops then RootedSourceSink h t else fun E => Loopless E ∧ RootedSourceSink h t E

def endpointOrbitCount (pointed loops : Bool) (n : Nat) (h t : Fin n) : Nat :=
  Nat.card (Quotient (rootExitFamilySetoid h t (endpointPredicate pointed loops h t)))

def censusReachNat (a p o : NumericCycleProfile) : Nat :=
  (censusTable (.reachable a p o)).toNat

def censusCoStep (pointed : Bool)
    (previous : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (a p output : NumericCycleProfile) : Nat :=
  let initial : Int := if pointed then censusReachNat a (numericRootPoolProfile p) output
    else (2^numericCycleProfileCycleCount p : Nat) * (censusReachNat a p output : Int)
  (initial - cycleSplit p (fun selected rest =>
    if numericCycleProfileWeight rest=0 then 0 else
      let pool := if pointed then numericRootPoolProfile selected else selected
      inventoryConvolution (numericCycleProfileWeight pool) (numericCycleProfileWeight rest)
        (fun left => previous a selected left)
        (fun right => censusReachNat (numericCycleProfileSum a pool) rest right)
        (fun left right => inventoryMatch output left right 1))).toNat

def censusCoRun (pointed : Bool) (fuel : Nat) :
    NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat :=
  Nat.rec (fun _ _ _ => 0) (fun _ previous => censusCoStep pointed previous) fuel

def censusCo (pointed : Bool) (a p o : NumericCycleProfile) : Nat :=
  censusCoRun pointed (cycleMass p+1) a p o

def censusCoSum (pointed : Bool) (a p : NumericCycleProfile) : Nat :=
  (partitionInventorySum (cycleMass (if pointed then numericRootPoolProfile p else p))
    (fun output => (censusCo pointed a p output : Int))).toNat

def censusEndpointFixed (pointed loops : Bool) (p : NumericCycleProfile) : Nat :=
  (if pointed then
    (censusTable (.header (numericRootPoolProfile p)) +
      cycleSplit p (fun selected rest => censusTable (.header selected) *
        (censusCoSum true (numericRootPoolProfile selected) rest : Int))).toNat
   else if cycleMass p=0 then 1 else 2*censusCoSum false unitPoolNumericProfile p) *
    (if loops then 2^(cycleCount p+(if pointed then 2 else 0)) else 1)

def censusEndpointNumerator (pointed loops : Bool) (n : Nat) : Nat :=
  populationSum (fun parts : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n parts
    arithmeticCycleClassWeight profile * censusEndpointFixed pointed loops profile)

def cycleFamilyPredicate {V : Type} (kind : CycleFamily) (h : V) : (V → V → Prop) → Prop
  | E => match kind with
    | .rooted false => Loopless E ∧ RootedReducible h E
    | .rooted true => RootedReducible h E
    | .source => Loopless E ∧ RootedSource h E
    | .strong => Strong E ∧ Loopless E ∧ T1T2Collapse E h

def cycleOrbitCount (kind : CycleFamily) (n : Nat) (h : Fin n) : Nat :=
  Nat.card (Quotient (rootedFamilySetoid h (cycleFamilyPredicate kind h)))

structure RootedInventorySpecification : Prop where
  fixed : ∀ address, inventoryTransition censusTable address=censusTable address
  unique : ∀ values : CycleAddress → Int,
    (∀ address, inventoryTransition values address=values address) → values=censusTable
  header : ∀ p, censusTable (.header p)=(cycleFixedStrong p : Int)
  classes : ∀ kind n (h : Fin n), cycleOrbitCount kind n h=censusNumerator kind (n-1)/(n-1).factorial
  divisible : ∀ kind n, n.factorial ∣ censusNumerator kind n
  endpoints : ∀ pointed loops n (h t : Fin n), t≠h →
    censusEndpointNumerator pointed loops (n-2)=endpointOrbitCount pointed loops n h t*(n-2).factorial
  endpointClasses : ∀ pointed loops n (h t : Fin n), t≠h →
    endpointOrbitCount pointed loops n h t=censusEndpointNumerator pointed loops (n-2)/(n-2).factorial

theorem rooted_identities : IdentitySpecification := by sorry

theorem rooted_labeled_counts : RootedLabeledSpecification := by sorry

theorem rooted_exit_counts : ∃ T F, RootedSinkSpecification programmedReach T ∧ RootedExitSpecification programmedReach F := by sorry

theorem rooted_unlabeled_counts : RootedInventorySpecification := by sorry

theorem rooted_normal_form : ∀ n (E : Fin n → Fin n → Prop), Loopless E → Strong E →
    ∃ N, Reach (PartitionStep E) (discretePartition (Fin n)) N ∧ PartitionNormal E N ∧
      (∀ T, Reach (PartitionStep E) (discretePartition (Fin n)) T →
        PartitionNormal E T → T=N) ∧ (PartitionOneCell N ↔ HasUnpointedHeader E) := by sorry

def ProfileValues (candidate : NumericCycleProfile) (bound : Nat) (multiplicity : Nat → Nat) : Prop :=
  candidate.bound = bound ∧ candidate.multiplicity = multiplicity

theorem profile_constructors :
  (∀ first second, ProfileValues (numericCycleProfileSum first second)
    (max first.bound second.bound) (fun length => first.multiplicity length + second.multiplicity length)) ∧
  (∀ profile selected, ProfileValues (numericCycleSelectedProfile profile selected)
    (profile.bound) (numericCycleSelectionMultiplicity profile selected)) ∧
  (∀ profile selected, ProfileValues (numericCycleRemainderProfile profile selected)
    (profile.bound) (fun length => profile.multiplicity length - numericCycleSelectionMultiplicity profile selected length)) ∧
  (∀ profile, ProfileValues (numericCycleProfileRemoveUnit profile)
    (profile.bound) (removeOrbitInventory profile.multiplicity 1)) ∧
  (∀ profile period periodPositive, ProfileValues (numericCycleProfileQuotient profile period periodPositive)
    (profile.bound) (fun length => profile.multiplicity (period * length))) ∧
  (∀ profile length positive, ProfileValues (numericInventoryRemoveCycle profile length positive)
    (profile.bound) (removeOrbitInventory profile.multiplicity length)) ∧
  (∀ size partition, ProfileValues (cyclePartitionNumericProfile size partition)
    (size) partition.val) ∧
  ProfileValues unitPoolNumericProfile 1 (singletonOrbitInventory 1) ∧
  (∀ profile length present index, (numericCycleAnchorSelection profile length present index).val =
    if length = index.val then 1 else 0) ∧
  (∀ p v, (cycleSuccessor p v).1 = v.1 ∧
    (cycleSuccessor p v).2.val = (v.2.val+1)%v.1.1.val) := by sorry

end ReducibleFlow.Statement
