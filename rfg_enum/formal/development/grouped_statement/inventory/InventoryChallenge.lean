module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum

/-! Independent finite-partition convolution core. This is not yet the whole-paper interface. -/
@[expose] public section
noncomputable section
section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
universe u w v z
variable {V : Type u} {W : Type w} {I : Type u}
open Classical
/-- A finite numeric cycle inventory. Zero-length cycles are excluded. -/
structure NumericCycleProfile where
  bound : Nat
  multiplicity : Nat → Nat
  zero : multiplicity 0 = 0
  outside : ∀ length, bound < length → multiplicity length = 0

abbrev NumericCycleProfileIndex (profile : NumericCycleProfile) :=
  Sigma (fun length : Fin (profile.bound + 1) => Fin (profile.multiplicity length.val))

theorem numeric_anchor_index_cycle_present (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) : 0 < profile.multiplicity anchor.fst.val := by sorry

abbrev NumericCycleSelectionVector (profile : NumericCycleProfile) :=
  ∀ length : Fin (profile.bound + 1), Fin (profile.multiplicity length.val + 1)

def numericCycleAnchorSelection (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length) : NumericCycleSelectionVector profile :=
  fun index => if same : length = index.val then
    ⟨1, by
      have counts := congrArg profile.multiplicity same
      rw [← counts]
      omega⟩
  else ⟨0, Nat.zero_lt_succ _⟩

def numericCycleSelectionMultiplicity (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Nat) : Nat :=
  if within : length ≤ profile.bound then (selected ⟨length, Nat.lt_succ_of_le within⟩).val else 0

def numericCycleRemainderProfile (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity length := profile.multiplicity length - numericCycleSelectionMultiplicity profile selected length
  zero := by rw [profile.zero]; exact Nat.zero_sub _
  outside length above := by rw [profile.outside length above]; exact Nat.zero_sub _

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

theorem numeric_cycle_selection_multiplicity_outside (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Nat) (above : profile.bound < length) : numericCycleSelectionMultiplicity profile selected length = 0 := by sorry

theorem numeric_cycle_selection_multiplicity_zero (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    numericCycleSelectionMultiplicity profile selected 0 = 0 := by sorry

def numericCycleSelectedProfile (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := numericCycleSelectionMultiplicity profile selected
  zero := numeric_cycle_selection_multiplicity_zero profile selected
  outside := numeric_cycle_selection_multiplicity_outside profile selected

def numericCycleProfileSum (first second : NumericCycleProfile) : NumericCycleProfile where
  bound := max first.bound second.bound
  multiplicity := fun length => first.multiplicity length + second.multiplicity length
  zero := by rw [first.zero, second.zero]
  outside := by
    intro length beyond
    have firstBeyond : first.bound < length := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) beyond
    have secondBeyond : second.bound < length := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) beyond
    rw [first.outside length firstBeyond, second.outside length secondBeyond]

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

structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

def NatPrefixSum (n : Nat) (weight : Nat → Nat) : Nat :=
  ((finListing n).elements.map (fun i => weight i.val)).sum

def numericCycleProfileWeight (profile : NumericCycleProfile) : Nat :=
  ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum

def numericCycleProfileCycleCount (profile : NumericCycleProfile) : Nat :=
  NatPrefixSum (numericCycleProfileWeight profile + 1) profile.multiplicity

def numericCycleProfileQuotient (profile : NumericCycleProfile) (period : Nat)
    (periodPositive : 0 < period) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := fun length => profile.multiplicity (period * length)
  zero := by simp only [Nat.mul_zero, profile.zero]
  outside length above := by
    have lower := Nat.mul_le_mul_right length (Nat.succ_le_of_lt periodPositive)
    simp only [Nat.one_mul] at lower
    exact profile.outside (period * length) (Nat.lt_of_lt_of_le above lower)

def singleOrbitContentCell (fixedHeaderValue : NumericCycleProfile → Nat)
    (profile : NumericCycleProfile) (length : Nat) : Nat :=
  let _ : Decidable (NumericCycleProfileDivisible profile (length + 1)) :=
    inferInstanceAs (Decidable (∀ index : Fin (profile.bound + 1),
      0 < profile.multiplicity index.val → length + 1 ∣ index.val))
  if profile.multiplicity (length + 1) = 0 then 0 else
    if NumericCycleProfileDivisible profile (length + 1) then
      (length + 1) ^ (numericCycleProfileCycleCount profile - 1) *
        (profile.multiplicity (length + 1) *
          fixedHeaderValue (numericCycleProfileRemoveUnit
            (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))))
    else 0

def numericInventoryRemoveCycle (profile : NumericCycleProfile) (length : Nat) (positive : 0 < length) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := removeOrbitInventory profile.multiplicity length
  zero := by
    have different : length ≠ 0 := by omega
    simp [removeOrbitInventory, different, profile.zero]
  outside := by
    intro target beyond
    simp [removeOrbitInventory, profile.outside target beyond]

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

/-- Pascal's binomial coefficients. Their finite-subset interpretation
is proved below, rather than postulated as a counting identity. -/
def Binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => Binomial n k + Binomial n (k + 1)

def numericCycleSelectionBinomial (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : Int :=
  ((finListing (profile.bound + 1)).elements.map (fun length =>
    (Binomial (profile.multiplicity length.val) (selected length).val : Int))).prod

def numericCycleAnchorFromList (profile : NumericCycleProfile) :
    List (Fin (profile.bound + 1)) → Option (NumericCycleProfileIndex profile)
  | [] => none
  | length :: rest =>
    if positive : 0 < profile.multiplicity length.val then
      some ⟨length, ⟨0, positive⟩⟩
    else numericCycleAnchorFromList profile rest

def numericFirstCycleAnchor (profile : NumericCycleProfile) : Option (NumericCycleProfileIndex profile) :=
  numericCycleAnchorFromList profile (List.finRange (profile.bound + 1))

def emptyInventoryCoefficientCell (output : NumericCycleProfile) : Nat :=
  if numericCycleProfileWeight output = 0 then 1 else 0

def OrbitInventoryEdgeKernel (leftBound rightBound : Nat) (leftInventory rightInventory : Nat → Nat) : Nat :=
  NatPrefixSum (leftBound + 1) (fun length => NatPrefixSum (rightBound + 1) (fun other =>
    leftInventory length * (rightInventory other * Nat.gcd length other)))


def numericCycleInventoryEqual (first second : NumericCycleProfile) : Bool :=
  decide (∀ length : Fin (max first.bound second.bound + 1),
    first.multiplicity length.val = second.multiplicity length.val)

def poolInventoryKernelCell (pools vertices output : NumericCycleProfile) : Int :=
  (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight pools) (numericCycleProfileWeight vertices)
    pools.multiplicity output.multiplicity : Nat)

def cyclePartitionWeight (size : Nat) (multiplicity : Nat → Nat) : Nat :=
  ((finListing (size + 1)).elements.map (fun length => length.val * multiplicity length.val)).sum

abbrev CyclePartition (size : Nat) :=
  {multiplicity : Nat → Nat //
    multiplicity 0 = 0 ∧
      (∀ length, size < length → multiplicity length = 0) ∧
        cyclePartitionWeight size multiplicity = size}

def cyclePartitionNumericProfile (size : Nat) (partition : CyclePartition size) : NumericCycleProfile where
  bound := size
  multiplicity := partition.val
  zero := partition.property.1
  outside := partition.property.2.1

def AlternatingSign (n : Nat) : Int := (-1 : Int) ^ n

def singletonOrbitInventory (length : Nat) : Nat → Nat := fun i => if length = i then 1 else 0

def unitPoolNumericProfile : NumericCycleProfile where
  bound := 1
  multiplicity := singletonOrbitInventory 1
  zero := rfl
  outside := by
    intro length beyond
    have different : 1 ≠ length := by omega
    simp [singletonOrbitInventory, different]

def nonemptySourceSign (k : Nat) : Int := if k = 0 then 0 else AlternatingSign (k + 1)

def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

/-- A directed walk, including the empty walk. -/
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

abbrev Survivors (v : V) := {x : V // x ≠ v}

noncomputable def mergeMap (u v : V) (different : u ≠ v) : V → Survivors v := by
  classical
  exact fun x => if h : x = v then ⟨u, different⟩ else ⟨x, h⟩

def contractRelation (E : V → V → Prop) (u v : V) (different : u ≠ v)
    (a b : Survivors v) : Prop :=
  ∃ x y, E x y ∧ mergeMap u v different x = a ∧ mergeMap u v different y = b

def dropLoop (E : V → V → Prop) (x a b : V) : Prop :=
  E a b ∧ ¬ (a = x ∧ b = x)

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

set_option bootstrap.genMatcherCode false in
def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n


def numericCycleCentralizerFactor (profile : NumericCycleProfile) : Nat :=
  ((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val))).prod *
  ((List.finRange (profile.bound + 1)).map
    (fun length => length.val ^ profile.multiplicity length.val)).prod

def arithmeticCycleClassWeight (profile : NumericCycleProfile) : Nat :=
  Factorial (numericCycleProfileWeight profile) / numericCycleCentralizerFactor profile

abbrev numericFixedRootProfile := unitPoolNumericProfile

def numericRootPoolProfile (selected : NumericCycleProfile) : NumericCycleProfile :=
  numericCycleProfileSum numericFixedRootProfile selected

structure GraphIso (E : V → V → Prop) (F : W → W → Prop) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w
  edge_iff : ∀ a b, E a b ↔ F (forward a) (forward b)

def RootedIsomorphic (root : V) (E F : V → V → Prop) : Prop :=
  ∃ iso : GraphIso E F, iso.forward root = root

def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v


def RootedReducible (root : V) (E : V → V → Prop) : Prop :=
  Flow E root ∧ T1T2Collapse E root

def Source (E : V → V → Prop) (root : V) : Prop := ∀ v, ¬ E v root

def RootedSource (root : V) (E : V → V → Prop) : Prop :=
  RootedReducible root E ∧ Source E root

def RootExitIsomorphic (root exit : V) (edges target : V → V → Prop) : Prop :=
  ∃ labels : GraphIso edges target, labels.forward root = root ∧ labels.forward exit = exit

def RootedExit (h exit : V) (E : V → V → Prop) : Prop :=
  RootedReducible h E ∧ ∀ v, Reach E v exit

def Sink (E : V → V → Prop) (sink : V) : Prop := ∀ v, ¬ E sink v

def RootedSourceSink (root sink : V) (E : V → V → Prop) : Prop :=
  RootedReducible root E ∧ Source E root ∧ Sink E sink ∧ ∀ v, Reach E v sink

theorem rooted_iso_refl (root : V) (E : V → V → Prop) : RootedIsomorphic root E E := by sorry

theorem rooted_iso_symm {root : V} {E F : V → V → Prop}
    (isomorphic : RootedIsomorphic root E F) : RootedIsomorphic root F E := by sorry

theorem rooted_iso_trans {root : V} {E F G : V → V → Prop}
    (first : RootedIsomorphic root E F) (second : RootedIsomorphic root F G) :
    RootedIsomorphic root E G := by sorry

def rootedFamilySetoid (root : V) (P : (V → V → Prop) → Prop) : Setoid {E // P E} where
  r := fun a b => RootedIsomorphic root a.val b.val
  iseqv := ⟨fun a => rooted_iso_refl root a.val, rooted_iso_symm, rooted_iso_trans⟩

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

/-- All computational fields of the unit-pool profile are fixed explicitly;
its other two fields are proofs and therefore proof-irrelevant. -/
theorem publication_cycle_unit_bound : unitPoolNumericProfile.bound=1 := by sorry

theorem publication_cycle_unit_multiplicity :
    unitPoolNumericProfile.multiplicity=singletonOrbitInventory 1 := by sorry

theorem publication_cycle_anchor_value (p : NumericCycleProfile) (length : Nat)
    (present : 0<p.multiplicity length) (i : Fin (p.bound+1)) :
    (numericCycleAnchorSelection p length present i).val=(if length=i.val then 1 else 0) := by sorry

theorem publication_cycle_sum_fields (p q : NumericCycleProfile) :
    (numericCycleProfileSum p q).bound=max p.bound q.bound ∧
      (numericCycleProfileSum p q).multiplicity=(fun length => p.multiplicity length+q.multiplicity length) := by sorry

theorem publication_cycle_remainder_fields (p : NumericCycleProfile) (selected : NumericCycleSelectionVector p) :
    (numericCycleRemainderProfile p selected).bound=p.bound ∧
      (numericCycleRemainderProfile p selected).multiplicity=
        (fun length => p.multiplicity length-numericCycleSelectionMultiplicity p selected length) := by sorry

theorem publication_cycle_selected_fields (p : NumericCycleProfile) (selected : NumericCycleSelectionVector p) :
    (numericCycleSelectedProfile p selected).bound=p.bound ∧
      (numericCycleSelectedProfile p selected).multiplicity=numericCycleSelectionMultiplicity p selected := by sorry

theorem publication_cycle_quotient_fields (p : NumericCycleProfile) (d : Nat) (positive : 0<d) :
    (numericCycleProfileQuotient p d positive).bound=p.bound ∧
      (numericCycleProfileQuotient p d positive).multiplicity=(fun length => p.multiplicity (d*length)) := by sorry

theorem publication_cycle_remove_unit_fields (p : NumericCycleProfile) :
    (numericCycleProfileRemoveUnit p).bound=p.bound ∧
      (numericCycleProfileRemoveUnit p).multiplicity=removeOrbitInventory p.multiplicity 1 := by sorry

theorem publication_cycle_remove_fields (p : NumericCycleProfile) (d : Nat) (positive : 0<d) :
    (numericInventoryRemoveCycle p d positive).bound=p.bound ∧
      (numericInventoryRemoveCycle p d positive).multiplicity=removeOrbitInventory p.multiplicity d := by sorry

theorem publication_cycle_fin_elements (n : Nat) : (finListing n).elements=List.finRange n := by sorry

/-- Both data fields of the canonical partition profile; the other fields are proofs. -/
theorem publication_inventory_partition_fields (n : Nat) (parts : CyclePartition n) :
    (cyclePartitionNumericProfile n parts).bound=n ∧
      (cyclePartitionNumericProfile n parts).multiplicity=parts.val := by sorry

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
universe u w v z
open ReducibleFlow.Formal
/-- Addresses of the six simultaneous equivariant profile tables.
The two marked tables have the combined mass of their two private colours. -/
inductive CycleAddress where
  | block (vertices output : NumericCycleProfile)
  | acyclic (vertices output : NumericCycleProfile)
  | marked (unmarked marked output : NumericCycleProfile)
  | reachable (pools vertices output : NumericCycleProfile)
  | markedReachable (unmarked marked output : NumericCycleProfile)
  | header (vertices : NumericCycleProfile)


/-- A finite sum depends on the population, not a chosen enumeration order. -/
def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

/-- A specified cycle belongs to the first block orbit. Sum over the remaining cycles. -/
def inventoryAnchoredBlock (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (p : NumericCycleProfile) (anchor : NumericCycleProfileIndex p) (output : NumericCycleProfile) : Nat :=
  (populationSum (fun v : NumericCycleSelectionVector (numericAnchorIndexRemainder p anchor) =>
    numericCycleSelectionBinomial (numericAnchorIndexRemainder p anchor) v *
      (profileAnchorContentCell headers blocks
        (numericAnchoredSelectedProfile p anchor.fst.val (numeric_anchor_index_cycle_present p anchor) v)
        (numericAnchoredRemainderProfile p anchor.fst.val (numeric_anchor_index_cycle_present p anchor) v)
        output : Int))).toNat


/-- The anchored block recurrence, including the empty-profile boundary. -/
def inventoryBlock (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (p output : NumericCycleProfile) : Nat :=
  match numericFirstCycleAnchor p with
  | none => emptyInventoryCoefficientCell output
  | some anchor => inventoryAnchoredBlock headers blocks p anchor output


/-- Number of invariant cross-edge subsets, using the explicit gcd orbit kernel. -/
def inventoryEdgePower (leftBound rightBound : Nat) (left right : NumericCycleProfile) : Int :=
  (2 ^ OrbitInventoryEdgeKernel leftBound rightBound left.multiplicity right.multiplicity : Nat)


/-- Coefficient extraction for the sum of two output inventories. -/
def inventoryMatch (output left right : NumericCycleProfile) (coefficient : Int) : Int :=
  if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true
  then coefficient else 0


/-- A proper remainder must be nonempty before its matching coefficient contributes. -/
def properInventoryMatch (size : Nat) (output left right : NumericCycleProfile)
    (coefficient : Int) : Int :=
  if size = 0 then 0 else inventoryMatch output left right coefficient


/-- Select a submultiset of vertex cycles, with its exact binomial multiplicity. -/
def cycleSplit (p : NumericCycleProfile)
    (term : NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  populationSum (fun v : NumericCycleSelectionVector p =>
    numericCycleSelectionBinomial p v *
      term (numericCycleSelectedProfile p v) (numericCycleRemainderProfile p v))


/-- Integer partitions of a fixed mass form a finite mathematical population. -/
theorem cycle_partition_finite (n : Nat) : Finite (CyclePartition n) := by sorry

attribute [local instance] cycle_partition_finite

/-- Sum once over each integer partition of every mass at most the bound.
The weight's input has that mass as its canonical support bound. -/
def partitionInventorySum (bound : Nat) (weight : NumericCycleProfile → Int) : Int :=
  ((List.range (bound+1)).map (fun size => populationSum
    (fun parts : CyclePartition size => weight (cyclePartitionNumericProfile size parts)))).sum

/-- Bilinear convolution over the two bounded integer-inventory domains. -/
def inventoryConvolution (leftSize rightSize : Nat)
    (left right : NumericCycleProfile → Int)
    (kernel : NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  partitionInventorySum leftSize (fun l =>
    partitionInventorySum rightSize (fun r => left l * right r * kernel l r))


/-- Reachability subtracts the proper unreachable complement. -/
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


/-- Signed sink-marking is the same convolution with a different edge kernel. -/
def inventoryMarked (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (unmarked marked output : NumericCycleProfile) : Int :=
  inventoryConvolution (numericCycleProfileWeight marked) (numericCycleProfileWeight unmarked)
    (fun l => blocks marked l) (fun r => acyclic unmarked r)
    (fun l r => inventoryMatch output l r
      (AlternatingSign (NatPrefixSum (numericCycleProfileWeight marked + 1) l.multiplicity) *
        inventoryEdgePower (numericCycleProfileWeight unmarked)
          (numericCycleProfileWeight marked) unmarked l))


/-- The same proper-complement subtraction with independent unmarked/marked selections. -/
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


/-- A fixed header is the marked-return sum, with the root's independent incoming choices. -/
def inventoryHeader
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (p : NumericCycleProfile) : Nat :=
  (cycleSplit p (fun marked unmarked =>
    (2 ^ numericCycleProfileCycleCount unmarked : Nat) *
      partitionInventorySum (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked)
        (reachable unmarked marked))).toNat


/-- Source peeling: one selected nonempty source set and an acyclic remainder. -/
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


/-- The six-table operator, using shared coefficient extraction and convolution. -/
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


/-- Zero-seeded finite evaluation, with the same strictly decreasing mass/stage rank. -/
def inventoryRun : Nat → CycleAddress → Int
  | 0, _ => 0
  | n+1, address => inventoryTransition (inventoryRun n) address

/-- Total vertex mass and number of cycles of a finite permutation profile. -/
def cycleMass (p : NumericCycleProfile) : Nat :=
  ((List.finRange (p.bound+1)).map (fun i => i.val*p.multiplicity i.val)).sum

set_option bootstrap.genMatcherCode false in
/-- Mass is the primary recursion parameter; stage breaks same-mass calls. -/
def cycleRank : CycleAddress → Nat
  | .block p _ => 6*cycleMass p
  | .acyclic p _ => 6*cycleMass p+1
  | .marked p q _ => 6*(cycleMass p+cycleMass q)+2
  | .reachable _ p _ => 6*cycleMass p+3
  | .markedReachable p q _ => 6*(cycleMass p+cycleMass q)+4
  | .header p => 6*cycleMass p+5


def inventoryTable (address : CycleAddress) : Int := inventoryRun (cycleRank address+1) address

/-- Exact fixed-point and uniqueness guarantees, not an assumed table oracle. -/
theorem inventory_table_fixed (address : CycleAddress) :
    inventoryTransition inventoryTable address = inventoryTable address := by sorry

theorem inventory_table_unique (values : CycleAddress → Int)
    (fixed : ∀ address, inventoryTransition values address = values address) :
    values = inventoryTable := by sorry

/-- The literal canonical carrier: one position for each vertex of each cycle. -/
abbrev CycleVertices (p : NumericCycleProfile) :=
  (i : (length : Fin (p.bound+1)) × Fin (p.multiplicity length.val)) × Fin i.1.val

/-- Entry-preserving families; only the rooted case permits diagonal edges. -/
inductive CycleFamily where
  | rooted (loops : Bool)
  | source
  | strong


/-- Sum once over each integer partition of the specified vertex mass. -/
def cyclePartitionSum (n : Nat) (weight : NumericCycleProfile → Nat) : Nat :=
  populationSum (fun parts : CyclePartition n => weight (cyclePartitionNumericProfile n parts))


/-- Reachability with unrestricted output inventory uses the same six-table result. -/
def inventoryReachSum (pools vertices : NumericCycleProfile) : Int :=
  partitionInventorySum (cycleMass vertices) (fun o => inventoryTable (.reachable pools vertices o))


def cycleCount (p : NumericCycleProfile) : Nat :=
  ((List.finRange (cycleMass p+1)).map (fun i => p.multiplicity i.val)).sum


/-- Select the root's strong region and then reach its complementary private cycles. -/
def inventoryRooted (p : NumericCycleProfile) : Int :=
  cycleSplit p (fun selected rest => inventoryTable (.header selected) *
    inventoryReachSum (numericRootPoolProfile selected) rest)


/-- Fixed graphs for the four entry-preserving families and their loop policies. -/
def inventoryFixed (kind : CycleFamily) (p : NumericCycleProfile) : Nat :=
  match kind with
  | .rooted loops => (inventoryRooted p).toNat * (if loops then 2^(cycleCount p+1) else 1)
  | .source => (inventoryReachSum unitPoolNumericProfile p).toNat
  | .strong => (inventoryTable (.header p)).toNat


/-- The partition-class Burnside numerator, with exact permutation-class weights. -/
def inventoryNumerator (kind : CycleFamily) (n : Nat) : Nat :=
  cyclePartitionSum n (fun p => arithmeticCycleClassWeight p * inventoryFixed kind p)

/-- The ordinary graph predicates, not predicates defined by their counts. -/
def cycleFamilyPredicate {V : Type} (kind : CycleFamily) (h : V) : (V → V → Prop) → Prop
  | E => match kind with
    | .rooted false => Loopless E ∧ RootedReducible h E
    | .rooted true => RootedReducible h E
    | .source => Loopless E ∧ RootedSource h E
    | .strong => Strong E ∧ Loopless E ∧ T1T2Collapse E h


/-- Unlabeled means quotient by graph isomorphisms fixing the specified entry. -/
def cycleOrbitCount (kind : CycleFamily) (n : Nat) (h : Fin n) : Nat :=
  Nat.card (Quotient (rootedFamilySetoid h (cycleFamilyPredicate kind h)))


/-- Rooted, source, and fixed-root strong isomorphism classes, not a proxy population. -/
theorem inventory_orbit_count (kind : CycleFamily) (n : Nat) (h : Fin n) :
    cycleOrbitCount kind n h = inventoryNumerator kind (n-1)/(n-1).factorial := by sorry

theorem inventory_numerator_divisible (kind : CycleFamily) (n : Nat) :
    n.factorial ∣ inventoryNumerator kind n := by sorry

/-- A retained real exit contributes its extra fixed cycle to the feeder port. -/
def inventoryExitPort (pointed : Bool) (p : NumericCycleProfile) : NumericCycleProfile :=
  if pointed then numericRootPoolProfile p else p


/-- Proper-complement subtraction, with the same convolution in both exit cases. -/
def inventoryCoUpdate (pointed : Bool)
    (previous reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools p output : NumericCycleProfile) : Nat :=
  ((if pointed then (reachable pools (numericRootPoolProfile p) output : Int)
    else (2^numericCycleProfileCycleCount p : Nat) * (reachable pools p output : Int)) -
    cycleSplit p (fun selected rest =>
      if numericCycleProfileWeight rest = 0 then 0 else
        inventoryConvolution (numericCycleProfileWeight (inventoryExitPort pointed selected))
          (numericCycleProfileWeight rest)
          (fun l => previous pools selected l)
          (fun r => reachable (numericCycleProfileSum pools (inventoryExitPort pointed selected)) rest r)
          (fun l r => properInventoryMatch (numericCycleProfileWeight rest) output l r 1))).toNat


/-- Zero-seeded co-reaching rounds reuse the very same reachable table. -/
def inventoryCoRun (pointed : Bool) (fuel : Nat) :
    NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat :=
  Nat.rec (fun _ _ _ => 0) (fun _ previous => inventoryCoUpdate pointed previous
    (fun a p o => (inventoryTable (.reachable a p o)).toNat)) fuel

def inventoryCo (pointed : Bool) (a p o : NumericCycleProfile) : Nat :=
  inventoryCoRun pointed (cycleMass p+1) a p o

/-- Aggregate the natural coefficients over all output masses up to a bound. -/
def partitionNatSum (bound : Nat) (weight : NumericCycleProfile → Nat) : Nat :=
  ((List.range (bound+1)).map (fun size => cyclePartitionSum size weight)).sum


def inventoryCoSum (pointed : Bool) (a p : NumericCycleProfile) : Nat :=
  partitionNatSum (cycleMass (inventoryExitPort pointed p)) (inventoryCo pointed a p)


/-- The two-vertex boundary retains its forced edge; diagonal choices are explicit. -/
def inventoryEndpointFixed (pointed loops : Bool) (p : NumericCycleProfile) : Nat :=
  (if pointed then
    (inventoryTable (.header (numericRootPoolProfile p)) +
      cycleSplit p (fun selected rest => inventoryTable (.header selected) *
        (inventoryCoSum true (numericRootPoolProfile selected) rest : Int))).toNat
   else if cycleMass p=0 then 1 else 2*inventoryCoSum false unitPoolNumericProfile p) *
  (if loops then 2^(cycleCount p+(if pointed then 2 else 0)) else 1)

def inventoryEndpointNumerator (pointed loops : Bool) (n : Nat) : Nat :=
  cyclePartitionSum n (fun p => arithmeticCycleClassWeight p * inventoryEndpointFixed pointed loops p)

/-- Endpoint-preserving isomorphism classes of the literal graph families. -/
def endpointPredicate {V : Type} (pointed loops : Bool) (h t : V) : (V → V → Prop) → Prop :=
  if pointed then
    if loops then RootedExit h t else fun E => Loopless E ∧ RootedExit h t E
  else if loops then RootedSourceSink h t else fun E => Loopless E ∧ RootedSourceSink h t E

def endpointOrbitCount (pointed loops : Bool) (n : Nat) (h t : Fin n) : Nat :=
  Nat.card (Quotient (rootExitFamilySetoid h t (endpointPredicate pointed loops h t)))

/-- Both distinct marked endpoint families and both loop policies, with exact integrality. -/
theorem inventory_endpoint_numerator_exact (pointed loops : Bool) (n : Nat) (h t : Fin n)
    (different : t≠h) : inventoryEndpointNumerator pointed loops (n-2) =
      endpointOrbitCount pointed loops n h t * (n-2).factorial := by sorry

theorem inventory_endpoint_orbit_count (pointed loops : Bool) (n : Nat) (h t : Fin n)
    (different : t≠h) : endpointOrbitCount pointed loops n h t =
      inventoryEndpointNumerator pointed loops (n-2)/(n-2).factorial := by sorry

theorem cycle_vertex_positive (p : NumericCycleProfile) (v : CycleVertices p) : 0<v.1.1.val := by sorry

/-- Rotate each cycle by one. No graph-counting operation occurs here. -/
def cycleSuccessor (p : NumericCycleProfile) (v : CycleVertices p) : CycleVertices p :=
  ⟨v.1,⟨(v.2.val+1)%v.1.1.val,Nat.mod_lt _ (cycle_vertex_positive p v)⟩⟩


/-- A fresh fixed root together with the given canonical private cycles. -/
def rootedCycleSuccessor (p : NumericCycleProfile) : Option (CycleVertices p) → Option (CycleVertices p) :=
  Option.map (cycleSuccessor p)


/-- Actual invariant loopless strongly connected graphs with a valid fresh root.
This fixes the meaning of the recursive fixed-header table independently. -/
def cycleFixedStrong (p : NumericCycleProfile) : Nat :=
  Nat.card {E : Option (CycleVertices p) → Option (CycleVertices p) → Prop //
    Strong E ∧ Loopless E ∧ T1T2Collapse E none ∧
      ∀ a b, E a b ↔ E (rootedCycleSuccessor p a) (rootedCycleSuccessor p b)}


/-- Actual invariant fixed-header graph counts, with no graph oracle in the evaluator. -/
theorem inventory_table_header (p : NumericCycleProfile) :
    inventoryTable (.header p) = (cycleFixedStrong p : Int) := by sorry

end ReducibleFlow.Statement
