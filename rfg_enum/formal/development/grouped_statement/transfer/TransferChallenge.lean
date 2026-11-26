module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum

/-! Independent finite profile recurrence and Burnside interface; not whole-paper coverage. -/
@[expose] public section
noncomputable section
section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
universe u w v z
variable {V : Type u} {W : Type w} {I : Type u}
open Classical
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v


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

structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

def Source (E : V → V → Prop) (root : V) : Prop := ∀ v, ¬ E v root

def Sink (E : V → V → Prop) (sink : V) : Prop := ∀ v, ¬ E sink v

def RootedReducible (root : V) (E : V → V → Prop) : Prop :=
  Flow E root ∧ T1T2Collapse E root

def RootedSource (root : V) (E : V → V → Prop) : Prop :=
  RootedReducible root E ∧ Source E root

def RootedSourceSink (root sink : V) (E : V → V → Prop) : Prop :=
  RootedReducible root E ∧ Source E root ∧ Sink E sink ∧ ∀ v, Reach E v sink

structure GraphIso (E : V → V → Prop) (F : W → W → Prop) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w
  edge_iff : ∀ a b, E a b ↔ F (forward a) (forward b)

def RootedIsomorphic (root : V) (E F : V → V → Prop) : Prop :=
  ∃ iso : GraphIso E F, iso.forward root = root

def Binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => Binomial n k + Binomial n (k + 1)

def AlternatingSign (n : Nat) : Int := (-1 : Int) ^ n

def StrongRootedGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ T1T2Collapse E h}

def RootedExit (h exit : V) (E : V → V → Prop) : Prop :=
  RootedReducible h E ∧ ∀ v, Reach E v exit

set_option bootstrap.genMatcherCode false in
def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n


abbrev CyclicAtlasVertex (sizes : I → Nat) := Sigma (fun i => Fin (sizes i))

def orbitCycleSizes {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) : Fin (slots + 1) → Nat :=
  fun i => (length + 1) * (sizes i + 1)

abbrev OrbitCycleVertex {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :=
  CyclicAtlasVertex (orbitCycleSizes length sizes)

abbrev ReturnCycleVertex {slots : Nat} (sizes : Fin (slots + 1) → Nat) :=
  CyclicAtlasVertex (fun i => sizes i + 1)

def PointedRegion (V : Type u) := Sigma (fun h : V => StrongRootedGraph V h)

structure NumericCycleProfile where
  bound : Nat
  multiplicity : Nat → Nat
  zero : multiplicity 0 = 0
  outside : ∀ length, bound < length → multiplicity length = 0

def numericCycleCentralizerFactor (profile : NumericCycleProfile) : Nat :=
  ((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val))).prod *
  ((List.finRange (profile.bound + 1)).map
    (fun length => length.val ^ profile.multiplicity length.val)).prod

abbrev NumericCycleProfileIndex (profile : NumericCycleProfile) :=
  Sigma (fun length : Fin (profile.bound + 1) => Fin (profile.multiplicity length.val))

def ArithmeticPartitionVector : Nat → Type
  | 0 => Unit
  | bound + 1 => ArithmeticPartitionVector bound × Nat

def arithmeticPartitionVectorInventory : (bound : Nat) → ArithmeticPartitionVector bound → Nat → Nat
  | 0, _, _ => 0
  | bound + 1, vector, length =>
    if length = bound + 1 then vector.snd else arithmeticPartitionVectorInventory bound vector.fst length

theorem arithmetic_partition_vector_inventory_above (bound : Nat) (vector : ArithmeticPartitionVector bound)
    (length : Nat) (above : bound < length) : arithmeticPartitionVectorInventory bound vector length = 0 := by sorry

theorem arithmetic_partition_vector_inventory_zero (bound : Nat) (vector : ArithmeticPartitionVector bound) :
    arithmeticPartitionVectorInventory bound vector 0 = 0 := by sorry

def arithmeticPartitionNumericProfile (bound : Nat) (vector : ArithmeticPartitionVector bound) : NumericCycleProfile where
  bound := bound
  multiplicity := arithmeticPartitionVectorInventory bound vector
  zero := arithmetic_partition_vector_inventory_zero bound vector
  outside := arithmetic_partition_vector_inventory_above bound vector

def arithmeticPartitionVectors : (bound : Nat) → Nat → List (ArithmeticPartitionVector bound)
  | 0, weight => if weight = 0 then [()] else []
  | bound + 1, weight =>
    (List.range (weight + 1)).flatMap (fun count =>
      if count * (bound + 1) ≤ weight then
        (arithmeticPartitionVectors bound (weight - count * (bound + 1))).map (fun smaller => (smaller, count))
      else [])

def arithmeticNumericInventoryProfiles (bound : Nat) : List NumericCycleProfile :=
  (List.range (bound + 1)).flatMap (fun size =>
    (arithmeticPartitionVectors size size).map (arithmeticPartitionNumericProfile size))

def arithmeticProfileInventorySum (bound : Nat) (weight : NumericCycleProfile → Int) : Int :=
  ((arithmeticNumericInventoryProfiles bound).map weight).sum

def nonemptySourceSign (k : Nat) : Int := if k = 0 then 0 else AlternatingSign (k + 1)

def numericCycleInventoryEqual (first second : NumericCycleProfile) : Bool :=
  decide (∀ length : Fin (max first.bound second.bound + 1),
    first.multiplicity length.val = second.multiplicity length.val)

def numericCycleProfileSum (first second : NumericCycleProfile) : NumericCycleProfile where
  bound := max first.bound second.bound
  multiplicity := fun length => first.multiplicity length + second.multiplicity length
  zero := by rw [first.zero, second.zero]
  outside := by
    intro length beyond
    have firstBeyond : first.bound < length := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) beyond
    have secondBeyond : second.bound < length := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) beyond
    rw [first.outside length firstBeyond, second.outside length secondBeyond]

abbrev NumericCycleSelectionVector (profile : NumericCycleProfile) :=
  ∀ length : Fin (profile.bound + 1), Fin (profile.multiplicity length.val + 1)

def numericCycleSelectionMultiplicity (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Nat) : Nat :=
  if within : length ≤ profile.bound then (selected ⟨length, Nat.lt_succ_of_le within⟩).val else 0

def numericCycleRemainderProfile (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity length := profile.multiplicity length - numericCycleSelectionMultiplicity profile selected length
  zero := by rw [profile.zero]; exact Nat.zero_sub _
  outside length above := by rw [profile.outside length above]; exact Nat.zero_sub _

theorem numeric_cycle_selection_multiplicity_outside (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Nat) (above : profile.bound < length) : numericCycleSelectionMultiplicity profile selected length = 0 := by sorry

theorem numeric_cycle_selection_multiplicity_zero (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    numericCycleSelectionMultiplicity profile selected 0 = 0 := by sorry

def numericCycleSelectedProfile (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := numericCycleSelectionMultiplicity profile selected
  zero := numeric_cycle_selection_multiplicity_zero profile selected
  outside := numeric_cycle_selection_multiplicity_outside profile selected

def boundedDigitVectors : (width : Nat) → (bounds : Nat → Nat) →
    List (∀ index : Fin width, Fin (bounds index.val + 1))
  | 0, _ => [fun index => Fin.elim0 index]
  | width + 1, bounds =>
    (List.finRange (bounds 0 + 1)).flatMap (fun first =>
      (boundedDigitVectors width (fun index => bounds (index + 1))).map
        (fun rest => Fin.cases (motive := fun index : Fin (width + 1) => Fin (bounds index.val + 1)) first rest))

theorem bounded_digit_vectors_complete (width : Nat) (bounds : Nat → Nat)
    (vector : ∀ index : Fin width, Fin (bounds index.val + 1)) :
    vector ∈ boundedDigitVectors width bounds := by sorry

theorem bounded_digit_vectors_nodup (width : Nat) (bounds : Nat → Nat) :
    (boundedDigitVectors width bounds).Nodup := by sorry

def boundedDigitVectorListing (width : Nat) (bounds : Nat → Nat) :
    FiniteListing (∀ index : Fin width, Fin (bounds index.val + 1)) where
  elements := boundedDigitVectors width bounds
  nodup := bounded_digit_vectors_nodup width bounds
  complete := bounded_digit_vectors_complete width bounds

def numericCycleVectorArithmeticListing (profile : NumericCycleProfile) :
    FiniteListing (NumericCycleSelectionVector profile) :=
  boundedDigitVectorListing (profile.bound + 1) profile.multiplicity

def numericCycleAnchorFromList (profile : NumericCycleProfile) :
    List (Fin (profile.bound + 1)) → Option (NumericCycleProfileIndex profile)
  | [] => none
  | length :: rest =>
    if positive : 0 < profile.multiplicity length.val then
      some ⟨length, ⟨0, positive⟩⟩
    else numericCycleAnchorFromList profile rest

def numericFirstCycleAnchor (profile : NumericCycleProfile) : Option (NumericCycleProfileIndex profile) :=
  numericCycleAnchorFromList profile (List.finRange (profile.bound + 1))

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

theorem numeric_anchor_index_cycle_present (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) : 0 < profile.multiplicity anchor.fst.val := by sorry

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

def removeOrbitInventory (inventory : Nat → Nat) (length : Nat) : Nat → Nat :=
  fun i => if length = i then inventory i - 1 else inventory i

def numericInventoryRemoveCycle (profile : NumericCycleProfile) (length : Nat) (positive : 0 < length) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := removeOrbitInventory profile.multiplicity length
  zero := by
    have different : length ≠ 0 := by omega
    simp [removeOrbitInventory, different, profile.zero]
  outside := by
    intro target beyond
    simp [removeOrbitInventory, profile.outside target beyond]

def NumericCycleProfileDivisible (profile : NumericCycleProfile) (period : Nat) : Prop :=
  ∀ length : Fin (profile.bound + 1), 0 < profile.multiplicity length.val → period ∣ length.val

def numericCycleProfileQuotient (profile : NumericCycleProfile) (period : Nat)
    (periodPositive : 0 < period) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := fun length => profile.multiplicity (period * length)
  zero := by simp only [Nat.mul_zero, profile.zero]
  outside length above := by
    have lower := Nat.mul_le_mul_right length (Nat.succ_le_of_lt periodPositive)
    simp only [Nat.one_mul] at lower
    exact profile.outside (period * length) (Nat.lt_of_lt_of_le above lower)

def numericCycleProfileRemoveUnit (profile : NumericCycleProfile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := removeOrbitInventory profile.multiplicity 1
  zero := by simp [removeOrbitInventory, profile.zero]
  outside length above := by
    have zero := profile.outside length above
    simp [removeOrbitInventory, zero]

def singletonOrbitInventory (length : Nat) : Nat → Nat := fun i => if length = i then 1 else 0

def unitPoolNumericProfile : NumericCycleProfile where
  bound := 1
  multiplicity := singletonOrbitInventory 1
  zero := rfl
  outside := by
    intro length beyond
    have different : 1 ≠ length := by omega
    simp [singletonOrbitInventory, different]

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

abbrev numericFixedRootProfile := unitPoolNumericProfile

def numericRootPoolProfile (selected : NumericCycleProfile) : NumericCycleProfile :=
  numericCycleProfileSum numericFixedRootProfile selected

theorem rooted_iso_refl (root : V) (E : V → V → Prop) : RootedIsomorphic root E E := by sorry

theorem rooted_iso_symm {root : V} {E F : V → V → Prop}
    (isomorphic : RootedIsomorphic root E F) : RootedIsomorphic root F E := by sorry

theorem rooted_iso_trans {root : V} {E F G : V → V → Prop}
    (first : RootedIsomorphic root E F) (second : RootedIsomorphic root F G) :
    RootedIsomorphic root E G := by sorry

def rootedFamilySetoid (root : V) (P : (V → V → Prop) → Prop) : Setoid {E // P E} where
  r := fun a b => RootedIsomorphic root a.val b.val
  iseqv := ⟨fun a => rooted_iso_refl root a.val, rooted_iso_symm, rooted_iso_trans⟩

theorem publication_cycle_unit_bound : unitPoolNumericProfile.bound=1 := by sorry

theorem publication_cycle_unit_multiplicity :
    unitPoolNumericProfile.multiplicity=singletonOrbitInventory 1 := by sorry

theorem publication_cycle_anchor_value (p : NumericCycleProfile) (length : Nat)
    (present : 0<p.multiplicity length) (i : Fin (p.bound+1)) :
    (numericCycleAnchorSelection p length present i).val=(if length=i.val then 1 else 0) := by sorry

theorem publication_cycle_partition_fields (n : Nat) (vector : ArithmeticPartitionVector n) :
    (arithmeticPartitionNumericProfile n vector).bound=n ∧
      (arithmeticPartitionNumericProfile n vector).multiplicity=arithmeticPartitionVectorInventory n vector := by sorry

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

theorem publication_cycle_vector_elements (width : Nat) (bounds : Nat→Nat) :
    (boundedDigitVectorListing width bounds).elements=boundedDigitVectors width bounds := by sorry

theorem publication_cycle_selection_elements (p : NumericCycleProfile) :
    (numericCycleVectorArithmeticListing p).elements=boundedDigitVectors (p.bound+1) p.multiplicity := by sorry

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

def NatPrefixSum (n : Nat) (weight : Nat → Nat) : Nat :=
  ((finListing n).elements.map (fun i => weight i.val)).sum

def numericCycleProfileWeight (profile : NumericCycleProfile) : Nat :=
  ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum

def emptyInventoryCoefficientCell (output : NumericCycleProfile) : Nat :=
  if numericCycleProfileWeight output = 0 then 1 else 0

def OrbitInventoryEdgeKernel (leftBound rightBound : Nat) (leftInventory rightInventory : Nat → Nat) : Nat :=
  NatPrefixSum (leftBound + 1) (fun length => NatPrefixSum (rightBound + 1) (fun other =>
    leftInventory length * (rightInventory other * Nat.gcd length other)))


def sourceInventoryCoefficientCell (selected remainder output left right : NumericCycleProfile) : Int :=
  if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true then
    nonemptySourceSign (NatPrefixSum (numericCycleProfileWeight selected + 1) left.multiplicity) *
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight selected) (numericCycleProfileWeight remainder)
        selected.multiplicity right.multiplicity : Nat)
  else 0

def sourceInventoryConvolutionCell
    (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (selected remainder output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight selected) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight remainder) (fun right =>
      (blocks selected left : Int) * (acyclic remainder right : Int) *
        sourceInventoryCoefficientCell selected remainder output left right))

def guardedSourceInventoryConvolutionCell
    (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (selected remainder output : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight selected = 0 then 0 else
    sourceInventoryConvolutionCell blocks acyclic selected remainder output

def numericCycleSelectionBinomial (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : Int :=
  ((finListing (profile.bound + 1)).elements.map (fun length =>
    (Binomial (profile.multiplicity length.val) (selected length).val : Int))).prod

def acyclicProfileTransitionCell (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (profile output : NumericCycleProfile) : Nat :=
  if numericCycleProfileWeight profile = 0 then emptyInventoryCoefficientCell output else
    Int.toNat (((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
      numericCycleSelectionBinomial profile vector * guardedSourceInventoryConvolutionCell blocks acyclic
        (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output)).sum)

def numericCycleProfileCycleCount (profile : NumericCycleProfile) : Nat :=
  NatPrefixSum (numericCycleProfileWeight profile + 1) profile.multiplicity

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

def profileAnchoredBlockContentCell (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (profile : NumericCycleProfile) (anchor : NumericCycleProfileIndex profile) (output : NumericCycleProfile) : Nat :=
  Int.toNat (((numericCycleVectorArithmeticListing (numericAnchorIndexRemainder profile anchor)).elements.map (fun vector =>
    numericCycleSelectionBinomial (numericAnchorIndexRemainder profile anchor) vector *
      (profileAnchorContentCell headers blocks
        (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
        (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
        output : Int))).sum)

def blockProfileTransitionCell (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (profile output : NumericCycleProfile) : Nat :=
  match numericFirstCycleAnchor profile with
  | none => emptyInventoryCoefficientCell output
  | some anchor => profileAnchoredBlockContentCell headers blocks profile anchor output

def markedReturnCoreProfileCell (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (unmarked marked : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked)
    (reachable unmarked marked)

def fixedHeaderProfileTransitionCell
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (profile : NumericCycleProfile) : Nat :=
  Int.toNat (((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
    numericCycleSelectionBinomial profile vector *
      ((2 ^ numericCycleProfileCycleCount (numericCycleRemainderProfile profile vector) : Nat) *
        markedReturnCoreProfileCell reachable (numericCycleRemainderProfile profile vector)
          (numericCycleSelectedProfile profile vector)))).sum)

def markedSinkInventoryCoefficientCell (unmarked marked output left right : NumericCycleProfile) : Int :=
  if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true then
    AlternatingSign (NatPrefixSum (numericCycleProfileWeight marked + 1) left.multiplicity) *
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight unmarked) (numericCycleProfileWeight marked)
        unmarked.multiplicity left.multiplicity : Nat)
  else 0

def markedSinkInventoryConvolutionCell
    (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (unmarked marked output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight marked) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight unmarked) (fun right =>
      (blocks marked left : Int) * (acyclic unmarked right : Int) *
        markedSinkInventoryCoefficientCell unmarked marked output left right))

def markedAcyclicProfileTransitionCell (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (unmarked marked output : NumericCycleProfile) : Int :=
  markedSinkInventoryConvolutionCell blocks acyclic unmarked marked output

def markedReachedInventoryCoefficientCell
    (leftUnmarked leftMarked rightUnmarked rightMarked output left right : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked = 0 then 0 else
    if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true then
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight rightUnmarked)
        (numericCycleProfileWeight leftUnmarked + numericCycleProfileWeight leftMarked)
        rightUnmarked.multiplicity left.multiplicity : Nat)
    else 0

def markedReachedInventoryConvolutionCell
    (reachable acyclic : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (leftUnmarked leftMarked rightUnmarked rightMarked output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight leftUnmarked + numericCycleProfileWeight leftMarked) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked) (fun right =>
      reachable leftUnmarked leftMarked left * acyclic rightUnmarked rightMarked right *
        markedReachedInventoryCoefficientCell leftUnmarked leftMarked rightUnmarked rightMarked output left right))

def guardedMarkedReachedInventoryConvolutionCell
    (reachable acyclic : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (leftUnmarked leftMarked rightUnmarked rightMarked output : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked = 0 then 0 else
    markedReachedInventoryConvolutionCell reachable acyclic leftUnmarked leftMarked rightUnmarked rightMarked output

def poolInventoryKernelCell (pools vertices output : NumericCycleProfile) : Int :=
  (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight pools) (numericCycleProfileWeight vertices)
    pools.multiplicity output.multiplicity : Nat)

def markedReachableProfileTransitionCell
    (acyclic reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (unmarked marked output : NumericCycleProfile) : Int :=
  acyclic unmarked marked output * poolInventoryKernelCell unitPoolNumericProfile (numericCycleProfileSum unmarked marked) output -
    ((numericCycleVectorArithmeticListing unmarked).elements.map (fun unmarkedVector =>
      numericCycleSelectionBinomial unmarked unmarkedVector *
        ((numericCycleVectorArithmeticListing marked).elements.map (fun markedVector =>
          numericCycleSelectionBinomial marked markedVector * guardedMarkedReachedInventoryConvolutionCell reachable acyclic
            (numericCycleSelectedProfile unmarked unmarkedVector) (numericCycleSelectedProfile marked markedVector)
            (numericCycleRemainderProfile unmarked unmarkedVector) (numericCycleRemainderProfile marked markedVector) output)).sum)).sum

def reachedInventoryCoefficientCell (selected remainder output left right : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true then
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight remainder) (numericCycleProfileWeight selected)
        remainder.multiplicity left.multiplicity : Nat)
    else 0

def reachedInventoryConvolutionCell
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (pools selected remainder output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight selected) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight remainder) (fun right =>
      (reachable pools selected left : Int) * (acyclic remainder right : Int) *
        reachedInventoryCoefficientCell selected remainder output left right))

def guardedReachedInventoryConvolutionCell
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (pools selected remainder output : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    reachedInventoryConvolutionCell reachable acyclic pools selected remainder output

def reachableProfileTransitionCell (acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools profile output : NumericCycleProfile) : Nat :=
  Int.toNat ((acyclic profile output : Int) * poolInventoryKernelCell pools profile output -
    ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
      numericCycleSelectionBinomial profile vector * guardedReachedInventoryConvolutionCell reachable acyclic
        pools (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output)).sum)

def arithmeticCycleClassWeight (profile : NumericCycleProfile) : Nat :=
  Factorial (numericCycleProfileWeight profile) / numericCycleCentralizerFactor profile

theorem publication_cycle_fin_elements (n : Nat) : (finListing n).elements=List.finRange n := by sorry

def coreachedInventoryCoefficientCell (remainder output left right : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true then 1 else 0

def coreachedInventoryConvolutionCell
    (coreached reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools selected remainder output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight selected) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight remainder) (fun right =>
      (coreached pools selected left : Int) *
        (reachable (numericCycleProfileSum pools selected) remainder right : Int) *
          coreachedInventoryCoefficientCell remainder output left right))

def guardedCoreachedInventoryConvolutionCell
    (coreached reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools selected remainder output : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    coreachedInventoryConvolutionCell coreached reachable pools selected remainder output

def coreachSinkProfileTransitionCell
    (coreached reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools profile output : NumericCycleProfile) : Nat :=
  Int.toNat ((2 ^ numericCycleProfileCycleCount profile : Nat) * (reachable pools profile output : Int) -
    ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
      numericCycleSelectionBinomial profile vector * guardedCoreachedInventoryConvolutionCell coreached reachable
        pools (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output)).sum)

def pointedCoreachedInventoryConvolutionCell
    (coreached reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools selected remainder output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight (numericRootPoolProfile selected)) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight remainder) (fun right =>
      (coreached pools selected left : Int) *
        (reachable (numericCycleProfileSum pools (numericRootPoolProfile selected)) remainder right : Int) *
          coreachedInventoryCoefficientCell remainder output left right))

def guardedPointedCoreachedInventoryConvolutionCell
    (coreached reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools selected remainder output : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    pointedCoreachedInventoryConvolutionCell coreached reachable pools selected remainder output

def pointedCoreachProfileTransitionCell
    (coreached reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools unmarked output : NumericCycleProfile) : Nat :=
  Int.toNat ((reachable pools (numericRootPoolProfile unmarked) output : Int) -
    ((numericCycleVectorArithmeticListing unmarked).elements.map (fun vector =>
      numericCycleSelectionBinomial unmarked vector * guardedPointedCoreachedInventoryConvolutionCell coreached reachable
        pools (numericCycleSelectedProfile unmarked vector) (numericCycleRemainderProfile unmarked vector) output)).sum)

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
universe u w v z
open ReducibleFlow.Formal
def cycleMass (p : NumericCycleProfile) : Nat :=
  ((List.finRange (p.bound+1)).map (fun i => i.val*p.multiplicity i.val)).sum

def cycleCount (p : NumericCycleProfile) : Nat :=
  ((List.finRange (cycleMass p+1)).map (fun i => p.multiplicity i.val)).sum


abbrev CycleVertices (p : NumericCycleProfile) :=
  (i : (length : Fin (p.bound+1)) × Fin (p.multiplicity length.val)) × Fin i.1.val

theorem cycle_vertex_positive (p : NumericCycleProfile) (v : CycleVertices p) : 0<v.1.1.val := by sorry

def cycleSuccessor (p : NumericCycleProfile) (v : CycleVertices p) : CycleVertices p :=
  ⟨v.1,⟨(v.2.val+1)%v.1.1.val,Nat.mod_lt _ (cycle_vertex_positive p v)⟩⟩


def rootedCycleSuccessor (p : NumericCycleProfile) : Option (CycleVertices p) → Option (CycleVertices p) :=
  Option.map (cycleSuccessor p)


def cycleFixedStrong (p : NumericCycleProfile) : Nat :=
  Nat.card {E : Option (CycleVertices p) → Option (CycleVertices p) → Prop //
    Strong E ∧ Loopless E ∧ T1T2Collapse E none ∧
      ∀ a b, E a b ↔ E (rootedCycleSuccessor p a) (rootedCycleSuccessor p b)}


inductive CycleAddress where
  | block (vertices output : NumericCycleProfile)
  | acyclic (vertices output : NumericCycleProfile)
  | marked (unmarked marked output : NumericCycleProfile)
  | reachable (pools vertices output : NumericCycleProfile)
  | markedReachable (unmarked marked output : NumericCycleProfile)
  | header (vertices : NumericCycleProfile)


def cycleRank : CycleAddress → Nat
  | .block p _ => 6*cycleMass p
  | .acyclic p _ => 6*cycleMass p+1
  | .marked p q _ => 6*(cycleMass p+cycleMass q)+2
  | .reachable _ p _ => 6*cycleMass p+3
  | .markedReachable p q _ => 6*(cycleMass p+cycleMass q)+4
  | .header p => 6*cycleMass p+5


def cycleTransition (values : CycleAddress → Int) : CycleAddress → Int
  | .block p o => blockProfileTransitionCell
      (fun q => (values (.header q)).toNat) (fun q r => (values (.block q r)).toNat) p o
  | .acyclic p o => acyclicProfileTransitionCell
      (fun q r => (values (.block q r)).toNat) (fun q r => (values (.acyclic q r)).toNat) p o
  | .marked p q o => markedAcyclicProfileTransitionCell
      (fun q r => (values (.block q r)).toNat) (fun q r => (values (.acyclic q r)).toNat) p q o
  | .reachable a p o => reachableProfileTransitionCell
      (fun q r => (values (.acyclic q r)).toNat) (fun a q r => (values (.reachable a q r)).toNat) a p o
  | .markedReachable p q o => markedReachableProfileTransitionCell
      (fun p q r => values (.marked p q r)) (fun p q r => values (.markedReachable p q r)) p q o
  | .header p => fixedHeaderProfileTransitionCell (fun p q r => values (.markedReachable p q r)) p


def cycleRun : Nat → CycleAddress → Int
  | 0,_ => 0
  | n+1,address => cycleTransition (cycleRun n) address


def compiledCycleTable (address : CycleAddress) : Int :=
  cycleRun (cycleRank address+1) address

theorem compiled_cycle_table_fixed :
    ∀ address, cycleTransition compiledCycleTable address=compiledCycleTable address := by sorry

theorem compiled_cycle_table_unique (values : CycleAddress → Int)
    (fixed : ∀ address, cycleTransition values address=values address) :
    values=compiledCycleTable := by sorry

theorem compiled_cycle_table_header (p : NumericCycleProfile) :
    compiledCycleTable (.header p)=(cycleFixedStrong p : Int) := by sorry

inductive CycleFamily where
  | rooted (loops : Bool)
  | source
  | strong


def cycleFamilyPredicate {V : Type} (kind : CycleFamily) (h : V) : (V → V → Prop) → Prop
  | E => match kind with
    | .rooted false => Loopless E ∧ RootedReducible h E
    | .rooted true => RootedReducible h E
    | .source => Loopless E ∧ RootedSource h E
    | .strong => Strong E ∧ Loopless E ∧ T1T2Collapse E h


def cycleOrbitCount (kind : CycleFamily) (n : Nat) (h : Fin n) : Nat :=
  Nat.card (Quotient (rootedFamilySetoid h (cycleFamilyPredicate kind h)))


def compiledCycleReach (pools vertices : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (cycleMass vertices)
    (fun output => compiledCycleTable (.reachable pools vertices output))


def compiledCycleRooted (p : NumericCycleProfile) : Int :=
  ((numericCycleVectorArithmeticListing p).elements.map (fun selected =>
    numericCycleSelectionBinomial p selected *
      compiledCycleTable (.header (numericCycleSelectedProfile p selected)) *
      compiledCycleReach (numericRootPoolProfile (numericCycleSelectedProfile p selected))
        (numericCycleRemainderProfile p selected))).sum


def compiledCycleFixed (kind : CycleFamily) (p : NumericCycleProfile) : Nat :=
  match kind with
  | .rooted loops => (compiledCycleRooted p).toNat *
      (if loops then 2^(cycleCount p+1) else 1)
  | .source => (compiledCycleReach unitPoolNumericProfile p).toNat
  | .strong => (compiledCycleTable (.header p)).toNat


def compiledCycleNumerator (kind : CycleFamily) (n : Nat) : Nat :=
  ((arithmeticPartitionVectors n n).map (fun vector =>
    let p := arithmeticPartitionNumericProfile n vector
    arithmeticCycleClassWeight p * compiledCycleFixed kind p)).sum

theorem compiled_cycle_orbit_count (kind : CycleFamily) (n : Nat) (h : Fin n) :
    cycleOrbitCount kind n h=compiledCycleNumerator kind (n-1)/(n-1).factorial := by sorry

theorem compiled_cycle_numerator_divisible (kind : CycleFamily) (n : Nat) :
    n.factorial ∣ compiledCycleNumerator kind n := by sorry

def compiledReachNat (a p o : NumericCycleProfile) : Nat :=
  (compiledCycleTable (.reachable a p o)).toNat


def coTransition (pointed : Bool)
    (previous : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (a p o : NumericCycleProfile) : Nat :=
  if pointed then pointedCoreachProfileTransitionCell previous compiledReachNat a p o
  else coreachSinkProfileTransitionCell previous compiledReachNat a p o


def coRun (pointed : Bool) (fuel : Nat) :
    NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat :=
  Nat.rec (fun _ _ _ => 0) (fun _ previous => coTransition pointed previous) fuel

def compiledCo (pointed : Bool) (a p o : NumericCycleProfile) : Nat :=
  coRun pointed (cycleMass p+1) a p o


def compiledCoSum (pointed : Bool) (a p : NumericCycleProfile) : Nat :=
  ((arithmeticNumericInventoryProfiles (cycleMass (if pointed then numericRootPoolProfile p else p))).map
    (compiledCo pointed a p)).sum


def compiledEndpointFixed (pointed loops : Bool) (p : NumericCycleProfile) : Nat :=
  (if pointed then
    ((compiledCycleTable (.header (numericRootPoolProfile p)))+
      ((numericCycleVectorArithmeticListing p).elements.map (fun selected =>
        numericCycleSelectionBinomial p selected *
          (compiledCycleTable (.header (numericCycleSelectedProfile p selected)) *
            (compiledCoSum true (numericRootPoolProfile (numericCycleSelectedProfile p selected))
              (numericCycleRemainderProfile p selected) : Int)))).sum).toNat
   else if cycleMass p=0 then 1 else 2*compiledCoSum false unitPoolNumericProfile p) *
  (if loops then 2^(cycleCount p+(if pointed then 2 else 0)) else 1)


def compiledEndpointNumerator (pointed loops : Bool) (n : Nat) : Nat :=
  ((arithmeticPartitionVectors n n).map (fun vector =>
    let p := arithmeticPartitionNumericProfile n vector
    arithmeticCycleClassWeight p * compiledEndpointFixed pointed loops p)).sum


def endpointPredicate {V : Type} (pointed loops : Bool) (h t : V) : (V → V → Prop) → Prop :=
  if pointed then
    if loops then RootedExit h t else fun E => Loopless E ∧ RootedExit h t E
  else if loops then RootedSourceSink h t else fun E => Loopless E ∧ RootedSourceSink h t E

def endpointOrbitCount (pointed loops : Bool) (n : Nat) (h t : Fin n) : Nat :=
  Nat.card (Quotient (rootExitFamilySetoid h t (endpointPredicate pointed loops h t)))

theorem compiled_endpoint_numerator_exact (pointed loops : Bool) (n : Nat) (h t : Fin n)
    (different : t≠h) : compiledEndpointNumerator pointed loops (n-2)=
      endpointOrbitCount pointed loops n h t*(n-2).factorial := by sorry

theorem compiled_endpoint_orbit_count (pointed loops : Bool) (n : Nat) (h t : Fin n)
    (different : t≠h) : endpointOrbitCount pointed loops n h t=
      compiledEndpointNumerator pointed loops (n-2)/(n-2).factorial := by sorry

abbrev RotationVertices {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :=
  OrbitCycleVertex ell gamma


def rotationZero (ell : Nat) : Fin (ell+1) := ⟨0,Nat.zero_lt_succ ell⟩

theorem rotation_mod_bound (ell value : Nat) : value%(ell+1)<ell+1 := by sorry

def rotationOne (ell : Nat) : Fin (ell+1) :=
  ⟨1%(ell+1),rotation_mod_bound ell 1⟩

theorem rotation_vertex_bound {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationVertices ell gamma) :
    (v.2.val+1)%((ell+1)*(gamma v.1+1))<((ell+1)*(gamma v.1+1)) := by sorry

def rotationNext {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationVertices ell gamma) : RotationVertices ell gamma :=
  ⟨v.1,⟨(v.2.val+1)%((ell+1)*(gamma v.1+1)),
    rotation_vertex_bound v⟩⟩

theorem rotation_origin_bound {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :
    0<(ell+1)*(gamma (rotationZero t)+1) := by sorry

def rotationOrigin {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) : RotationVertices ell gamma :=
  ⟨rotationZero t,⟨0,rotation_origin_bound ell gamma⟩⟩


abbrev RotationAssignment {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :=
  {a : RotationVertices ell gamma → Fin (ell+1) //
    (∀ v, a (rotationNext v)=a v+rotationOne ell) ∧
      a (rotationOrigin ell gamma)=rotationZero ell}

abbrev RotationFiber {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (k : Fin (ell+1)) := {v // a.val v=k}

def rotationStep {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (k : Fin (ell+1)) (v : RotationFiber a k) :
    RotationFiber a (k+rotationOne ell) := ⟨rotationNext v.val, by rw [a.property.1,v.property]⟩


abbrev RotationRegions {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) :=
  {G : (k : Fin (ell+1)) → PointedRegion (RotationFiber a k) // ∀ k,
    (G (k+rotationOne ell)).1=rotationStep a k (G k).1 ∧
    ∀ u v : RotationFiber a k, (G k).2.val u v ↔
      (G (k+rotationOne ell)).2.val (rotationStep a k u) (rotationStep a k v)}

abbrev RotationConfiguration {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :=
  (a : RotationAssignment ell gamma) × RotationRegions a


abbrev RotationReturnVertices {t : Nat} (gamma : Fin (t+1) → Nat) :=
  ReturnCycleVertex gamma

theorem rotation_return_bound {t : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationReturnVertices gamma) : (v.2.val+1)%(gamma v.1+1)<gamma v.1+1 := by sorry

def rotationReturnNext {t : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationReturnVertices gamma) : RotationReturnVertices gamma :=
  ⟨v.1,⟨(v.2.val+1)%(gamma v.1+1),rotation_return_bound v⟩⟩

def rotationReturnCount {t : Nat} (gamma : Fin (t+1) → Nat) : Nat :=
  Nat.card {G : PointedRegion (RotationReturnVertices gamma) //
    rotationReturnNext G.1=G.1 ∧ ∀ u v, G.2.val u v ↔
      G.2.val (rotationReturnNext u) (rotationReturnNext v)}

def rotationRootedCount {t : Nat} (gamma : Fin (t+1) → Nat)
    (h : RotationReturnVertices gamma) : Nat :=
  Nat.card {E : RotationReturnVertices gamma → RotationReturnVertices gamma → Prop //
    Strong E ∧ Loopless E ∧ T1T2Collapse E h ∧
      ∀ u v, E u v ↔ E (rotationReturnNext u) (rotationReturnNext v)}


def rotationIterate {V : Type} (f : V → V) (n : Nat) (v : V) : V :=
  Nat.rec v (fun _ w => f w) n

theorem rotation_position_iterate {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (n : Nat) (v : RotationVertices ell gamma) :
    a.val (rotationIterate rotationNext n v)=a.val v+
      (⟨n%(ell+1),Nat.mod_lt _ (Nat.zero_lt_succ ell)⟩ : Fin (ell+1)) := by sorry

def rotationRegionReturn {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (v : RotationFiber a (rotationZero ell)) :
    RotationFiber a (rotationZero ell) :=
  ⟨rotationIterate rotationNext (ell+1) v.val,by
    have positions := rotation_position_iterate a (ell+1) v.val
    have zeroMod : (⟨(ell+1)%(ell+1),Nat.mod_lt _ (Nat.zero_lt_succ ell)⟩ : Fin (ell+1))=0 :=
      Fin.ext (Nat.mod_self _)
    exact positions.trans ((congrArg₂ (fun x y : Fin (ell+1) => x+y) v.property zeroMod).trans (Fin.add_zero 0))⟩

def rotationExactPeriod {V : Type} (f : V → V) (v : V) (period : Nat) : Prop :=
  0<period ∧ rotationIterate f period v=v ∧
    ∀ n, 0<n → n<period → rotationIterate f n v≠v


theorem publication_rotation_zero (ell : Nat) : (rotationZero ell).val=0 := by sorry

theorem publication_rotation_one (ell : Nat) : (rotationOne ell).val=1%(ell+1) := by sorry

theorem publication_rotation_next {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationVertices ell gamma) :
    (rotationNext v).1=v.1 ∧ (rotationNext v).2.val=(v.2.val+1)%((ell+1)*(gamma v.1+1)) := by sorry

theorem publication_rotation_origin {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :
    (rotationOrigin ell gamma).1=rotationZero t ∧ (rotationOrigin ell gamma).2.val=0 := by sorry

theorem publication_rotation_step {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (k : Fin (ell+1)) (v : RotationFiber a k) :
    (rotationStep a k v).val=rotationNext v.val := by sorry

theorem publication_rotation_return_next {t : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationReturnVertices gamma) :
    (rotationReturnNext v).1=v.1 ∧ (rotationReturnNext v).2.val=(v.2.val+1)%(gamma v.1+1) := by sorry

theorem publication_rotation_return {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (v : RotationFiber a (rotationZero ell)) :
    (rotationRegionReturn a v).val=rotationIterate rotationNext (ell+1) v.val := by sorry

theorem rotation_partition_injective {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a b : RotationAssignment ell gamma)
    (same : ∀ u v, a.val u=a.val v ↔ b.val u=b.val v) : a=b := by sorry

theorem rotation_configuration_count {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :
    Nat.card (RotationConfiguration ell gamma)=(ell+1)^t*rotationReturnCount gamma := by sorry

theorem rotation_configuration_no_header {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat)
    (noFixed : ∀ i, gamma i≠0) : Nat.card (RotationConfiguration ell gamma)=0 := by sorry

theorem rotation_configuration_fixed_header {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat)
    (h : RotationReturnVertices gamma) (fixed : rotationReturnNext h=h) :
    Nat.card (RotationConfiguration ell gamma)=
      (ell+1)^t*Nat.card {i : Fin (t+1) // gamma i=0}*rotationRootedCount gamma h := by sorry

theorem rotation_return_period {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (v : RotationFiber a (rotationZero ell)) (period : Nat)
    (exactReturn : rotationExactPeriod (rotationRegionReturn a) v period) :
    rotationExactPeriod rotationNext v.val ((ell+1)*period) := by sorry

end ReducibleFlow.Statement
