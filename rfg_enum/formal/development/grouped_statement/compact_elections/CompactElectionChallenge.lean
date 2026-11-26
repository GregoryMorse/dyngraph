module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
section
universe u w
variable {V : Type u} {W : Type w}
structure LabelIso (V : Type u) (W : Type w) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w

end

section
universe u
variable {V : Type u}
inductive ElectionMode where
  | some
  | every

end

section
universe u w
variable {V : Type u} {W : Type w}
def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

structure GraphIso (E : V → V → Prop) (F : W → W → Prop) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w
  edge_iff : ∀ a b, E a b ↔ F (forward a) (forward b)

end

section
universe u
variable {V : Type u}
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def SameSCC (E : V → V → Prop) (a b : V) : Prop :=
  Reach E a b ∧ Reach E b a

end

section
universe u w
variable {V : Type u} {W : Type w}
def Source (E : V → V → Prop) (root : V) : Prop := ∀ v, ¬ E v root

end

section
universe u
variable {V : Type u}
def dropLoop (E : V → V → Prop) (x a b : V) : Prop :=
  E a b ∧ ¬ (a = x ∧ b = x)

end

section
universe u w
variable {V : Type u} {W : Type w}
abbrev Survivors (v : V) := {x : V // x ≠ v}

noncomputable def mergeMap (u v : V) (different : u ≠ v) : V → Survivors v := by
  classical
  exact fun x => if h : x = v then ⟨u, different⟩ else ⟨x, h⟩

def contractRelation (E : V → V → Prop) (u v : V) (different : u ≠ v)
    (a b : Survivors v) : Prop :=
  ∃ x y, E x y ∧ mergeMap u v different x = a ∧ mergeMap u v different y = b

end

section
universe u
variable {V : Type u}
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

def electionRelationFixed (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b,E a b ↔ E (permutation.forward a) (permutation.forward b)


end

section
universe u
structure NumericCycleProfile where
  bound : Nat
  multiplicity : Nat → Nat
  zero : multiplicity 0 = 0
  outside : ∀ length, bound < length → multiplicity length = 0

abbrev NumericCycleProfileIndex (profile : NumericCycleProfile) :=
  Sigma (fun length : Fin (profile.bound + 1) => Fin (profile.multiplicity length.val))

def numericCycleProfileIndexLength (profile : NumericCycleProfile) : NumericCycleProfileIndex profile → Nat :=
  fun index => index.fst.val

end

section
universe u w
variable {I : Type u} {V : Type w}
abbrev CyclicAtlasVertex (sizes : I → Nat) := Sigma (fun i => Fin (sizes i))

end

section
universe u
abbrev NumericCycleProfileVertex (profile : NumericCycleProfile) :=
  CyclicAtlasVertex (numericCycleProfileIndexLength profile)

end

section
universe u
variable {V : Type u}
def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def StrongSimpleGraph (V : Type u) := {E : V → V → Prop // Strong E ∧ Loopless E}

def SomewhereStrongGraph (V : Type u) :=
  {graph : StrongSimpleGraph V // ∃ h, T1T2Collapse graph.val h}

end

section
universe u w
variable {V : Type u} {W : Type w}
def PermutationInvariant (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b, E a b ↔ E (permutation.forward a) (permutation.forward b)


end

section
universe u
variable {V : Type u}
def RootSubsetGraph (V : Type u) (selected : V → Prop) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ ∀ h, selected h → T1T2Collapse E h}

end

section
universe u
theorem numeric_cycle_profile_index_positive (profile : NumericCycleProfile) (index : NumericCycleProfileIndex profile) :
    0 < numericCycleProfileIndexLength profile index := by sorry

end

section

def cyclicPermutation (size : Nat) (positive : 0 < size) : LabelIso (Fin size) (Fin size) := by
  letI : NeZero size := ⟨Nat.ne_of_gt positive⟩
  exact {
    forward := fun v => v + 1
    backward := fun v => v - 1
    left_inverse := fun v => by grind
    right_inverse := fun v => by grind }

end

section
universe u w
variable {I : Type u} {V : Type w}
def cyclicAtlasPermutation (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :
    LabelIso (CyclicAtlasVertex sizes) (CyclicAtlasVertex sizes) where
  forward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).forward v.snd⟩
  backward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).backward v.snd⟩
  left_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).left_inverse j)
  right_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).right_inverse j)

end

section
universe u
def numericCycleProfilePermutation (profile : NumericCycleProfile) :
    LabelIso (NumericCycleProfileVertex profile) (NumericCycleProfileVertex profile) :=
  cyclicAtlasPermutation (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)

end

section
universe u w
variable {V : Type u} {W : Type w}
def PermutationFixedPoint (permutation : LabelIso V V) := {v : V // permutation.forward v = v}

def StrongRootedGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ T1T2Collapse E h}

def EquivariantStrongRootedGraph (permutation : LabelIso V V) (h : V) :=
  {graph : StrongRootedGraph V h // PermutationInvariant permutation graph.val}

def PointedEquivariantRegion (permutation : LabelIso V V) :=
  Sigma (fun h : PermutationFixedPoint permutation => EquivariantStrongRootedGraph permutation h.val)

end

section
universe u
variable {V : Type u}
def sortedMassList (weights : List Nat) : List Nat :=
  weights.mergeSort (fun a b => decide (a ≤ b))

end

section

def uniqueMassValues : List Nat → List Nat
  | [] => []
  | w :: weights => if w ∈ uniqueMassValues weights then uniqueMassValues weights else w :: uniqueMassValues weights

def sortedMassValues (weights : List Nat) : List Nat := sortedMassList (uniqueMassValues weights)

end

section
universe u w
variable {V : Type u} {C : Type w}
def expandMassHistogram (labels : List C) (mass : C → Nat) (counts : C → Nat) : List Nat :=
  labels.flatMap (fun c => List.replicate (counts c) (mass c))

end

section

def compactMassRemainder (weights selected : List Nat) : List Nat :=
  sortedMassList (expandMassHistogram (sortedMassValues weights) id
    (fun w => weights.count w - selected.count w))

def standaloneUnlabeledMsSub (word selected : List Nat) : List Nat :=
  compactMassRemainder word selected

def standaloneUnlabeledDivisibleWord (period : Nat) (word : List Nat) : List Nat :=
  word.filter (fun length => decide (length % period = 0))

end

section
universe u
variable {C : Type u}
def standaloneUnlabeledCounterSubsets : List (Nat × Nat) → List (List Nat)
  | [] => [[]]
  | (length, available) :: rows =>
      (standaloneUnlabeledCounterSubsets rows).flatMap (fun rest =>
        (List.finRange (available + 1)).map (fun selected =>
          List.replicate selected.val length ++ rest))

end

section

def massCounterRows (weights : List Nat) : List (Nat × Nat) :=
  (sortedMassValues weights).map (fun w => (w, weights.count w))

end

section
universe u
variable {C : Type u}
def standaloneUnlabeledMsSubs (word : List Nat) : List (List Nat) :=
  (standaloneUnlabeledCounterSubsets (massCounterRows word)).map sortedMassList

end

section
universe u
variable {V : Type u}
def Binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => Binomial n k + Binomial n (k + 1)

end

section
universe u w
variable {K : Type u} {X : Type w}
def uniqueTermKeys [DecidableEq K] : List K → List K
  | [] => []
  | key :: keys => if key ∈ uniqueTermKeys keys then uniqueTermKeys keys else key :: uniqueTermKeys keys

end

section

def standaloneUnlabeledMsChoice (word selected : List Nat) : Nat :=
  ((uniqueTermKeys selected).map (fun length =>
    Binomial (word.count length) (selected.count length))).prod

def standaloneUnlabeledGamma (period largest : Nat) (selected : List Nat) : List Nat :=
  sortedMassList (largest / period :: selected.map (fun length => length / period))

def unrestrictedCycleCross (left right : List Nat) : Nat :=
  (left.map (fun a => (right.map (fun b => Nat.gcd a b)).sum)).sum

end

section
universe u
variable {V : Type u}
def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n


end

section

def numericCycleCentralizerFactor (profile : NumericCycleProfile) : Nat :=
  ((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val))).prod *
  ((List.finRange (profile.bound + 1)).map
    (fun length => length.val ^ profile.multiplicity length.val)).prod

end

section
universe u
variable {V : Type u}
theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

end

section
universe u w
variable {A : Type u} {B : Type w}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

end

section
universe u
variable {V : Type u}
def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

end

section
universe u
def numericCycleProfileWeight (profile : NumericCycleProfile) : Nat :=
  ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum

end

section
universe u
variable {V : Type u}
def arithmeticCycleClassWeight (profile : NumericCycleProfile) : Nat :=
  Factorial (numericCycleProfileWeight profile) / numericCycleCentralizerFactor profile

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

end

section
universe u w
variable {A : Type u} {B : A → Type w}
def listSigma (xs : List A) (values : ∀ a, List (B a)) : List (Sigma B) :=
  xs.flatMap (fun a => (values a).map (fun b => ⟨a, b⟩))

end

section
universe u w
variable {V : Type u} {W : Type w}
def PermutationStep (permutation : LabelIso V V) (a b : V) : Prop :=
  b = permutation.forward a ∨ a = permutation.forward b

def SamePermutationOrbit (permutation : LabelIso V V) (a b : V) : Prop :=
  Reach (PermutationStep permutation) a b

def protectedOptionLabels (iso : LabelIso V W) : LabelIso (Option V) (Option W) where
  forward := Option.map iso.forward
  backward := Option.map iso.backward
  left_inverse v := by cases v with
    | none => rfl
    | some v => exact congrArg some (iso.left_inverse v)
  right_inverse v := by cases v with
    | none => rfl
    | some v => exact congrArg some (iso.right_inverse v)

def GraphIso.refl (E : V → V → Prop) : GraphIso E E where
  forward := id
  backward := id
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl
  edge_iff := fun _ _ => Iff.rfl

def GraphIso.symm {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) : GraphIso F E where
  forward := iso.backward
  backward := iso.forward
  left_inverse := iso.right_inverse
  right_inverse := iso.left_inverse
  edge_iff := by
    intro a b
    have h := (iso.edge_iff (iso.backward a) (iso.backward b)).symm
    simpa only [iso.right_inverse] using h

def GraphIso.trans {U : Type u} {E : V → V → Prop} {F : W → W → Prop}
    {G : U → U → Prop} (first : GraphIso E F) (second : GraphIso F G) : GraphIso E G where
  forward := fun v => second.forward (first.forward v)
  backward := fun w => first.backward (second.backward w)
  left_inverse := by
    intro v
    rw [second.left_inverse, first.left_inverse]
  right_inverse := by
    intro w
    rw [first.right_inverse, second.right_inverse]
  edge_iff := fun a b => (first.edge_iff a b).trans (second.edge_iff _ _)

def graphFamilyPlainSetoid (family : (V → V → Prop) → Prop) : Setoid {edges // family edges} where
  r := fun first second => Nonempty (GraphIso first.val second.val)
  iseqv := ⟨fun graph => ⟨GraphIso.refl graph.val⟩,
    fun ⟨labels⟩ => ⟨labels.symm⟩,
    fun ⟨first⟩ ⟨second⟩ => ⟨first.trans second⟩⟩

end

section
universe u
variable {V : Type u}
theorem sameSCC_refl (E : V → V → Prop) (a : V) : SameSCC E a a := by sorry

theorem sameSCC_symm {E : V → V → Prop} {a b : V}
    (h : SameSCC E a b) : SameSCC E b a := by sorry

theorem sameSCC_trans {E : V → V → Prop} {a b c : V}
    (hab : SameSCC E a b) (hbc : SameSCC E b c) : SameSCC E a c := by sorry

def sccSetoid (E : V → V → Prop) : Setoid V where
  r := SameSCC E
  iseqv := ⟨sameSCC_refl E, sameSCC_symm, sameSCC_trans⟩

def Component (E : V → V → Prop) := Quotient (sccSetoid E)

def componentOf (E : V → V → Prop) (v : V) : Component E :=
  Quotient.mk (sccSetoid E) v

def Condensation (E : V → V → Prop) (C D : Component E) : Prop :=
  C ≠ D ∧ ∃ a b, componentOf E a = C ∧ componentOf E b = D ∧ E a b

abbrev SourceComponent (E : V → V → Prop) := {C : Component E // Source (Condensation E) C}

abbrev HeaderElection (E : V → V → Prop) :=
  ∀ C : SourceComponent E, {v : V // componentOf E v = C.val}

def electionRelation (E : V → V → Prop) (election : HeaderElection E) : Option V → Option V → Prop
  | none, none => False
  | none, some v => ∃ C : SourceComponent E, (election C).val = v
  | some _, none => False
  | some a, some b => E a b

def EveryElectionReducible (E : V → V → Prop) : Prop :=
  ∀ election : HeaderElection E, T1T2Collapse (electionRelation E election) none

def SomeElectionReducible (E : V → V → Prop) : Prop :=
  ∃ election : HeaderElection E, T1T2Collapse (electionRelation E election) none

def ElectionModeValid (mode : ElectionMode) (E : V → V → Prop) : Prop :=
  match mode with
  | .some => SomeElectionReducible E
  | .every => EveryElectionReducible E

end

section
variable {V W : Type}
abbrev ElectionModeOriginalUnlabeledGraphs (mode : ElectionMode) (V : Type) :=
  Quotient (graphFamilyPlainSetoid (fun E : V→V→Prop => Loopless E ∧ ElectionModeValid mode E))

end

section
universe u w
variable {V : Type u} {W : Type w}
def ElectionGraph (mode : ElectionMode) (V : Type u) :=
  {E : V → V → Prop // Loopless E ∧ ElectionModeValid mode E}

end

section
universe u
variable {V : Type u}
abbrev FixedElectionGraph (mode : ElectionMode) (permutation : LabelIso V V) :=
  {graph : ElectionGraph mode V // electionRelationFixed permutation graph.val}

end

section
variable {V W : Type}
abbrev ElectionModeOriginalUnlabeledLoopedGraphs (mode : ElectionMode) (V : Type) :=
  Quotient (graphFamilyPlainSetoid ((ElectionModeValid mode) : (V→V→Prop)→Prop))

end

section
universe u w
variable {V : Type u} {W : Type w}
theorem same_permutation_orbit_refl (permutation : LabelIso V V) (a : V) :
    SamePermutationOrbit permutation a a := by sorry

theorem same_permutation_orbit_symm {permutation : LabelIso V V} {a b : V}
    (same : SamePermutationOrbit permutation a b) : SamePermutationOrbit permutation b a := by sorry

theorem same_permutation_orbit_trans {permutation : LabelIso V V} {a b c : V}
    (first : SamePermutationOrbit permutation a b)
    (second : SamePermutationOrbit permutation b c) : SamePermutationOrbit permutation a c := by sorry

def permutationOrbitSetoid (permutation : LabelIso V V) : Setoid V where
  r := SamePermutationOrbit permutation
  iseqv := ⟨same_permutation_orbit_refl permutation,
    same_permutation_orbit_symm, same_permutation_orbit_trans⟩

def PermutationOrbit (permutation : LabelIso V V) := Quotient (permutationOrbitSetoid permutation)

def permutationOrbitOf (permutation : LabelIso V V) (v : V) : PermutationOrbit permutation :=
  Quotient.mk (permutationOrbitSetoid permutation) v

end

section
universe u w
variable {A : Type u} {B : Type w}
noncomputable def uniqueList (xs : List A) : List A := by
  classical
  exact xs.foldr (fun a tail => if a ∈ tail then tail else a :: tail) []

theorem mem_uniqueList {a : A} {xs : List A} : a ∈ uniqueList xs ↔ a ∈ xs := by sorry

end

section
universe u
variable {V : Type u}
noncomputable def subtypeVertices (S : V → Prop) (vertices : List V) :
    List {v : V // S v} := by
  classical
  exact vertices.filterMap (fun v => if h : S v then some ⟨v, h⟩ else none)

theorem subtypeVertices_complete {S : V → Prop} (vertices : List V)
    (cover : ∀ v, S v → v ∈ vertices) :
    ∀ w : {v : V // S v}, w ∈ subtypeVertices S vertices := by sorry

theorem nat_member_le_list_sum {n : Nat} {values : List Nat} (member : n ∈ values) : n ≤ values.sum := by sorry

end

section

def standaloneUnlabeledWordProfile (word : List Nat)
    (positive : ∀ length, length ∈ word → 0 < length) : NumericCycleProfile where
  bound := word.sum
  multiplicity := word.count
  zero := List.count_eq_zero_of_not_mem (fun present => Nat.lt_irrefl 0 (positive 0 present))
  outside _length beyond := List.count_eq_zero_of_not_mem
    (fun present => Nat.not_le_of_gt beyond (nat_member_le_list_sum present))

end

section
universe u w
variable {A : Type u} {B : A → Type w}
theorem listSigma_nodup {xs : List A} {values : ∀ a, List (B a)}
    (nodup : xs.Nodup) (rows : ∀ a, (values a).Nodup) : (listSigma xs values).Nodup := by sorry

theorem mem_listSigma {xs : List A} {values : ∀ a, List (B a)} {a : A} {b : B a} :
    Sigma.mk a b ∈ listSigma xs values ↔ a ∈ xs ∧ b ∈ values a := by sorry

def sigmaListing (first : FiniteListing A) (second : ∀ a, FiniteListing (B a)) :
    FiniteListing (Sigma B) where
  elements := listSigma first.elements (fun a => (second a).elements)
  nodup := listSigma_nodup first.nodup (fun a => (second a).nodup)
  complete := fun value => mem_listSigma.mpr
    ⟨first.complete value.fst, (second value.fst).complete value.snd⟩

end

section
variable {V : Type}
def unrestrictedCycleProfileWord (profile : NumericCycleProfile) : List Nat :=
  ((sigmaListing (finListing (profile.bound + 1))
    (fun length => finListing (profile.multiplicity length.val))).elements.map
      (numericCycleProfileIndexLength profile))

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
section

theorem gamma_label_iso_finite (V : Type) [Finite V] : Finite (LabelIso V V) := by sorry

end

attribute [local instance] gamma_label_iso_finite

section
universe u v
def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

end

section

abbrev GammaFixedGraph {V : Type} (action : LabelIso V V) :=
  {graph : SomewhereStrongGraph V // PermutationInvariant action graph.val.val}


def electionStrongPhysical {V : Type} (mode : ElectionMode) (action : LabelIso V V) : Nat :=
  ElectionMode.casesOn (motive := fun _ => Nat) mode
    (Nat.card (GammaFixedGraph action))
    (Nat.card {graph : RootSubsetGraph V (fun _ => True) // PermutationInvariant action graph.val})


def electionValidPrimitive (mode : ElectionMode) (word : List Nat) : Int :=
  if positive : ∀ d ∈ word, 0 < d then
    (electionStrongPhysical mode
      (numericCycleProfilePermutation (standaloneUnlabeledWordProfile word positive)) : Int)
  else 0


def electionOrdinaryPrimitive (period : Nat) (word : List Nat) : Int :=
  if positive : ∀ d ∈ word, 0 < d then
    ((period^(word.length-1) * Nat.card (PointedEquivariantRegion
      (numericCycleProfilePermutation (standaloneUnlabeledWordProfile word positive)))) : Nat)
  else 0


abbrev KeyObservation := List Nat → Int

abbrev ElectionStock := List Nat → KeyObservation → Int


def electionSourceStep (ordinary : Nat → List Nat → Int) (valid : List Nat → Int)
    (children : ElectionStock) (word : List Nat) (observe : KeyObservation) : Int :=
  if word = [] then -observe [] else
    let largest := word.getLast?.getD 0
    let previous := standaloneUnlabeledMsSub word [largest];
    -((List.range' 1 largest).map (fun period => if largest % period = 0 then
      ((standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord period previous)).map (fun selected =>
        let gamma := standaloneUnlabeledGamma period largest selected
        let unmarked := ordinary period gamma
        let marked := (period^(gamma.length-1) : Nat)*valid gamma-unmarked
        (standaloneUnlabeledMsChoice previous selected : Int) *
          (unmarked * children (standaloneUnlabeledMsSub previous selected)
            (fun child => observe (sortedMassList (child++[period]))) +
          marked * children (standaloneUnlabeledMsSub previous selected) observe))).sum else 0)).sum


def electionSourceFunctional (ordinary : Nat → List Nat → Int) (valid : List Nat → Int)
    (word : List Nat) (observe : KeyObservation) : Int :=
  electionSourceStep ordinary valid
    (fun child observation => if smaller : child.sum < word.sum then
      electionSourceFunctional ordinary valid child observation else 0) word observe
termination_by word.sum


def electionAssemblyStep (blocks children : ElectionStock) (word : List Nat)
    (observe : KeyObservation) : Int :=
  if word = [] then observe [] else
    ((standaloneUnlabeledMsSubs word).map (fun selected => if selected = [] then 0 else
      (standaloneUnlabeledMsChoice word selected : Int) *
        blocks selected (fun left => children (standaloneUnlabeledMsSub word selected) (fun right =>
          (2^unrestrictedCycleCross selected right : Nat) * observe (sortedMassList (left++right)))))).sum


def electionAssemblyFunctional (ordinary : Nat → List Nat → Int) (valid : List Nat → Int)
    (word : List Nat) (observe : KeyObservation) : Int :=
  electionAssemblyStep (electionSourceFunctional ordinary valid)
    (fun child observation => if smaller : child.sum < word.sum then
      electionAssemblyFunctional ordinary valid child observation else 0) word observe
termination_by word.sum


def electionFixedFunctional (ordinary : Nat → List Nat → Int) (valid : List Nat → Int)
    (word : List Nat) : Int := electionAssemblyFunctional ordinary valid word (fun _ => 1)

def electionPhysicalFixed (mode : ElectionMode) (word : List Nat) : Int :=
  electionFixedFunctional electionOrdinaryPrimitive (electionValidPrimitive mode) word


theorem cycle_partition_finite (n : Nat) : Finite (CyclePartition n) := by sorry

end

attribute [local instance] cycle_partition_finite

section

def electionFunctionalNumerator (mode : ElectionMode) (loops : Bool) (n : Nat) : Int :=
  populationSum (fun partition : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n partition
    ((arithmeticCycleClassWeight profile *
      2^(if loops then (unrestrictedCycleProfileWord profile).length else 0) : Nat) : Int) *
      electionPhysicalFixed mode (unrestrictedCycleProfileWord profile))


def electionPhysicalOrbitNumber (mode : ElectionMode) (loops : Bool) (n : Nat) : Nat :=
  if loops then Nat.card (ElectionModeOriginalUnlabeledLoopedGraphs mode (Fin n))
  else Nat.card (ElectionModeOriginalUnlabeledGraphs mode (Fin n))


def gammaPeriod {V : Type} (action : LabelIso V V) (orbit : PermutationOrbit action) : Nat :=
  Nat.card {v : V // permutationOrbitOf action v = orbit}


def orbitMultiplicity {V : Type} (action : LabelIso V V) (d : Nat) : Nat :=
  Nat.card {orbit : PermutationOrbit action // gammaPeriod action orbit = d}

theorem orbit_multiplicity_zero {V : Type} [Finite V] (action : LabelIso V V) :
    orbitMultiplicity action 0 = 0 := by sorry

theorem orbit_multiplicity_outside {V : Type} [Finite V] (action : LabelIso V V)
    (d : Nat) (above : Nat.card V < d) : orbitMultiplicity action d = 0 := by sorry

def orbitProfile {V : Type} [Finite V] (action : LabelIso V V) : NumericCycleProfile where
  bound := Nat.card V
  multiplicity := orbitMultiplicity action
  zero := orbit_multiplicity_zero action
  outside := orbit_multiplicity_outside action

structure CompactElectionSpecification : Prop where
  fixed : ∀ (V : Type) [Finite V] (action : LabelIso V V) (mode : ElectionMode),
    electionPhysicalFixed mode (unrestrictedCycleProfileWord (orbitProfile action)) =
      (Nat.card (FixedElectionGraph mode action) : Int)
  burnside : ∀ n mode, populationSum (fun action : LabelIso (Fin n) (Fin n) =>
    electionPhysicalFixed mode (unrestrictedCycleProfileWord (orbitProfile action))) =
      ((Nat.card (ElectionModeOriginalUnlabeledGraphs mode (Fin n)) * n.factorial : Nat) : Int)
  classes : ∀ n mode loops, electionFunctionalNumerator mode loops n =
    ((electionPhysicalOrbitNumber mode loops n * n.factorial : Nat) : Int)

theorem compact_election_package : CompactElectionSpecification := by sorry

def cRootedPopulation {V : Type} (action : LabelIso V V) : Nat :=
  Nat.card {graph : RootSubsetGraph (Option V) (fun _ => True) //
    PermutationInvariant (protectedOptionLabels action) graph.val}


abbrev CycleFunctional := (List Nat → Rat) → Rat

structure CycleFunctionalOperands where
  tree : CycleFunctional
  forest : CycleFunctional
  cone : CycleFunctional
  child : CycleFunctional
  marked : CycleFunctional
  product : CycleFunctional
  phi : CycleFunctional
  block : CycleFunctional
  rooted : CycleFunctional

def cMul (bound : Nat) (left right : CycleFunctional) : CycleFunctional :=
  fun observe => left (fun p => right (fun q =>
    if p.sum + q.sum ≤ bound then observe (sortedMassList (p ++ q)) else 0))

def cOne : CycleFunctional := fun observe => observe []

def cAdams (bound period : Nat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => stock (fun word => if word.sum * period ≤ bound
    then observe (word.map (fun d => d*period)) else 0)

def cPrefix (bound : Nat) (stock : CycleFunctional) (word : List Nat) : CycleFunctional :=
  word.foldl (fun accumulator period => cMul bound accumulator (cAdams bound period stock)) cOne

def cCompose (bound : Nat) (outer inner : CycleFunctional) : CycleFunctional :=
  fun observe => outer (fun word => cPrefix bound inner word observe)

def cScale (bound : Nat) (scalar : Rat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => scalar * stock (fun word => if word.sum ≤ bound then observe word else 0)

def cAdd (bound : Nat) (stocks : List CycleFunctional) : CycleFunctional :=
  fun observe => (stocks.map (fun stock => stock (fun word =>
    if word.sum ≤ bound then observe word else 0))).sum

def cX : CycleFunctional := fun observe => observe [1]

def cPower (bound : Nat) (stock : CycleFunctional) (k : Nat) : CycleFunctional :=
  Nat.rec cOne (fun _ previous => cMul bound previous stock) k

def cExp (bound : Nat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => ((List.range (bound+1)).map (fun k =>
    mkRat 1 k.factorial * cPower bound stock k observe)).sum

def cZero : CycleFunctional := fun _ => 0

def cSetExponent (bound : Nat) (stock : CycleFunctional) (k : Nat) : CycleFunctional :=
  Nat.rec cZero (fun index previous => cAdd bound [previous,
    cScale bound (mkRat 1 (index+1)) (cAdams bound (index+1) stock)]) k

def cSet (bound : Nat) (stock : CycleFunctional) : CycleFunctional :=
  cExp bound (cSetExponent bound stock bound)

def CycleFunctionalEquations (bound : Nat) (o : CycleFunctionalOperands) : Prop :=
  o.forest = cSet bound o.tree ∧
  o.cone = cMul bound cX (cAdd bound [cScale bound 2 o.forest, cScale bound (-1) cOne]) ∧
  o.child = cAdd bound [cScale bound 2 o.forest, cScale bound (-1) cOne, cScale bound (-1) o.tree] ∧
  o.tree = cMul bound o.cone o.child ∧
  o.marked = cAdd bound [o.cone,
    cScale bound 2 (cMul bound (cMul bound (cMul bound cX o.marked) o.child) o.forest)] ∧
  o.phi = cAdd bound [o.forest, cMul bound (cMul bound o.marked o.child) o.forest] ∧
  o.block = cMul bound cX (cCompose bound o.phi o.block) ∧
  o.rooted = cCompose bound o.forest o.block


def cTreeStep (bound : Nat) (tree : CycleFunctional) : CycleFunctional :=
  let forest := cSet bound tree
  let cone := cMul bound cX (cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne])
  let child := cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne, cScale bound (-1) tree]
  cMul bound cone child

def cIterate (step : CycleFunctional → CycleFunctional) (n : Nat) : CycleFunctional :=
  Nat.rec cZero (fun _ previous => step previous) n

def cOperands (bound : Nat) : CycleFunctionalOperands :=
  let tree := cIterate (cTreeStep bound) (bound+1)
  let forest := cSet bound tree
  let cone := cMul bound cX (cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne])
  let child := cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne, cScale bound (-1) tree]
  let marked := cIterate (fun m => cAdd bound [cone,
    cScale bound 2 (cMul bound (cMul bound (cMul bound cX m) child) forest)]) (bound+1)
  let product := cMul bound (cMul bound marked child) forest
  let phi := cAdd bound [forest, product]
  let block := cIterate (fun c => cMul bound cX (cCompose bound phi c)) (bound+1)
  ⟨tree, forest, cone, child, marked, product, phi, block, cCompose bound forest block⟩

def cRootedCoefficient (bound : Nat) (profile : NumericCycleProfile) : Rat :=
  (cOperands bound).rooted (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0)


structure CompactCycleSpecification : Prop where
  equations : ∀ bound, CycleFunctionalEquations bound (cOperands bound)
  normalization : ∀ (V : Type) [Finite V] (action : LabelIso V V) (profile : NumericCycleProfile),
    (orbitProfile action).multiplicity = profile.multiplicity → ∀ bound,
    cRootedCoefficient bound profile = if numericCycleProfileWeight profile ≤ bound
      then mkRat (cRootedPopulation action : Int) (numericCycleCentralizerFactor profile) else 0
  compatible : ∀ first last profile, numericCycleProfileWeight profile ≤ first →
    numericCycleProfileWeight profile ≤ last →
    cRootedCoefficient first profile = cRootedCoefficient last profile

theorem compact_cycle_package : CompactCycleSpecification := by sorry

instance gammaOrbitFinite {V : Type} [Finite V] (action : LabelIso V V) :
    Finite (PermutationOrbit action) := by sorry

end

end ReducibleFlow.Statement
