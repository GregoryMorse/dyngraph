module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Init.GrindInstances.Ring.Fin
public meta import Lean
import all Lean.Meta.Match.Match

@[expose] public section
noncomputable section
attribute [local instance 10] Classical.propDecidable

universe u v w z

namespace ReducibleFlow.Formal
open Classical
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat

inductive Reach {V : Type u}
    (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

abbrev PartitionBlock {V : Type u} (partition : Setoid V) (block : Quotient partition) :=
  {v : V // Quotient.mk partition v = block}

def Loopless {V : Type u} (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

def dropLoop {V : Type u} (E : V → V → Prop) (x a b : V) : Prop :=
  E a b ∧ ¬ (a = x ∧ b = x)

abbrev Survivors {V : Type u} (v : V) := {x : V // x ≠ v}

def AtLeastTwoPredecessors {V : Type u} (E : V → V → Prop) (v : V) : Prop :=
  ∃ p q, E p v ∧ E q v ∧ p ≠ q

def inducedRelation {V : Type u} (E : V → V → Prop) (S : V → Prop) (a b : {v : V // S v}) : Prop := E a.val b.val

inductive ElectionMode where
  | some
  | every

def Source {V : Type u} (E : V → V → Prop) (root : V) : Prop := ∀ v, ¬ E v root

structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

def AnchoredBlock (V : Type u) (h a : V) :=
  {selected : V → Prop // ¬ selected h ∧ selected a}

def uniqueMassValues : List Nat → List Nat
  | [] => []
  | w :: weights => if w ∈ uniqueMassValues weights then uniqueMassValues weights else w :: uniqueMassValues weights

noncomputable def uniqueList {A : Type u} (xs : List A) : List A := by
  classical
  exact xs.foldr (fun a tail => if a ∈ tail then tail else a :: tail) []

structure LabelIso (V : Type u) (W : Type w) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w

noncomputable def subtypeVertices {V : Type u} (S : V → Prop) (vertices : List V) :
    List {v : V // S v} := by
  classical
  exact vertices.filterMap (fun v => if h : S v then some ⟨v, h⟩ else none)

abbrev RootComplement {V : Type u} (a : V) := {v : V // v ≠ a}

def electionT2EqSourceBlockPayloadLoop (rootPeriod : Nat) : List (Nat×List Nat)→ List Nat→ List Nat
  | [],payload => payload
  | node::rest,payload => electionT2EqSourceBlockPayloadLoop rootPeriod rest
      (payload++node.snd.map (fun gamma => (node.fst/rootPeriod)*gamma))

def discretePartition (V : Type u) : Setoid V where
  r := Eq
  iseqv := ⟨Eq.refl, Eq.symm, Eq.trans⟩

abbrev CyclicAtlasVertex {I : Type u} (sizes : I → Nat) := Sigma (fun i => Fin (sizes i))

structure NumericCycleProfile where
  bound : Nat
  multiplicity : Nat → Nat
  zero : multiplicity 0 = 0
  outside : ∀ length, bound < length → multiplicity length = 0

def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n

def listSigma {A : Type u} {B : A → Type w}
    (xs : List A) (values : ∀ a, List (B a)) : List (Sigma B) :=
  xs.flatMap (fun a => (values a).map (fun b => ⟨a, b⟩))

def Binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => Binomial n k + Binomial n (k + 1)

def standaloneUnlabeledCounterSubsets : List (Nat × Nat) → List (List Nat)
  | [] => [[]]
  | (length, available) :: rows =>
      (standaloneUnlabeledCounterSubsets rows).flatMap (fun rest =>
        (List.finRange (available + 1)).map (fun selected =>
          List.replicate selected.val length ++ rest))

def uniqueTermKeys {K : Type u}
    [DecidableEq K] : List K → List K
  | [] => []
  | key :: keys => if key ∈ uniqueTermKeys keys then uniqueTermKeys keys else key :: uniqueTermKeys keys

structure GraphIso {V : Type u} {W : Type w}
    (E : V → V → Prop) (F : W → W → Prop) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w
  edge_iff : ∀ a b, E a b ↔ F (forward a) (forward b)

abbrev OrdinaryTwoMark {V : Type u} (a b : V) := {v : V // v ≠ a ∧ v ≠ b}

abbrev ElectionT2EqOrbitWord := List (Nat × List Nat)

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

theorem nat_member_le_list_sum {n : Nat} {values : List Nat} (member : n ∈ values) : n ≤ values.sum := by sorry

def Strong {V : Type u} (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def Flow {V : Type u} (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v

def Acyclic {V : Type u} (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

noncomputable def mergeMap {V : Type u} (u v : V) (different : u ≠ v) : V → Survivors v := by
  classical
  exact fun x => if h : x = v then ⟨u, different⟩ else ⟨x, h⟩

def SameSCC {V : Type u} (E : V → V → Prop) (a b : V) : Prop :=
  Reach E a b ∧ Reach E b a

abbrev SimpleCoreFamily {V : Type u} (Q : (V → V → Prop) → Prop) :=
  {E : V → V → Prop // Loopless E ∧ Q E}

def PermutationStep {V : Type u} (permutation : LabelIso V V) (a b : V) : Prop :=
  b = permutation.forward a ∨ a = permutation.forward b

abbrev ElectionT2PhysicalRootRetainedChoice (N : Type) :=
  Sigma (fun root : N => RootComplement root→ Prop)

def PermutationInvariant {V : Type u} (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b, E a b ↔ E (permutation.forward a) (permutation.forward b)

def LabelIso.product {V : Type u} {W : Type w}
    (first : LabelIso V V) (second : LabelIso W W) : LabelIso (V × W) (V × W) where
  forward := fun v => (first.forward v.fst, second.forward v.snd)
  backward := fun v => (first.backward v.fst, second.backward v.snd)
  left_inverse := fun v => Prod.ext (first.left_inverse v.fst) (second.left_inverse v.snd)
  right_inverse := fun v => Prod.ext (first.right_inverse v.fst) (second.right_inverse v.snd)

def cyclicAtlasOrigin {I : Type u}
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (i : I) : CyclicAtlasVertex sizes :=
  ⟨i, ⟨0, positive i⟩⟩

def cyclicPermutation (size : Nat) (positive : 0 < size) : LabelIso (Fin size) (Fin size) := by
  letI : NeZero size := ⟨Nat.ne_of_gt positive⟩
  exact {
    forward := fun v => v + 1
    backward := fun v => v - 1
    left_inverse := fun v => by grind
    right_inverse := fun v => by grind }

abbrev NumericCycleProfileIndex (profile : NumericCycleProfile) :=
  Sigma (fun length : Fin (profile.bound + 1) => Fin (profile.multiplicity length.val))

def electionRelationFixed {V : Type u} (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b,E a b ↔ E (permutation.forward a) (permutation.forward b)

def PermutationFixedPoint {V : Type u} (permutation : LabelIso V V) := {v : V // permutation.forward v = v}

abbrev ProtectedLocalRoot {V : Type u} (partition : Setoid V) (a b : V) (block : Quotient partition)
    (allowed : PartitionBlock partition block → Prop) :=
  {v : PartitionBlock partition block // allowed v ∧
    (block = Quotient.mk partition a → v.val = a) ∧
    (block = Quotient.mk partition b → v.val = b)}

def graphFamilyPlainSetoid :
  {V : Type u} → (family : (V → V → Prop) → Prop) → Setoid { edges : V → V → Prop // family edges } :=
  fun {V : Type u} (family : (V → V → Prop) → Prop) =>
    {
      r := fun (first second : { edges : V → V → Prop // family edges }) =>
        Nonempty (GraphIso first.val second.val),
      iseqv := sorry }

theorem mem_uniqueList {A : Type u} {a : A} {xs : List A} : a ∈ uniqueList xs ↔ a ∈ xs := by sorry

theorem uniqueList_nodup {A : Type u} (xs : List A) : (uniqueList xs).Nodup := by sorry

def standaloneUnlabeledWordProfile (word : List Nat)
    (positive : ∀ length, length ∈ word → 0 < length) : NumericCycleProfile where
  bound := word.sum
  multiplicity := word.count
  zero := List.count_eq_zero_of_not_mem (fun present => Nat.lt_irrefl 0 (positive 0 present))
  outside _length beyond := List.count_eq_zero_of_not_mem
    (fun present => Nat.not_le_of_gt beyond (nat_member_le_list_sum present))

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

def sigmaListing : {A : Type u} →
    {B : A → Type w} → FiniteListing A → ((a : A) → FiniteListing (B a)) → FiniteListing (Sigma B) :=
  fun {A : Type u} {B : A → Type w} (first : FiniteListing A)
      (second : (a : A) → FiniteListing (B a)) =>
    { elements := listSigma first.1 fun (a : A) => (second a).1, nodup := sorry, complete := sorry }

theorem subtypeVertices_complete {V : Type u} {S : V → Prop} (vertices : List V)
    (cover : ∀ v, S v → v ∈ vertices) :
    ∀ w : {v : V // S v}, w ∈ subtypeVertices S vertices := by sorry

def contractRelation {V : Type u} (E : V → V → Prop) (u v : V) (different : u ≠ v)
    (a b : Survivors v) : Prop :=
  ∃ x y, E x y ∧ mergeMap u v different x = a ∧ mergeMap u v different y = b

def StrongSimpleGraph (V : Type u) := {E : V → V → Prop // Strong E ∧ Loopless E}

def SamePermutationOrbit {V : Type u} (permutation : LabelIso V V) (a b : V) : Prop :=
  Reach (PermutationStep permutation) a b

def cyclicAtlasPermutation {I : Type u} (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :
    LabelIso (CyclicAtlasVertex sizes) (CyclicAtlasVertex sizes) where
  forward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).forward v.snd⟩
  backward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).backward v.snd⟩
  left_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).left_inverse j)
  right_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).right_inverse j)

def numericCycleProfileIndexLength (profile : NumericCycleProfile) : NumericCycleProfileIndex profile → Nat :=
  fun index => index.fst.val

noncomputable def listingFromCover {A : Type u}
    (xs : List A) (complete : ∀ a, a ∈ xs) : FiniteListing A :=
  ⟨uniqueList xs, uniqueList_nodup xs, fun a => mem_uniqueList.mpr (complete a)⟩

def sccSetoid : {V : Type u} → (V → V → Prop) → Setoid V :=
  fun {V : Type u} (E : V → V → Prop) => { r := SameSCC E, iseqv := sorry }

def cyclePartitionWeight (size : Nat) (multiplicity : Nat → Nat) : Nat :=
  ((finListing (size + 1)).elements.map (fun length => length.val * multiplicity length.val)).sum

noncomputable def cyclicAtlasVertexListing {I : Type z}
    (cycles : FiniteListing I) (sizes : I → Nat) :
    FiniteListing (CyclicAtlasVertex sizes) := sigmaListing cycles (fun i => finListing (sizes i))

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

abbrev NumericCycleProfileVertex (profile : NumericCycleProfile) :=
  CyclicAtlasVertex (numericCycleProfileIndexLength profile)

noncomputable def quotientListing {A : Type u} (listing : FiniteListing A) (setoid : Setoid A) :
    FiniteListing (Quotient setoid) :=
  listingFromCover (listing.elements.map (Quotient.mk setoid)) (by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h a => exact List.mem_map.mpr ⟨a, listing.complete a, rfl⟩)

noncomputable def subtypeListing {A : Type u} (listing : FiniteListing A) (P : A → Prop) :
    FiniteListing {a // P a} :=
  listingFromCover (subtypeVertices P listing.elements)
    (subtypeVertices_complete listing.elements (fun a _ => listing.complete a))

def Component {V : Type u} (E : V → V → Prop) := Quotient (sccSetoid E)

def permutationOrbitSetoid : {V : Type u} → LabelIso V V → Setoid V :=
  fun {V : Type u} (permutation : LabelIso V V) =>
    { r := SamePermutationOrbit permutation, iseqv := sorry }

abbrev CyclePartition (size : Nat) :=
  {multiplicity : Nat → Nat //
    multiplicity 0 = 0 ∧
      (∀ length, size < length → multiplicity length = 0) ∧
        cyclePartitionWeight size multiplicity = size}

theorem numeric_cycle_profile_index_positive (profile : NumericCycleProfile) (index : NumericCycleProfileIndex profile) :
    0 < numericCycleProfileIndexLength profile index := by sorry

theorem cyclic_atlas_orbit_iff_index {I : Type u} (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (a b : CyclicAtlasVertex sizes) :
    SamePermutationOrbit (cyclicAtlasPermutation sizes positive) a b ↔ a.fst = b.fst := by sorry

def SomewhereStrongGraph (V : Type u) :=
  {graph : StrongSimpleGraph V // ∃ h, T1T2Collapse graph.val h}

structure TwoRootTerminal {V : Type u}
    (E : V → V → Prop) (a b : V) : Prop where
  distinct : a ≠ b
  loopless : Loopless E
  strong : Strong E
  atFirst : T1T2Collapse E a
  atSecond : T1T2Collapse E b
  ordinary : ∀ v, v ≠ a → v ≠ b → AtLeastTwoPredecessors E v

def RootSubsetGraph (V : Type u) (selected : V → Prop) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ ∀ h, selected h → T1T2Collapse E h}

def StrongRootedGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ T1T2Collapse E h}

def TwoHeaderStrongGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // Loopless E ∧ Strong E ∧ T1T2Collapse E a ∧ T1T2Collapse E b}

noncomputable def remainingCycleListing {I : Type u} (cycles : FiniteListing I) (anchor : I) :
    FiniteListing (RootComplement anchor) := subtypeListing cycles (fun i => i ≠ anchor)

noncomputable def partitionBlockListing {V : Type u}
    (vertices : FiniteListing V) (partition : Setoid V)
    (block : Quotient partition) : FiniteListing (PartitionBlock partition block) :=
  subtypeListing vertices _

noncomputable def ordinaryTwoMarkListing {V : Type u} (vertices : FiniteListing V) (a b : V) :
    FiniteListing (OrdinaryTwoMark a b) := subtypeListing vertices _

def componentOf {V : Type u} (E : V → V → Prop) (v : V) : Component E :=
  Quotient.mk (sccSetoid E) v

def PermutationOrbit {V : Type u} (permutation : LabelIso V V) := Quotient (permutationOrbitSetoid permutation)

def cyclePartitionNumericProfile (size : Nat) (partition : CyclePartition size) : NumericCycleProfile where
  bound := size
  multiplicity := partition.val
  zero := partition.property.1
  outside := partition.property.2.1

def numericCycleProfilePermutation (profile : NumericCycleProfile) :
    LabelIso (NumericCycleProfileVertex profile) (NumericCycleProfileVertex profile) :=
  cyclicAtlasPermutation (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)

abbrev TwoRootTerminalGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // TwoRootTerminal E a b}

def EquivariantStrongRootedGraph {V : Type u} (permutation : LabelIso V V) (h : V) :=
  {graph : StrongRootedGraph V h // PermutationInvariant permutation graph.val}

def componentRelation {V : Type u} (E : V → V → Prop) (C : Component E) := inducedRelation E (fun v => componentOf E v = C)

def Condensation {V : Type u} (E : V → V → Prop) (C D : Component E) : Prop :=
  C ≠ D ∧ ∃ a b, componentOf E a = C ∧ componentOf E b = D ∧ E a b

noncomputable def permutationOrbitListing {V : Type u}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (PermutationOrbit permutation) := quotientListing vertices (permutationOrbitSetoid permutation)

def permutationOrbitOf {V : Type u}
    (permutation : LabelIso V V) (v : V) : PermutationOrbit permutation :=
  Quotient.mk (permutationOrbitSetoid permutation) v

def PointedEquivariantRegion {V : Type u} (permutation : LabelIso V V) :=
  Sigma (fun h : PermutationFixedPoint permutation => EquivariantStrongRootedGraph permutation h.val)

abbrev SourceComponent {V : Type u} (E : V → V → Prop) := {C : Component E // Source (Condensation E) C}

theorem permutation_orbit_representative_exists {V : Type u}
    (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) :
    ∃ v, permutationOrbitOf permutation v = orbit := by sorry

def cyclicAtlasOrbitIndexLabels {I : Type z} (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :
    LabelIso (PermutationOrbit (cyclicAtlasPermutation sizes positive)) I where
  forward := Quotient.lift Sigma.fst (fun a b same => (cyclic_atlas_orbit_iff_index sizes positive a b).mp same)
  backward := fun i => permutationOrbitOf (cyclicAtlasPermutation sizes positive) (cyclicAtlasOrigin sizes positive i)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h v => exact Quotient.sound ((cyclic_atlas_orbit_iff_index sizes positive _ v).mpr rfl)
  right_inverse := fun _ => rfl

abbrev HeaderElection {V : Type u} (E : V → V → Prop) :=
  ∀ C : SourceComponent E, {v : V // componentOf E v = C.val}

noncomputable def permutationOrbitRepresentative {V : Type u}
    (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) : V :=
  Classical.choose (permutation_orbit_representative_exists permutation orbit)

def electionRelation {V : Type u}
    (E : V → V → Prop) (election : HeaderElection E) : Option V → Option V → Prop
  | none, none => False
  | none, some v => ∃ C : SourceComponent E, (election C).val = v
  | some _, none => False
  | some a, some b => E a b

def EveryElectionReducible {V : Type u} (E : V → V → Prop) : Prop :=
  ∀ election : HeaderElection E, T1T2Collapse (electionRelation E election) none

def SomeElectionReducible {V : Type u} (E : V → V → Prop) : Prop :=
  ∃ election : HeaderElection E, T1T2Collapse (electionRelation E election) none

def ElectionModeValid {V : Type u} (mode : ElectionMode) (E : V → V → Prop) : Prop :=
  match mode with
  | .some => SomeElectionReducible E
  | .every => EveryElectionReducible E

def ElectionGraph (mode : ElectionMode) (V : Type u) :=
  {E : V → V → Prop // Loopless E ∧ ElectionModeValid mode E}

abbrev ElectionModeOriginalUnlabeledLoopedGraphs (mode : ElectionMode) (V : Type) :=
  Quotient (graphFamilyPlainSetoid ((ElectionModeValid mode) : (V→ V→ Prop)→ Prop))

abbrev ElectionModeOriginalUnlabeledGraphs (mode : ElectionMode) (V : Type) :=
  Quotient (graphFamilyPlainSetoid (fun E : V→ V→ Prop => Loopless E ∧ ElectionModeValid mode E))

abbrev FixedElectionGraph {V : Type u} (mode : ElectionMode) (permutation : LabelIso V V) :=
  {graph : ElectionGraph mode V // electionRelationFixed permutation graph.val}

end ReducibleFlow.Formal

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators

abbrev GammaNode := Nat × List Nat

def populationProduct {A : Type u} [Finite A] {R : Type v} [CommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∏ a, weight a

def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

instance finitePartitions {V : Type u} [Finite.{u + 1} V]
    : Finite (Setoid V) := by sorry

abbrev GammaChoice (V : Type) := (root : V) × ({v : V // v ≠ root} → Prop)

abbrev KeyObservation := List Nat → Int

def ordinaryListing (V : Type u) [Finite V] : FiniteListing V := by
  classical
  letI := Fintype.ofFinite V
  exact ⟨Finset.univ.toList,Finset.nodup_toList _,by intro v; simp⟩

instance finiteFanBlocks {V : Type u} [Finite.{u + 1} V] (a b : V) : Finite (AnchoredBlock V a b) := by sorry

abbrev ElectionStock := List Nat → KeyObservation → Int

abbrev GammaEarlier (word : List GammaNode) :=
  (next : List GammaNode) → next.length < word.length → Int

instance finitePartitionBlock {V : Type u} [Finite.{u + 1} V]
    (partition : Setoid V) (block : Quotient partition) :
    Finite (PartitionBlock partition block) := by sorry

abbrev GammaTree (V : Type) (root : V) (allowed : V → Prop) :=
  {parent : V → V // parent root = root ∧
    Acyclic (fun a b => b ≠ root ∧ a = parent b) ∧
    Flow (fun a b => b ≠ root ∧ a = parent b) root ∧
    ∀ child, child ≠ root → allowed (parent child)}

def strong (n : Nat) : Nat := Nat.card (StrongSimpleGraph (Fin n))

theorem cycle_partition_finite (n : Nat) : Finite (CyclePartition n) := by sorry

abbrev GammaFixedGraph {V : Type} (action : LabelIso V V) :=
  {graph : SomewhereStrongGraph V // PermutationInvariant action graph.val.val}

instance gammaOrbitFinite {V : Type} [Finite V] (action : LabelIso V V) :
    Finite (PermutationOrbit action) := by sorry

instance finiteSomewhereGraphs {V : Type u} [Finite.{u + 1} V]
    : Finite (SomewhereStrongGraph V) := by sorry

instance finiteTwoRootGraphs {V : Type u} [Finite.{u + 1} V]
    (a b : V) : Finite (TwoHeaderStrongGraph V a b) := by sorry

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

def election (mode : ElectionMode) (n : Nat) : Nat :=
  Nat.card (SimpleCoreFamily (V := Fin n) (ElectionModeValid mode))

attribute [local instance] cycle_partition_finite

instance finiteTerminalGraphs {V : Type u} [Finite V] (a b : V) :
    Finite {E : V → V → Prop // TwoRootTerminal E a b} := by infer_instance

end ReducibleFlow.Statement

@[expose] public section
noncomputable section
attribute [local instance 10] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal Classical
open scoped BigOperators
attribute [local instance] cycle_partition_finite finiteTerminalGraphs
run_elab Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState env {}

structure PublicationArithmeticData1 where
  ComponentEntryAt {V : Type} (E : V → V → Prop) (C : Component E) (h : {v : V // componentOf E v = C}) : {value : Prop //
    value = (∀ a b, E a b → componentOf E b = C → componentOf E a ≠ C → b = h.val)}
  ExactlyOnePredecessor {V : Type} (E : V → V → Prop) (v : V) : {value : Prop //
    value = (∃ p, E p v ∧ ∀ q, E q v → q = p)}
  ExactlyTwoPredecessors {V : Type} (E : V → V → Prop) (v : V) : {value : Prop //
    value = (∃ p q, E p v ∧ E q v ∧ p ≠ q ∧ ∀ r, E r v → r = p ∨ r = q)}
  electionAVBlockPhi (n : Nat) : {value : Nat //
    value = (((List.range n).map (fun index=>if Nat.gcd (index+1) n=1 then 1 else 0)).sum)}
  electionT2ActualExcludedWord {N : Type} (vertices : FiniteListing N) (excluded : N→ Prop) : {value : List N //
    value = (by
    classical
    exact vertices.elements.filter (fun v => decide (excluded v)))}
  electionT2ActualRetainedNonrootWord {N : Type} (vertices : FiniteListing N) (root : N) (excluded : N→ Prop) : {value : List N //
    value = (by
    classical
    exact vertices.elements.filter (fun v => decide (v≠root ∧ ¬excluded v)))}
  electionT2EqSourceTreeTupleNodes (root : Nat×List Nat) (retained excluded : List (Nat×List Nat)) : {value : Fin (retained.length+excluded.length+1)→ Nat×List Nat //
    value = (fun i => (root::(retained++excluded))[i.val]'(by
      have bound:=i.isLt
      simp only [List.length_cons,List.length_append]
      omega))}
  electionT2PhysicalChoiceRetainedWord {N : Type} (vertices : FiniteListing N) (nodes : N→ Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) : {value : List (Nat×List Nat) //
    value = (((subtypeListing (remainingCycleListing vertices data.fst) data.snd).elements.map (fun v => nodes v.val.val)))}
  expandMassHistogram {C : Type} (labels : List C) (mass : C → Nat) (counts : C → Nat) : {value : List Nat //
    value = (labels.flatMap (fun c => List.replicate (counts c) (mass c)))}
  numericCycleCentralizerFactor (profile : NumericCycleProfile) : {value : Nat //
    value = (((List.finRange (profile.bound + 1)).map
      (fun length => Factorial (profile.multiplicity length.val))).prod *
    ((List.finRange (profile.bound + 1)).map
      (fun length => length.val ^ profile.multiplicity length.val)).prod)}
  numericCycleProfileWeight (profile : NumericCycleProfile) : {value : Nat //
    value = (((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum)}
  sortedMassList (weights : List Nat) : {value : List Nat //
    value = (weights.mergeSort (fun a b => decide (a ≤ b)))}
  standaloneUnlabeledDivisibleWord (period : Nat) (word : List Nat) : {value : List Nat //
    value = (word.filter (fun length => decide (length % period = 0)))}
  standaloneUnlabeledMsChoice (word selected : List Nat) : {value : Nat //
    value = (((uniqueTermKeys selected).map (fun length =>
      Binomial (word.count length) (selected.count length))).prod)}
  unrestrictedCycleCross (left right : List Nat) : {value : Nat //
    value = ((left.map (fun a => (right.map (fun b => Nat.gcd a b)).sum)).sum)}
  unrestrictedCycleProfileWord (profile : NumericCycleProfile) : {value : List Nat //
    value = (((sigmaListing (finListing (profile.bound + 1))
      (fun length => finListing (profile.multiplicity length.val))).elements.map
        (numericCycleProfileIndexLength profile)))}
  GammaWordValid (word : List GammaNode) : {value : Prop //
    value = (∀ node ∈ word, 0 < node.fst ∧ node.snd ≠ [] ∧ ∀ d ∈ node.snd, 0 < d)}
  electionOrdinaryPrimitive (period : Nat) (word : List Nat) : {value : Int //
    value = (if positive : ∀ d ∈ word, 0 < d then
      ((period^(word.length-1) * Nat.card (PointedEquivariantRegion
        (numericCycleProfilePermutation (standaloneUnlabeledWordProfile word positive)))) : Nat)
    else 0)}

structure PublicationArithmeticData2 where
  arithmeticPrefix : PublicationArithmeticData1
  electionPhysicalOrbitNumber (mode : ElectionMode) (loops : Bool) (n : Nat) : {value : Nat //
    value = (if loops then Nat.card (ElectionModeOriginalUnlabeledLoopedGraphs mode (Fin n))
    else Nat.card (ElectionModeOriginalUnlabeledGraphs mode (Fin n)))}
  electionStrongPhysical {V : Type} (mode : ElectionMode) (action : LabelIso V V) : {value : Nat //
    value = (ElectionMode.casesOn (motive := fun _ => Nat) mode
      (Nat.card (GammaFixedGraph action))
      (Nat.card {graph : RootSubsetGraph V (fun _ => True) // PermutationInvariant action graph.val}))}
  everywhere (n : Nat) : {value : Nat //
    value = (Nat.card (RootSubsetGraph (Fin n) (fun _ => True)))}
  fanEndpoint {V : Type} [fieldInstance1 : Finite V] (root : V) (fallback : Nat) (observe : V → Nat) : {value : Nat //
    value = (if Nat.card {v : V // v≠root}=0 then fallback else
      (Nat.card {v : V // v≠root}-1).factorial *
        populationSum (fun v : {v : V // v≠root} => observe v.val))}
  gammaCrossingFactor {V : Type} (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat) (graph : GammaFixedGraph action) (orbit : PermutationOrbit (action.product action)) : {value : Nat //
    value = (let pair := permutationOrbitRepresentative (action.product action) orbit
    let first := permutationOrbitOf action pair.fst
    if pair.fst = pair.snd then 1 else if graph.val.val.val pair.fst pair.snd then
      2 ^ ((gamma first).map (fun d => Nat.gcd d
        (gammaPeriod (action.product action) orbit / gammaPeriod action first))).sum - 1
    else 1)}
  gammaExcluded {V : Type} (choice : GammaChoice V) (v : V) : {value : Prop //
    value = (∃ w : {v : V // v ≠ choice.fst}, w.val = v ∧ ¬ choice.snd w)}
  gammaParentWeight (parent : GammaNode) (childPeriod : Nat) : {value : Nat //
    value = (if childPeriod % parent.fst = 0 then
      parent.fst * (2 ^ (parent.snd.map (fun d => Nat.gcd d (childPeriod / parent.fst))).sum - 1)
    else 0)}
  headers {n : Nat} (E : Fin n → Fin n → Prop) : {value : Nat //
    value = (Nat.card {h : Fin n // T1T2Collapse E h})}
  massWeight {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (E : V → V → Prop) : {value : Nat //
    value = (populationProduct (fun v => capacity v ^ Nat.card {w : V // E v w}))}
  moment (n s : Nat) : {value : Nat //
    value = (Nat.card (RootSubsetGraph (Fin n) (fun h => h.val < s)))}
  partitionSign {V : Type} (partition : Setoid V) : {value : Int //
    value = (if Nat.card (Quotient partition)=Nat.card V then 0 else
      (-1 : Int)^(Nat.card V-Nat.card (Quotient partition)+1))}
  retainedMass {V : Type} [fieldInstance1 : Finite V] (weight : V → Nat) (allowed : V → Prop) : {value : Nat //
    value = (populationSum (fun v : {v : V // allowed v} => weight v.val))}
  somewhere (n : Nat) : {value : Nat //
    value = (Nat.card (SomewhereStrongGraph (Fin n)))}
  standardGammaDeterminant {V : Type} [fieldInstance1 : Finite V] (matrix : V → V → Int) : {value : Int //
    value = (by
    letI := Fintype.ofFinite V
    exact Matrix.det matrix)}
  strongRoot : {value : Nat → Nat //
    value = (fun
  | 0 => 0
    | n+1 => Nat.card (StrongRootedGraph (Fin (n+1)) ⟨0,Nat.zero_lt_succ n⟩))}
  twoHeaderMassCoordinates (first second : Nat) (weights : List Nat) : {value : Option (Option (Fin weights.length)) → Nat //
    value = (Option.rec first (fun rest => Option.rec second (fun i => weights[i.val]'i.isLt) rest))}
  NonSourceElectionRegions {V : Type} (E : V → V → Prop) : {value : Prop //
    value = (∀ C : Component E, ¬ Source (Condensation E) C →
      ∃ h : {v : V // componentOf E v = C}, (fun {V} E C h => (@arithmeticPrefix.ComponentEntryAt V E C h).val) E C h ∧ T1T2Collapse (componentRelation E C) h)}
  arithmeticCycleClassWeight (profile : NumericCycleProfile) : {value : Nat //
    value = (Factorial ((fun profile => (@arithmeticPrefix.numericCycleProfileWeight profile).val) profile) / (fun profile => (@arithmeticPrefix.numericCycleCentralizerFactor profile).val) profile)}

structure PublicationArithmeticData3 where
  arithmeticPrefix : PublicationArithmeticData2
  electionT2EqInitial (word : List Nat) : {value : ElectionT2EqOrbitWord //
    value = (((fun weights => (@arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) word).map (fun length => (length,[1])))}
  electionT2EqSourceBlockReturnedOrbit (root : Nat×List Nat) (retained : List (Nat×List Nat)) : {value : Nat×List Nat //
    value = ((root.fst,(fun weights => (@arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) (electionT2EqSourceBlockPayloadLoop root.fst retained root.snd)))}
  sortedMassValues (weights : List Nat) : {value : List Nat //
    value = ((fun weights => (@arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) (uniqueMassValues weights))}
  standaloneUnlabeledGamma (period largest : Nat) (selected : List Nat) : {value : List Nat //
    value = ((fun weights => (@arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) (largest / period :: selected.map (fun length => length / period)))}
  cOrdinaryPrimitive : {program : ∀ (period : Nat) (word : List Nat), Int //
    ∀ period word, program period word = (fun period word => (@arithmeticPrefix.arithmeticPrefix.electionOrdinaryPrimitive period word).val) period word}
  distribution (n j : Nat) : {value : Nat //
    value = (Nat.card {E : Fin n → Fin n → Prop // Strong E ∧ Loopless E ∧ (fun {n} E => (@arithmeticPrefix.headers n E).val) E = j})}
  electionStrong (mode : ElectionMode) : {value : Nat → Nat //
    value = (ElectionMode.casesOn (motive := fun _ => Nat → Nat) mode (fun n => (@arithmeticPrefix.somewhere n).val) (fun n => (@arithmeticPrefix.everywhere n).val))}
  electionValidPrimitive (mode : ElectionMode) (word : List Nat) : {value : Int //
    value = (if positive : ∀ d ∈ word, 0 < d then
      ((fun {V} mode action => (@arithmeticPrefix.electionStrongPhysical V mode action).val) mode
        (numericCycleProfilePermutation (standaloneUnlabeledWordProfile word positive)) : Int)
    else 0)}
  fixedRootFactor {V : Type} [fieldInstance1 : Finite V] (weight : V → Nat) (allowed : V → Prop) (root : V) : {value : Nat //
    value = (if Nat.card V=1 then 1 else (2^weight root-1) *
      populationSum (fun v : {v : V // allowed v} => 2^weight v.val-1) ^ (Nat.card V-2) *
        2^((fun {V} [fieldInstance1 : Finite V] weight allowed => (@arithmeticPrefix.retainedMass V fieldInstance1 weight allowed).val) weight allowed-weight root))}
  flatFanMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b : V) (different : b≠a) (observe : V → Nat) : {value : Nat //
    value = (capacity a^(Nat.card V-1) *
      populationProduct (fun v : {v : V // v≠a} => capacity v.val) *
      (fun {V} [fieldInstance1 : Finite V] root fallback observe => (@arithmeticPrefix.fanEndpoint V fieldInstance1 root fallback observe).val) (⟨b,different⟩ : {v : V // v≠a}) (observe b) (fun v => observe v.val))}
  gammaMinor {n : Nat} (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))) (row column : Fin n) : {value : Int //
    value = ((parents.map (fun parent =>
      if parent.val = row.val+1 then 0 else
        (if column = row then ((fun parent childPeriod => (@arithmeticPrefix.gammaParentWeight parent childPeriod).val) (nodes parent) (nodes row.succ).fst : Int) else 0) -
        (if column.val+1 = parent.val then ((fun parent childPeriod => (@arithmeticPrefix.gammaParentWeight parent childPeriod).val) (nodes parent) (nodes row.succ).fst : Int) else 0))).sum)}
  gammaPhysicalCensus {V : Type} [fieldInstance1 : Finite V] (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat) : {value : Int //
    value = (populationSum (fun graph : GammaFixedGraph action =>
      ((populationProduct (fun orbit : PermutationOrbit (action.product action) =>
        (fun {V} action gamma graph orbit => (@arithmeticPrefix.gammaCrossingFactor V action gamma graph orbit).val) action gamma graph orbit) : Nat) : Int)))}
  gammaPhysicalCycle {V : Type} [fieldInstance1 : Finite V] (action : LabelIso V V) (base : V) (gamma : PermutationOrbit action → List Nat) : {value : Int //
    value = (if 2 ≤ Nat.card V ∧ (∀ orbit, gammaPeriod action orbit =
        gammaPeriod action (permutationOrbitOf action base)) then
      ((fun n => (@arithmeticPrefix.arithmeticPrefix.electionAVBlockPhi n).val) (gammaPeriod action (permutationOrbitOf action base)) *
        (Nat.card (PermutationOrbit action) - 1).factorial *
        (gammaPeriod action (permutationOrbitOf action base)) ^
          (Nat.card (PermutationOrbit action) - 1) *
        populationProduct (fun orbit : PermutationOrbit action => 2 ^ (gamma orbit).length - 1) : Nat)
    else 0)}
  gammaTreeWeight {V : Type} [fieldInstance1 : Finite V] (nodes : V → GammaNode) (root : V) (parent : V → V) : {value : Nat //
    value = (populationProduct (fun child : {v : V // v ≠ root} =>
      (fun parent childPeriod => (@arithmeticPrefix.gammaParentWeight parent childPeriod).val) (nodes (parent child.val)) (nodes child.val).fst))}
  headerMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) : {value : Nat //
    value = (populationSum (fun graph : SomewhereStrongGraph V => (fun {V} [fieldInstance1 : Finite V] capacity E => (@arithmeticPrefix.massWeight V fieldInstance1 capacity E).val) capacity graph.val.val))}
  ordinaryKernel (n : Nat) : {value : Int //
    value = (n * (arithmeticPrefix.strongRoot.val) n)}
  partitionCapacity {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (block : Quotient partition) : {value : Nat //
    value = (2^(fun {V} [fieldInstance1 : Finite V] weight allowed => (@arithmeticPrefix.retainedMass V fieldInstance1 weight allowed).val) (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val)-1)}
  predecessorMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b p : V) : {value : Nat //
    value = (populationSum (fun graph : TwoRootTerminalGraph V a b =>
      if graph.val p a then (fun {V} [fieldInstance1 : Finite V] capacity E => (@arithmeticPrefix.massWeight V fieldInstance1 capacity E).val) capacity graph.val else 0))}

structure PublicationArithmeticData4 where
  arithmeticPrefix : PublicationArithmeticData3
  terminalMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b : V) : {value : Nat //
    value = (populationSum (fun graph : {E : V → V → Prop // TwoRootTerminal E a b} => (fun {V} [fieldInstance1 : Finite V] capacity E => (@arithmeticPrefix.arithmeticPrefix.massWeight V fieldInstance1 capacity E).val) capacity graph.val))}
  twoRootMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b : V) : {value : Nat //
    value = (populationSum (fun graph : TwoHeaderStrongGraph V a b => (fun {V} [fieldInstance1 : Finite V] capacity E => (@arithmeticPrefix.arithmeticPrefix.massWeight V fieldInstance1 capacity E).val) capacity graph.val))}
  unsignedBlock {V : Type} [fieldInstance1 : Finite V] (weight : V → Nat) (allowed : V → Prop) : {value : Nat //
    value = (if Nat.card V=1 then Nat.card {v : V // allowed v} else
      populationSum (fun v : {v : V // allowed v} => 2^weight v.val-1) ^ (Nat.card V-2) *
        populationSum (fun v : {v : V // allowed v} =>
          (2^weight v.val-1)*2^((fun {V} [fieldInstance1 : Finite V] weight allowed => (@arithmeticPrefix.arithmeticPrefix.retainedMass V fieldInstance1 weight allowed).val) weight allowed-weight v.val)))}
  compactMassRemainder (weights selected : List Nat) : {value : List Nat //
    value = ((fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) ((fun {C} labels mass counts => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.expandMassHistogram C labels mass counts).val) ((fun weights => (@arithmeticPrefix.sortedMassValues weights).val) weights) id
      (fun w => weights.count w - selected.count w)))}
  electionT2PhysicalChoiceReturnedKey {N : Type} (vertices : FiniteListing N) (nodes : N→ Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) : {value : Nat×List Nat //
    value = ((fun root retained => (@arithmeticPrefix.electionT2EqSourceBlockReturnedOrbit root retained).val) (nodes data.fst) ((fun {N} vertices nodes data => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionT2PhysicalChoiceRetainedWord N vertices nodes data).val) vertices nodes data))}
  massCounterRows (weights : List Nat) : {value : List (Nat × Nat) //
    value = (((fun weights => (@arithmeticPrefix.sortedMassValues weights).val) weights).map (fun w => (w, weights.count w)))}
  bareEveryWordFraction : {program : ∀ (word : List Nat), Rat //
    ∀ word, (program word).num = (fun mode word => (@arithmeticPrefix.electionValidPrimitive mode word).val) .every word ∧
        (program word).den = 1}
  closedFanTotal : {program : ∀ {V : Type} [Finite V] (capacity : V → Nat) (a b : V), Nat //
    ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
        program capacity a b = (fun {V} [fieldInstance1 : Finite V] capacity a b => (@terminalMass V fieldInstance1 capacity a b).val) capacity a b}
  closedTwoHeaderMass : {program : ∀ (first second : Nat) (weights : List Nat), Nat //
    ∀ first second weights, program first second weights =
        (fun {V} [fieldInstance1 : Finite V] capacity a b => (@twoRootMass V fieldInstance1 capacity a b).val) (fun v => 2^((fun first second weights => (@arithmeticPrefix.arithmeticPrefix.twoHeaderMassCoordinates first second weights).val) first second weights v)-1) none (some none)}
  correctionKernel (mode : ElectionMode) (n : Nat) : {value : Int //
    value = (((fun mode => (@arithmeticPrefix.electionStrong mode).val) mode n : Int) - (fun n => (@arithmeticPrefix.ordinaryKernel n).val) n)}
  fanBlockMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) {a b : V} (block : AnchoredBlock V a b) (observe : V → Nat) : {value : Nat //
    value = (let outside := {v : V // ¬block.val v}
    let first : outside := ⟨a,block.property.1⟩
    capacity a^Nat.card outside *
      populationProduct (fun v : {v : outside // v≠first} => capacity v.val.val) *
      populationSum (fun entry : {v : V // block.val v} =>
        populationSum (fun p : {v : V // block.val v} =>
          (fun {V} [fieldInstance1 : Finite V] capacity a b p => (@arithmeticPrefix.predecessorMass V fieldInstance1 capacity a b p).val) (fun v : {v : V // block.val v} => capacity v.val)
            entry ⟨b,block.property.2⟩ p *
          (fun {V} [fieldInstance1 : Finite V] root fallback observe => (@arithmeticPrefix.arithmeticPrefix.fanEndpoint V fieldInstance1 root fallback observe).val) first (capacity entry.val*observe entry.val+capacity p.val*observe p.val)
            (fun v => (capacity entry.val+capacity p.val)*observe v.val))))}
  gammaNumericCensus (word : List GammaNode) : {value : Int //
    value = (if positive : ∀ i : Fin word.length, 0 < (word[i.val]).fst then
      (fun {V} [fieldInstance1 : Finite V] action gamma => (@arithmeticPrefix.gammaPhysicalCensus V fieldInstance1 action gamma).val)
        (cyclicAtlasPermutation (fun i : Fin word.length => (word[i.val]).fst) positive)
        (fun orbit => (word[((cyclicAtlasOrbitIndexLabels
          (fun i : Fin word.length => (word[i.val]).fst) positive).forward orbit).val]).snd)
    else 0)}
  gammaTreeSum {V : Type} [fieldInstance1 : Finite V] (nodes : V → GammaNode) (root : V) (allowed : V → Prop) : {value : Nat //
    value = (populationSum (fun tree : GammaTree V root allowed => (fun {V} [fieldInstance1 : Finite V] nodes root parent => (@arithmeticPrefix.gammaTreeWeight V fieldInstance1 nodes root parent).val) nodes root tree.val))}
  groupedHeaderMass : {program : ∀ (weights : List Nat), Nat //
    ∀ weights, program weights =
        (fun {V} [fieldInstance1 : Finite V] capacity => (@arithmeticPrefix.headerMass V fieldInstance1 capacity).val) (fun i : Fin weights.length => 2^(weights[i.val]'i.isLt)-1)}
  partitionFactor {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) : {value : Nat //
    value = (populationProduct (fun block : Quotient partition =>
      (fun {V} [fieldInstance1 : Finite V] weight allowed => (@unsignedBlock V fieldInstance1 weight allowed).val) (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val)) *
        (fun {V} [fieldInstance1 : Finite V] capacity => (@arithmeticPrefix.headerMass V fieldInstance1 capacity).val) ((fun {V} [fieldInstance1 : Finite V] partition weight allowed block => (@arithmeticPrefix.partitionCapacity V fieldInstance1 partition weight allowed block).val) partition weight allowed))}
  protectedBlockFactor {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (a b : V) (block : Quotient partition) : {value : Nat //
    value = (populationSum (fun root : ProtectedLocalRoot partition a b block (fun v => allowed v.val) =>
      (fun {V} [fieldInstance1 : Finite V] weight allowed root => (@arithmeticPrefix.fixedRootFactor V fieldInstance1 weight allowed root).val) (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val) root.val))}
  retainedSubsetKernel (weights : List Nat) (total : Nat) : {value : Int //
    value = (let mass := fun i : Fin weights.length => weights[i.val]'i.isLt
    populationSum (fun allowed : Fin weights.length → Prop =>
      if (fun {V} [fieldInstance1 : Finite V] weight allowed => (@arithmeticPrefix.arithmeticPrefix.retainedMass V fieldInstance1 weight allowed).val) mass allowed=total then
        (-1 : Int)^(weights.length-Nat.card {i : Fin weights.length // allowed i}) *
          ((fun {V} [fieldInstance1 : Finite V] weight allowed => (@unsignedBlock V fieldInstance1 weight allowed).val) mass allowed : Int) else 0))}
  standaloneUnlabeledMsSub (word selected : List Nat) : {value : List Nat //
    value = ((fun weights selected => (@compactMassRemainder weights selected).val) word selected)}

structure PublicationArithmeticData5 where
  arithmeticPrefix : PublicationArithmeticData4
  standaloneUnlabeledMsSubs (word : List Nat) : {value : List (List Nat) //
    value = ((standaloneUnlabeledCounterSubsets ((fun weights => (@arithmeticPrefix.massCounterRows weights).val) word)).map (fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val))}
  bareEveryWordCount (word : List Nat) : {value : Int //
    value = (((arithmeticPrefix.bareEveryWordFraction.val) word).num)}
  closedCanonicalTwoHeaderMass (first second : Nat) (weights : List Nat) : {value : Nat //
    value = (if first≤second then (arithmeticPrefix.closedTwoHeaderMass.val) first second ((fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) weights)
    else (arithmeticPrefix.closedTwoHeaderMass.val) second first ((fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) weights))}
  gammaBlockCoefficient {V : Type} [fieldInstance1 : Finite V] (vertices : FiniteListing V) (nodes : V → GammaNode) (choice : GammaChoice V) : {value : Int //
    value = ((-1 : Int) ^ Nat.card {v : {v : V // v ≠ choice.fst} // ¬ choice.snd v} *
      ((fun {V} [fieldInstance1 : Finite V] nodes root allowed => (@arithmeticPrefix.gammaTreeSum V fieldInstance1 nodes root allowed).val) nodes choice.fst (fun v => ¬ (fun {V} choice v => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaExcluded V choice v).val) choice v) : Int) *
        (2 ^ (((fun {N} vertices nodes data => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionT2PhysicalChoiceRetainedWord N vertices nodes data).val) vertices nodes choice).map
          (fun node => node.snd.length)).sum : Nat))}
  gammaPartitionWord {I : Type} (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I) (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) : {value : List GammaNode //
    value = ((quotientListing cycles partition).elements.map (fun block =>
      (fun {N} vertices nodes data => (@arithmeticPrefix.electionT2PhysicalChoiceReturnedKey N vertices nodes data).val) (partitionBlockListing cycles partition block)
        (fun v => nodes v.val) (choices block)))}
  groupedMassKernel : {program : ∀ (weights : List Nat) (total : Nat), Int //
    ∀ weights total, program weights total = (fun weights total => (@arithmeticPrefix.retainedSubsetKernel weights total).val) weights total}
  protectedFactor {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (a b : V) : {value : Nat //
    value = (populationProduct ((fun {V} [fieldInstance1 : Finite V] partition weight allowed a b block => (@arithmeticPrefix.protectedBlockFactor V fieldInstance1 partition weight allowed a b block).val) partition weight allowed a b) *
      (fun {V} [fieldInstance1 : Finite V] capacity a b => (@arithmeticPrefix.twoRootMass V fieldInstance1 capacity a b).val) ((fun {V} [fieldInstance1 : Finite V] partition weight allowed block => (@arithmeticPrefix.arithmeticPrefix.partitionCapacity V fieldInstance1 partition weight allowed block).val) partition weight allowed) (Quotient.mk partition a) (Quotient.mk partition b))}
  electionAssemblyStep (blocks children : ElectionStock) (word : List Nat) (observe : KeyObservation) : {value : Int //
    value = (if word = [] then observe [] else
      (((fun word => (@standaloneUnlabeledMsSubs word).val) word).map (fun selected => if selected = [] then 0 else
        ((fun word selected => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.standaloneUnlabeledMsChoice word selected).val) word selected : Int) *
          blocks selected (fun left => children ((fun word selected => (@arithmeticPrefix.standaloneUnlabeledMsSub word selected).val) word selected) (fun right =>
            (2^(fun left right => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.unrestrictedCycleCross left right).val) selected right : Nat) * observe ((fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) (left++right)))))).sum)}
  electionSourceStep (ordinary : Nat → List Nat → Int) (valid : List Nat → Int) (children : ElectionStock) (word : List Nat) (observe : KeyObservation) : {value : Int //
    value = (if word = [] then -observe [] else
      let largest := word.getLast?.getD 0
      let previous := (fun word selected => (@arithmeticPrefix.standaloneUnlabeledMsSub word selected).val) word [largest];
      -((List.range' 1 largest).map (fun period => if largest % period = 0 then
        (((fun word => (@standaloneUnlabeledMsSubs word).val) ((fun period word => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.standaloneUnlabeledDivisibleWord period word).val) period previous)).map (fun selected =>
          let gamma := (fun period largest selected => (@arithmeticPrefix.arithmeticPrefix.standaloneUnlabeledGamma period largest selected).val) period largest selected
          let unmarked := ordinary period gamma
          let marked := (period^(gamma.length-1) : Nat)*valid gamma-unmarked
          ((fun word selected => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.standaloneUnlabeledMsChoice word selected).val) previous selected : Int) *
            (unmarked * children ((fun word selected => (@arithmeticPrefix.standaloneUnlabeledMsSub word selected).val) previous selected)
              (fun child => observe ((fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) (child++[period]))) +
            marked * children ((fun word selected => (@arithmeticPrefix.standaloneUnlabeledMsSub word selected).val) previous selected) observe))).sum else 0)).sum)}
  gammaPartitionCensus {V : Type} [fieldInstance1 : Finite V] (vertices : FiniteListing V) (nodes : V → GammaNode) (partition : Setoid V) (observe : List GammaNode → Int) : {value : Int //
    value = (populationSum (fun choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block) =>
      populationProduct (fun block : Quotient partition =>
        (fun {V} [fieldInstance1 : Finite V] vertices nodes choice => (@gammaBlockCoefficient V fieldInstance1 vertices nodes choice).val) (partitionBlockListing vertices partition block)
          (fun v => nodes v.val) (choices block)) *
        observe ((quotientListing vertices partition).elements.map (fun block =>
          (fun {N} vertices nodes data => (@arithmeticPrefix.electionT2PhysicalChoiceReturnedKey N vertices nodes data).val) (partitionBlockListing vertices partition block)
            (fun v => nodes v.val) (choices block)))))}
  gammaInverseSum {I : Type} [fieldInstance1 : Finite I] (cycles : FiniteListing I) (nodes : I → GammaNode) (lookup : List GammaNode → Int) : {value : Int //
    value = (populationSum (fun partition : {P : Setoid I // P ≠ discretePartition I} =>
      (-1 : Int) ^ (Nat.card I - Nat.card (Quotient partition.val) + 1) *
        (fun {V} [fieldInstance1 : Finite V] vertices nodes partition observe => (@gammaPartitionCensus V fieldInstance1 vertices nodes partition observe).val) cycles nodes partition.val lookup))}
  sccPrograms : {program : ((Nat → List Nat → Int) → (List Nat → Int) → ElectionStock) ×
    ((Nat → List Nat → Int) → (List Nat → Int) → ElectionStock) //
    (∀ ordinary valid word observe, program.1 ordinary valid word observe =
      (fun ordinary valid children word observe => (@electionSourceStep ordinary valid children word observe).val) ordinary valid (fun child observation =>
        if child.sum < word.sum then program.1 ordinary valid child observation else 0) word observe) ∧
    (∀ ordinary valid word observe, program.2 ordinary valid word observe =
      (fun blocks children word observe => (@electionAssemblyStep blocks children word observe).val) (program.1 ordinary valid) (fun child observation =>
        if child.sum < word.sum then program.2 ordinary valid child observation else 0) word observe)}
  electionFixedFunctional (ordinary : Nat → List Nat → Int) (valid : List Nat → Int) (word : List Nat) : {value : Int //
    value = ((sccPrograms.val.2) ordinary valid word (fun _ => 1))}
  gammaCompilerStep (word : List GammaNode) (previous : GammaEarlier word) : {value : Int //
    value = (if positive : ∀ i : Fin word.length, 0 < (word[i.val]).fst then
      let sizes := fun i : Fin word.length => (word[i.val]).fst
      let vertices := cyclicAtlasVertexListing (finListing word.length) sizes
      let action := cyclicAtlasPermutation sizes positive
      let payload := fun orbit => (word[((cyclicAtlasOrbitIndexLabels sizes positive).forward orbit).val]).snd
      match vertices.elements with
      | [] => 0
      | base :: rest => if rest = [] then 1 else
        (-1 : Int) ^ (Nat.card (PermutationOrbit action) + 1) * (fun {V} [fieldInstance1 : Finite V] action base gamma => (@arithmeticPrefix.arithmeticPrefix.gammaPhysicalCycle V fieldInstance1 action base gamma).val) action base payload +
          (fun {I} [fieldInstance1 : Finite I] cycles nodes lookup => (@gammaInverseSum I fieldInstance1 cycles nodes lookup).val) (permutationOrbitListing vertices action)
            (fun orbit => (gammaPeriod action orbit, payload orbit))
            (fun next => if smaller : next.length < word.length then previous next smaller else 0)
    else 0)}
  gammaCompiler : {program : List GammaNode → Int //
    ∀ word, program word = (fun word previous => (@gammaCompilerStep word previous).val) word (fun next smaller => program next)}
  compiledSomePrimitive (word : List Nat) : {value : Int //
    value = (if ∀ d ∈ word, 0 < d then (gammaCompiler.val) ((fun word => (@arithmeticPrefix.arithmeticPrefix.electionT2EqInitial word).val) word) else 0)}
  electionPrimitiveCompiler : {value : ElectionMode → List Nat → Int //
    value = (fun
  | .some => (fun word => (@compiledSomePrimitive word).val)
    | .every => (fun word => (@bareEveryWordCount word).val))}
  electionModeFixed (mode : ElectionMode) (word : List Nat) : {value : Int //
    value = ((fun ordinary valid word => (@electionFixedFunctional ordinary valid word).val) (arithmeticPrefix.arithmeticPrefix.cOrdinaryPrimitive.val) ((electionPrimitiveCompiler.val) mode) word)}

structure PublicationArithmeticData6 where
  arithmeticPrefix : PublicationArithmeticData5
  electionModeNumerator (mode : ElectionMode) (loops : Bool) (n : Nat) : {value : Int //
    value = (populationSum (fun parts : CyclePartition n =>
      let profile := cyclePartitionNumericProfile n parts
      (((fun profile => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticCycleClassWeight profile).val) profile *
        2^(if loops then ((fun profile => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.unrestrictedCycleProfileWord profile).val) profile).length else 0) : Nat) : Int) *
        (fun mode word => (@arithmeticPrefix.electionModeFixed mode word).val) mode ((fun profile => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.unrestrictedCycleProfileWord profile).val) profile)))}

structure PublicationArithmetic where
  arithmeticPrefix : PublicationArithmeticData6
  claim_someComponents : ∀ n (E : Fin n → Fin n → Prop), SomeElectionReducible E ↔
    (fun {V} E => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.NonSourceElectionRegions V E).val) E ∧
      ∀ C : SourceComponent E, ∃ h, T1T2Collapse (componentRelation E C.val) h
  claim_everyComponents : ∀ n (E : Fin n → Fin n → Prop), EveryElectionReducible E ↔
    (fun {V} E => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.NonSourceElectionRegions V E).val) E ∧
      ∀ C : SourceComponent E, ∀ h, T1T2Collapse (componentRelation E C.val) h
  claim_moments_binomial : ∀ n s, s ≤ n → n.choose s * (fun n s => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.moment n s).val) n s =
    ∑ j ∈ Finset.range (n+1), j.choose s * (fun n j => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.distribution n j).val) n j
  claim_moments_inversion : ∀ n j, j ≤ n → ((fun n j => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.distribution n j).val) n j : Int) =
    ∑ t ∈ Finset.range (n-j+1), (-1 : Int)^t * ((j+t).choose j : Int) *
      (n.choose (j+t) : Int) * ((fun n s => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.moment n s).val) n (j+t) : Int)
  claim_moments_noSingleHeader : ∀ n, 2 ≤ n → ∀ E : Fin n → Fin n → Prop, Strong E → (fun {n} E => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.headers n E).val) E ≠ 1
  claim_moments_singletonClassEmpty : ∀ n, 2 ≤ n → (fun n j => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.distribution n j).val) n 1 = 0
  claim_moments_somewhereCount : ∀ n, ((fun n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.somewhere n).val) n : Int) = ∑ t ∈ Finset.range n,
    (-1 : Int)^(t+2) * (n.choose (t+1) : Int) * ((fun n s => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.moment n s).val) n (t+1) : Int)
  claim_moments_oneRoot : ∀ n, 1 ≤ n → (fun n s => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.moment n s).val) n 1 = (arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.strongRoot.val) n
  claim_moments_allRoots : ∀ n, (fun n s => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.moment n s).val) n n = (fun n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.everywhere n).val) n
  claim_moments_everywhereClass : ∀ n, (fun n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.everywhere n).val) n = (fun n j => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.distribution n j).val) n n
  claim_moments_total : ∀ n, (∑ j ∈ Finset.range (n+1), (fun n j => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.distribution n j).val) n j) = strong n
  claim_labeledElections : ∀ mode, ∃ B D : Nat → Nat → Nat → Int, (∀ ku km, B 0 ku km = if ku=0 ∧ km=0 then 1 else 0) ∧
(∀ n ku km, n < ku+km → B n ku km = 0) ∧
(∀ n, B (n+1) 0 0 = 0) ∧
(∀ n ku km, B (n+1) ku km = ∑ i ∈ Finset.range (n+1), (n.choose i : Int) *
    ((if 0 < ku then (fun n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.ordinaryKernel n).val) (i+1) * B (n-i) (ku-1) km else 0) +
     (if 0 < km then (fun mode n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.correctionKernel mode n).val) mode (i+1) * B (n-i) ku (km-1) else 0))) ∧
(∀ ku km, D 0 ku km = if ku=0 ∧ km=0 then 1 else 0) ∧
(∀ n ku km, n < ku+km → D n ku km = 0) ∧
(∀ n, D (n+1) 0 0 = 0) ∧
(∀ n ku km, ku ≤ n+1 → km ≤ n+1 → D (n+1) ku km =
    ∑ a ∈ Finset.range (ku+1), ∑ b ∈ Finset.range (km+1), ∑ i ∈ Finset.range (n+1),
      (if a+b=0 then 0 else (-1 : Int)^(a+b+1)) * ((n+1).choose (i+1) : Int) *
      B (i+1) a b * (2^((i+1)*(ku-a)) : Nat) * D (n-i) (ku-a) (km-b)) ∧
(∀ n, (election mode n : Int) =
    ∑ ku ∈ Finset.range (n+1), ∑ km ∈ Finset.range (n+1), D n ku km)
  claim_massRecurrence_recurrence : ∀ (V : Type) [Finite V] (_base : V) (weight : V → Nat), 2 ≤ Nat.card V →
    ((fun {V} [fieldInstance1 : Finite V] capacity => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.headerMass V fieldInstance1 capacity).val) (fun v => 2^weight v-1) : Int) =
      (-1 : Int)^(Nat.card V+1) *
        ((Nat.card V-1).factorial * populationProduct (fun v => 2^weight v-1) : Nat) +
      populationSum (fun partition : Setoid V => (fun {V} partition => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.partitionSign V partition).val) partition *
        populationSum (fun allowed : V → Prop => (-1 : Int)^(Nat.card V-Nat.card {v : V // allowed v}) *
          ((fun {V} [fieldInstance1 : Finite V] partition weight allowed => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.partitionFactor V fieldInstance1 partition weight allowed).val) partition weight allowed : Int)))
  claim_massRecurrence_decreases : ∀ (V : Type) [Finite V] (partition : Setoid V), (fun {V} partition => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.partitionSign V partition).val) partition≠0 →
    Nat.card (Quotient partition)<Nat.card V
  claim_massRecurrence_singleton : ∀ (V : Type) [Finite V], Nat.card V=1 → ∀ capacity : V → Nat, (fun {V} [fieldInstance1 : Finite V] capacity => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.headerMass V fieldInstance1 capacity).val) capacity=1
  claim_massRecurrence_unit : ∀ n, (fun {V} [fieldInstance1 : Finite V] capacity => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.headerMass V fieldInstance1 capacity).val) (fun _ : Fin n => 1)=(fun n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.somewhere n).val) n
  claim_gamma_recurrence : ∀ (V : Type) [Finite V] (vertices : FiniteListing V) (base : V)
    (action : LabelIso V V), 2 ≤ Nat.card V → ∀ gamma : PermutationOrbit action → List Nat,
    (∀ orbit d, d ∈ gamma orbit → 0 < d) →
    (fun {V} [fieldInstance1 : Finite V] action gamma => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaPhysicalCensus V fieldInstance1 action gamma).val) action gamma =
      (-1 : Int) ^ (Nat.card (PermutationOrbit action) + 1) * (fun {V} [fieldInstance1 : Finite V] action base gamma => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaPhysicalCycle V fieldInstance1 action base gamma).val) action base gamma +
      (fun {I} [fieldInstance1 : Finite I] cycles nodes lookup => (@arithmeticPrefix.arithmeticPrefix.gammaInverseSum I fieldInstance1 cycles nodes lookup).val) (permutationOrbitListing vertices action)
        (fun orbit => (gammaPeriod action orbit, gamma orbit)) (fun word => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaNumericCensus word).val)
  claim_gamma_decreases : ∀ (I : Type) [Finite I] (cycles : FiniteListing I) (nodes : I → GammaNode)
    (partition : Setoid I), partition ≠ discretePartition I →
    ∀ choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block),
      ((fun {I} cycles nodes partition choices => (@arithmeticPrefix.arithmeticPrefix.gammaPartitionWord I cycles nodes partition choices).val) cycles nodes partition choices).length < Nat.card I
  claim_determinant : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    let determinant := (fun {V} [fieldInstance1 : Finite V] matrix => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.standardGammaDeterminant V fieldInstance1 matrix).val) ((fun {n} nodes parents row column => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaMinor n nodes parents row column).val) nodes parents)
    determinant = ((fun {V} [fieldInstance1 : Finite V] nodes root allowed => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaTreeSum V fieldInstance1 nodes root allowed).val) nodes (0 : Fin (n+1)) (fun v => v ∈ parents) : Int) ∧
    0 ≤ determinant ∧
    ((∃ v, ¬ (nodes 0).fst ∣ (nodes v).fst) → determinant = 0)
  claim_producers_gamma : ∀ word, (fun word => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.GammaWordValid word).val) word → (arithmeticPrefix.arithmeticPrefix.gammaCompiler.val) word = (fun word => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaNumericCensus word).val) word
  claim_producers_primitive : ∀ mode word, (arithmeticPrefix.arithmeticPrefix.electionPrimitiveCompiler.val) mode word = (fun mode word => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionValidPrimitive mode word).val) mode word
  claim_producers_fixed : ∀ mode (V : Type) [Finite V] (action : LabelIso V V),
    (fun mode word => (@arithmeticPrefix.arithmeticPrefix.electionModeFixed mode word).val) mode ((fun profile => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.unrestrictedCycleProfileWord profile).val) (orbitProfile action)) =
      (Nat.card (FixedElectionGraph mode action) : Int)
  claim_producers_classes : ∀ mode n loops, (fun mode loops n => (@arithmeticPrefix.electionModeNumerator mode loops n).val) mode loops n =
    (((fun mode loops n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionPhysicalOrbitNumber mode loops n).val) mode loops n * n.factorial : Nat) : Int)
  claim_massKernel_above : ∀ weights total,weights.sum<total → (arithmeticPrefix.arithmeticPrefix.groupedMassKernel.val) weights total=0
  claim_massKernel_singleton : ∀ weight total,(arithmeticPrefix.arithmeticPrefix.groupedMassKernel.val) [weight] total=if total=weight then 1 else 0
  claim_massUnit : ∀ n, (arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.groupedHeaderMass.val) (List.replicate n 1) = (fun n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.somewhere n).val) n
  claim_terminalStructure_structureTheorem : ∀ n (E : Fin n → Fin n → Prop) a b, TwoRootTerminal E a b →
    (fun {V} E v => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.ExactlyOnePredecessor V E v).val) E a ∧ (fun {V} E v => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.ExactlyOnePredecessor V E v).val) E b ∧
    (∀ v, v ≠ a → v ≠ b → (fun {V} E v => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.ExactlyTwoPredecessors V E v).val) E v) ∧ (∀ root, T1T2Collapse E root)
  claim_terminalStructure_count : ∀ n (a b : Fin n), b ≠ a →
    Nat.card {E : Fin n → Fin n → Prop // TwoRootTerminal E a b} =
      (n-2).factorial * 3^(n-2)
  claim_terminalFans_recurrence : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b p : V) (different : b≠a),
    (fun {V} [fieldInstance1 : Finite V] capacity a b p => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.predecessorMass V fieldInstance1 capacity a b p).val) capacity a b p = (fun {V} [fieldInstance1 : Finite V] capacity a b different observe => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.flatFanMass V fieldInstance1 capacity a b different observe).val) capacity a b different (fun v => if v=p then 1 else 0) +
      populationSum (fun block : AnchoredBlock V a b =>
        (fun {V} [fieldInstance1 : Finite V] capacity {a b} block observe => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.fanBlockMass V fieldInstance1 capacity a b block observe).val) capacity block (fun v => if v=p then 1 else 0))
  claim_terminalFans_decreases : ∀ (V : Type) [Finite V] (a b : V) (block : AnchoredBlock V a b),
    Nat.card {v : V // block.val v}<Nat.card V
  claim_terminalFans_total : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
    populationSum (fun p => (fun {V} [fieldInstance1 : Finite V] capacity a b p => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.predecessorMass V fieldInstance1 capacity a b p).val) capacity a b p)=(fun {V} [fieldInstance1 : Finite V] capacity a b => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.terminalMass V fieldInstance1 capacity a b).val) capacity a b
  claim_twoAllLabels : ∀ (V : Type) [Finite V] (mass : V → Nat) (a b : V), a≠b →
    (fun first second weights => (@arithmeticPrefix.arithmeticPrefix.closedCanonicalTwoHeaderMass first second weights).val) (mass a) (mass b)
      ((ordinaryTwoMarkListing (ordinaryListing V) a b).elements.map (fun v => mass v.val)) =
      (fun {V} [fieldInstance1 : Finite V] capacity a b => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.twoRootMass V fieldInstance1 capacity a b).val) (fun v => 2^(mass v)-1) a b
  claim_twoSecondMoment : ∀ n, 2≤n →
    (fun first second weights => (@arithmeticPrefix.arithmeticPrefix.closedCanonicalTwoHeaderMass first second weights).val) 1 1 (List.replicate (n-2) 1) = (fun n s => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.moment n s).val) n 2
  claim_twoRootRecurrence_recurrence : ∀ (V : Type) [Finite V] (weight : V → Nat) (a b : V), a≠b →
    ((fun {V} [fieldInstance1 : Finite V] capacity a b => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.twoRootMass V fieldInstance1 capacity a b).val) (fun v => 2^weight v-1) a b : Int) =
      ((fun {V} [fieldInstance1 : Finite V] capacity a b => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.terminalMass V fieldInstance1 capacity a b).val) (fun v => 2^weight v-1) a b : Int) +
      populationSum (fun partition : Setoid V => (fun {V} partition => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.partitionSign V partition).val) partition *
        populationSum (fun allowed : V → Prop => (-1 : Int)^(Nat.card V-Nat.card {v : V // allowed v}) *
          ((fun {V} [fieldInstance1 : Finite V] partition weight allowed a b => (@arithmeticPrefix.arithmeticPrefix.protectedFactor V fieldInstance1 partition weight allowed a b).val) partition weight allowed a b : Int)))
  claim_standard_gamma_block_determinant : ∀ {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V)
    (periods : ∀ v, 0 < (nodes v).fst) (payloads : ∀ v d, d ∈ (nodes v).snd → 0 < d), let retained := ((fun {N} vertices root excluded => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionT2ActualRetainedNonrootWord N vertices root excluded).val) vertices choice.fst ((fun {V} choice v => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaExcluded V choice v).val) choice)).map nodes
    let absent := ((fun {N} vertices excluded => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionT2ActualExcludedWord N vertices excluded).val) vertices ((fun {V} choice v => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaExcluded V choice v).val) choice)).map nodes
    (fun {V} [fieldInstance1 : Finite V] matrix => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.standardGammaDeterminant V fieldInstance1 matrix).val)
      ((fun {n} nodes parents row column => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaMinor n nodes parents row column).val) ((fun root retained excluded => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionT2EqSourceTreeTupleNodes root retained excluded).val) (nodes choice.fst) retained absent)
        ((List.finRange (retained.length+absent.length+1)).take (retained.length+1)))=
      ((fun {V} [fieldInstance1 : Finite V] nodes root allowed => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaTreeSum V fieldInstance1 nodes root allowed).val) nodes choice.fst (fun v => ¬(fun {V} choice v => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaExcluded V choice v).val) choice v) : Int)
  claim_gamma_partition_word_length : ∀ {I : Type} [Finite I]
    (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)), ((fun {I} cycles nodes partition choices => (@arithmeticPrefix.arithmeticPrefix.gammaPartitionWord I cycles nodes partition choices).val) cycles nodes partition choices).length = Nat.card (Quotient partition)
  claim_gamma_partition_word_strictly_shorter : ∀ {I : Type} [Finite I]
    (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I)
    (different : partition ≠ discretePartition I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)), ((fun {I} cycles nodes partition choices => (@arithmeticPrefix.arithmeticPrefix.gammaPartitionWord I cycles nodes partition choices).val) cycles nodes partition choices).length < Nat.card I
  claim_gamma_unit_census : ∀ {V : Type} [Finite V] (action : LabelIso V V), (fun {V} [fieldInstance1 : Finite V] action gamma => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaPhysicalCensus V fieldInstance1 action gamma).val) action (fun _ => [1]) = (Nat.card (GammaFixedGraph action) : Int)
  claim_gamma_empty_census : ∀ (action : LabelIso (Fin 0) (Fin 0))
    (gamma : PermutationOrbit action → List Nat), (fun {V} [fieldInstance1 : Finite V] action gamma => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaPhysicalCensus V fieldInstance1 action gamma).val) action gamma = 0
  claim_gamma_singleton_census : ∀ {V : Type} [Finite V] [Subsingleton V] (base : V)
    (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat), (fun {V} [fieldInstance1 : Finite V] action gamma => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaPhysicalCensus V fieldInstance1 action gamma).val) action gamma = 1

def publicationArithmetic : PublicationArithmetic := by sorry

structure ArithmeticCarrierSpecification : Prop where
  fin : ∀ n, (finListing n).elements = List.finRange n
  orbit : ∀ {V : Type u} (g : LabelIso V V), (permutationOrbitSetoid g).r = SamePermutationOrbit g
  scc : ∀ {V : Type u} (E : V → V → Prop), (sccSetoid E).r = SameSCC E
  sigma : ∀ {A : Type u} {B : A → Type w} (first : FiniteListing A) (second : ∀ a, FiniteListing (B a)),
    (sigmaListing first second).elements = listSigma first.elements (fun a => (second a).elements)
  plain : ∀ {V : Type u} (family : (V → V → Prop) → Prop),
    (graphFamilyPlainSetoid family).r = fun a b => Nonempty (GraphIso a.val b.val)

theorem arithmetic_carrier_package : ArithmeticCarrierSpecification.{u,w} := by sorry

end ReducibleFlow.Statement
