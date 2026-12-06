module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Init.GrindInstances.Ring.Fin

@[expose] public section
noncomputable section
universe u v w z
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

abbrev PartitionBlock {V : Type u} (partition : Setoid V) (block : Quotient partition) :=
  {v : V // Quotient.mk partition v = block}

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

def Factorial : Nat → Nat := Nat.factorial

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

theorem nat_member_le_list_sum {n : Nat} {values : List Nat} (member : n ∈ values) : n ≤ @List.sum Nat _ (@Zero.ofOfNat0 Nat _) values := by sorry

def Flow {V : Type u} (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v

def Acyclic {V : Type u} (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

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
  exact ⟨(fun v => v + 1), (fun v => v - 1), by sorry, by sorry⟩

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
  bound := @List.sum Nat _ (@Zero.ofOfNat0 Nat _) word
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
  @List.sum Nat _ (@Zero.ofOfNat0 Nat _) ((finListing (size + 1)).elements.map (fun length => length.val * multiplicity length.val))

noncomputable def cyclicAtlasVertexListing {I : Type z}
    (cycles : FiniteListing I) (sizes : I → Nat) :
    FiniteListing (CyclicAtlasVertex sizes) := sigmaListing cycles (fun i => finListing (sizes i))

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
  ElectionMode.casesOn (motive := fun _ => Prop) mode (SomeElectionReducible E) (EveryElectionReducible E)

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

abbrev GammaChoice (V : Type) := (root : V) × ({v : V // v ≠ root} → Prop)

abbrev KeyObservation := List Nat → Int

def ordinaryListing (V : Type u) [Finite V] : FiniteListing V := by
  classical
  letI := Fintype.ofFinite V
  exact ⟨Finset.univ.toList,Finset.nodup_toList _,by intro v; simp⟩

abbrev ElectionStock := List Nat → KeyObservation → Int

abbrev GammaEarlier (word : List GammaNode) :=
  (next : List GammaNode) → next.length < word.length → Int

abbrev GammaTree (V : Type) (root : V) (allowed : V → Prop) :=
  {parent : V → V // parent root = root ∧
    Acyclic (fun a b => b ≠ root ∧ a = parent b) ∧
    Flow (fun a b => b ≠ root ∧ a = parent b) root ∧
    ∀ child, child ≠ root → allowed (parent child)}

def strong (n : Nat) : Nat := Nat.card (StrongSimpleGraph (Fin n))

theorem cycle_partition_finite (n : Nat) : Finite (CyclePartition n) := by sorry

abbrev GammaFixedGraph {V : Type} (action : LabelIso V V) :=
  {graph : SomewhereStrongGraph V // PermutationInvariant action graph.val.val}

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

instance gammaOrbitFinite {V : Type} [Finite V] (action : LabelIso V V) :
    Finite (PermutationOrbit action) := by sorry

variable {V : Type u}
instance finitePartitions [Finite V] : Finite (Setoid V) := by sorry
instance finiteFanBlocks [Finite V] (a b : V) : Finite (AnchoredBlock V a b) := by sorry
instance finitePartitionBlock [Finite V] (partition : Setoid V) (block : Quotient partition) :
    Finite (PartitionBlock partition block) := by sorry
instance finiteSomewhereGraphs [Finite V] : Finite (SomewhereStrongGraph V) := by sorry
instance finiteTwoRootGraphs [Finite V] (a b : V) : Finite (TwoHeaderStrongGraph V a b) := by sorry
instance finiteTerminalGraphs [Finite V] (a b : V) :
    Finite {E : V → V → Prop // TwoRootTerminal E a b} := by infer_instance

end ReducibleFlow.Statement

namespace ReducibleFlow.Statement
open ReducibleFlow.Formal Classical
open scoped BigOperators
attribute [local instance] cycle_partition_finite finiteTerminalGraphs

local notation "Determined(" A "," expected ")" => {value : A // value = expected}

theorem arithmetic_source_tuple_index_lt (root : Nat × List Nat)
    (retained excluded : List (Nat × List Nat)) (i : Fin (retained.length + excluded.length + 1)) :
    i.val < (root :: (retained ++ excluded)).length := by
  have bound := i.isLt
  simp only [List.length_cons, List.length_append]
  omega

theorem arithmetic_census_word_index_lt (word : List GammaNode) (i : Fin word.length) :
    i.val < word.length := i.isLt

theorem arithmetic_census_orbit_index_lt (word : List GammaNode)
    (positive : ∀ i : Fin word.length, 0 < (word[i.val]'(arithmetic_census_word_index_lt word i)).fst)
    (orbit : PermutationOrbit (cyclicAtlasPermutation
      (fun i : Fin word.length => (word[i.val]'(arithmetic_census_word_index_lt word i)).fst) positive)) :
    ((cyclicAtlasOrbitIndexLabels
      (fun i : Fin word.length => (word[i.val]'(arithmetic_census_word_index_lt word i)).fst) positive
      ).forward orbit).val < word.length :=
  ((cyclicAtlasOrbitIndexLabels
    (fun i : Fin word.length => (word[i.val]'(arithmetic_census_word_index_lt word i)).fst) positive
    ).forward orbit).isLt

structure PublicationArithmeticData1 where
  ComponentEntryAt {V : Type} (E : V → V → Prop) (C : Component E) (h : {v : V // componentOf E v = C}) : Determined(Prop, ∀ a b, E a b → componentOf E b = C → componentOf E a ≠ C → b = h.val)
  ExactlyOnePredecessor {V : Type} (E : V → V → Prop) (v : V) : Determined(Prop, ∃ p, E p v ∧ ∀ q, E q v → q = p)
  ExactlyTwoPredecessors {V : Type} (E : V → V → Prop) (v : V) : Determined(Prop, ∃ p q, E p v ∧ E q v ∧ p ≠ q ∧ ∀ r, E r v → r = p ∨ r = q)
  electionAVBlockPhi (n : Nat) : Determined(Nat, ((List.range n).map (fun index=>if Nat.gcd (index+1) n=1 then 1 else 0)).sum)
  electionT2ActualExcludedWord {N : Type} (vertices : FiniteListing N) (excluded : N→ Prop) : Determined(List N, by
    classical
    exact vertices.elements.filter (fun v => decide (excluded v)))
  electionT2ActualRetainedNonrootWord {N : Type} (vertices : FiniteListing N) (root : N) (excluded : N→ Prop) : Determined(List N, by
    classical
    exact vertices.elements.filter (fun v => decide (v≠root ∧ ¬excluded v)))
  electionT2EqSourceTreeTupleNodes (root : Nat×List Nat) (retained excluded : List (Nat×List Nat)) : Determined(Fin (retained.length+excluded.length+1)→ Nat×List Nat,
    fun i => (root::(retained++excluded))[i.val]'(arithmetic_source_tuple_index_lt root retained excluded i))
  electionT2PhysicalChoiceRetainedWord {N : Type} (vertices : FiniteListing N) (nodes : N→ Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) : Determined(List (Nat×List Nat), ((subtypeListing (remainingCycleListing vertices data.fst) data.snd).elements.map (fun v => nodes v.val.val)))
  expandMassHistogram {C : Type} (labels : List C) (mass : C → Nat) (counts : C → Nat) : Determined(List Nat, labels.flatMap (fun c => List.replicate (counts c) (mass c)))
  numericCycleCentralizerFactor (profile : NumericCycleProfile) : Determined(Nat, ((List.finRange (profile.bound + 1)).map
      (fun length => Factorial (profile.multiplicity length.val))).prod *
    ((List.finRange (profile.bound + 1)).map
      (fun length => length.val ^ profile.multiplicity length.val)).prod)
  numericCycleProfileWeight (profile : NumericCycleProfile) : Determined(Nat, ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum)
  sortedMassList (weights : List Nat) : Determined(List Nat, weights.mergeSort (fun a b => decide (a ≤ b)))
  standaloneUnlabeledDivisibleWord (period : Nat) (word : List Nat) : Determined(List Nat, word.filter (fun length => decide (length % period = 0)))
  standaloneUnlabeledMsChoice (word selected : List Nat) : Determined(Nat, ((uniqueTermKeys selected).map (fun length =>
      Binomial (word.count length) (selected.count length))).prod)
  unrestrictedCycleCross (left right : List Nat) : Determined(Nat, (left.map (fun a => (right.map (fun b => Nat.gcd a b)).sum)).sum)
  unrestrictedCycleProfileWord (profile : NumericCycleProfile) : Determined(List Nat, ((sigmaListing (finListing (profile.bound + 1))
      (fun length => finListing (profile.multiplicity length.val))).elements.map
        (numericCycleProfileIndexLength profile)))
  GammaWordValid (word : List GammaNode) : Determined(Prop, ∀ node ∈ word, 0 < node.fst ∧ node.snd ≠ [] ∧ ∀ d ∈ node.snd, 0 < d)
  electionOrdinaryPrimitive (period : Nat) (word : List Nat) : Determined(Int, if positive : ∀ d ∈ word, 0 < d then
      ((period^(word.length-1) * Nat.card (PointedEquivariantRegion
        (numericCycleProfilePermutation (standaloneUnlabeledWordProfile word positive)))) : Nat)
    else 0)

structure PublicationArithmeticData2 where
  arithmeticPrefix : PublicationArithmeticData1
  electionPhysicalOrbitNumber (mode : ElectionMode) (loops : Bool) (n : Nat) : Determined(Nat, if loops then Nat.card (ElectionModeOriginalUnlabeledLoopedGraphs mode (Fin n))
    else Nat.card (ElectionModeOriginalUnlabeledGraphs mode (Fin n)))
  electionStrongPhysical {V : Type} (mode : ElectionMode) (action : LabelIso V V) : Determined(Nat, ElectionMode.casesOn (motive := fun _ => Nat) mode
      (Nat.card (GammaFixedGraph action))
      (Nat.card {graph : RootSubsetGraph V (fun _ => True) // PermutationInvariant action graph.val}))
  everywhere (n : Nat) : Determined(Nat, Nat.card (RootSubsetGraph (Fin n) (fun _ => True)))
  fanEndpoint {V : Type} [fieldInstance1 : Finite V] (root : V) (fallback : Nat) (observe : V → Nat) : Determined(Nat, if Nat.card {v : V // v≠root}=0 then fallback else
      (Nat.card {v : V // v≠root}-1).factorial *
        populationSum (fun v : {v : V // v≠root} => observe v.val))
  gammaCrossingFactor {V : Type} (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat) (graph : GammaFixedGraph action) (orbit : PermutationOrbit (action.product action)) : Determined(Nat, let pair := permutationOrbitRepresentative (action.product action) orbit
    let first := permutationOrbitOf action pair.fst
    if pair.fst = pair.snd then 1 else if graph.val.val.val pair.fst pair.snd then
      2 ^ ((gamma first).map (fun d => Nat.gcd d
        (gammaPeriod (action.product action) orbit / gammaPeriod action first))).sum - 1
    else 1)
  gammaExcluded {V : Type} (choice : GammaChoice V) (v : V) : Determined(Prop, ∃ w : {v : V // v ≠ choice.fst}, w.val = v ∧ ¬ choice.snd w)
  gammaParentWeight (parent : GammaNode) (childPeriod : Nat) : Determined(Nat, if childPeriod % parent.fst = 0 then
      parent.fst * (2 ^ (parent.snd.map (fun d => Nat.gcd d (childPeriod / parent.fst))).sum - 1)
    else 0)
  headers {n : Nat} (E : Fin n → Fin n → Prop) : Determined(Nat, Nat.card {h : Fin n // T1T2Collapse E h})
  massWeight {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (E : V → V → Prop) : Determined(Nat, populationProduct (fun v => capacity v ^ Nat.card {w : V // E v w}))
  moment (n s : Nat) : Determined(Nat, Nat.card (RootSubsetGraph (Fin n) (fun h => h.val < s)))
  partitionSign {V : Type} (partition : Setoid V) : Determined(Int, if Nat.card (Quotient partition)=Nat.card V then 0 else
      (-1 : Int)^(Nat.card V-Nat.card (Quotient partition)+1))
  retainedMass {V : Type} [fieldInstance1 : Finite V] (weight : V → Nat) (allowed : V → Prop) : Determined(Nat, populationSum (fun v : {v : V // allowed v} => weight v.val))
  somewhere (n : Nat) : Determined(Nat, Nat.card (SomewhereStrongGraph (Fin n)))
  standardGammaDeterminant {V : Type} [fieldInstance1 : Finite V] (matrix : V → V → Int) : Determined(Int, by
    letI := Fintype.ofFinite V
    exact Matrix.det matrix)
  strongRoot : Determined(Nat → Nat, fun
  | 0 => 0
    | n+1 => Nat.card (StrongRootedGraph (Fin (n+1)) ⟨0,Nat.zero_lt_succ n⟩))
  twoHeaderMassCoordinates (first second : Nat) (weights : List Nat) : Determined(Option (Option (Fin weights.length)) → Nat, Option.rec first (fun rest => Option.rec second (fun i => weights[i.val]'i.isLt) rest))
  NonSourceElectionRegions {V : Type} (E : V → V → Prop) : Determined(Prop, ∀ C : Component E, ¬ Source (Condensation E) C →
      ∃ h : {v : V // componentOf E v = C}, (fun {V} E C h => (@arithmeticPrefix.ComponentEntryAt V E C h).val) E C h ∧ T1T2Collapse (componentRelation E C) h)
  arithmeticCycleClassWeight (profile : NumericCycleProfile) : Determined(Nat, Factorial ((fun profile => (@arithmeticPrefix.numericCycleProfileWeight profile).val) profile) / (fun profile => (@arithmeticPrefix.numericCycleCentralizerFactor profile).val) profile)

structure PublicationArithmeticData3 where
  arithmeticPrefix : PublicationArithmeticData2
  electionT2EqInitial (word : List Nat) : Determined(ElectionT2EqOrbitWord, ((fun weights => (@arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) word).map (fun length => (length,[1])))
  electionT2EqSourceBlockReturnedOrbit (root : Nat×List Nat) (retained : List (Nat×List Nat)) : Determined(Nat×List Nat, (root.fst,(fun weights => (@arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) (electionT2EqSourceBlockPayloadLoop root.fst retained root.snd)))
  sortedMassValues (weights : List Nat) : Determined(List Nat, (fun weights => (@arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) (uniqueMassValues weights))
  standaloneUnlabeledGamma (period largest : Nat) (selected : List Nat) : Determined(List Nat, (fun weights => (@arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) (largest / period :: selected.map (fun length => length / period)))
  cOrdinaryPrimitive : {program : ∀ (period : Nat) (word : List Nat), Int //
    ∀ period word, program period word = (fun period word => (@arithmeticPrefix.arithmeticPrefix.electionOrdinaryPrimitive period word).val) period word}
  distribution (n j : Nat) : Determined(Nat, Nat.card {E : Fin n → Fin n → Prop // Strong E ∧ Loopless E ∧ (fun {n} E => (@arithmeticPrefix.headers n E).val) E = j})
  electionStrong (mode : ElectionMode) : Determined(Nat → Nat, ElectionMode.casesOn (motive := fun _ => Nat → Nat) mode (fun n => (@arithmeticPrefix.somewhere n).val) (fun n => (@arithmeticPrefix.everywhere n).val))
  electionValidPrimitive (mode : ElectionMode) (word : List Nat) : Determined(Int, if positive : ∀ d ∈ word, 0 < d then
      ((fun {V} mode action => (@arithmeticPrefix.electionStrongPhysical V mode action).val) mode
        (numericCycleProfilePermutation (standaloneUnlabeledWordProfile word positive)) : Int)
    else 0)
  fixedRootFactor {V : Type} [fieldInstance1 : Finite V] (weight : V → Nat) (allowed : V → Prop) (root : V) : Determined(Nat, if Nat.card V=1 then 1 else (2^weight root-1) *
      populationSum (fun v : {v : V // allowed v} => 2^weight v.val-1) ^ (Nat.card V-2) *
        2^((fun {V} [fieldInstance1 : Finite V] weight allowed => (@arithmeticPrefix.retainedMass V fieldInstance1 weight allowed).val) weight allowed-weight root))
  flatFanMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b : V) (different : b≠a) (observe : V → Nat) : Determined(Nat, capacity a^(Nat.card V-1) *
      populationProduct (fun v : {v : V // v≠a} => capacity v.val) *
      (fun {V} [fieldInstance1 : Finite V] root fallback observe => (@arithmeticPrefix.fanEndpoint V fieldInstance1 root fallback observe).val) (⟨b,different⟩ : {v : V // v≠a}) (observe b) (fun v => observe v.val))
  gammaMinor {n : Nat} (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))) (row column : Fin n) : Determined(Int, (parents.map (fun parent =>
      if parent.val = row.val+1 then 0 else
        (if column = row then ((fun parent childPeriod => (@arithmeticPrefix.gammaParentWeight parent childPeriod).val) (nodes parent) (nodes row.succ).fst : Int) else 0) -
        (if column.val+1 = parent.val then ((fun parent childPeriod => (@arithmeticPrefix.gammaParentWeight parent childPeriod).val) (nodes parent) (nodes row.succ).fst : Int) else 0))).sum)
  gammaPhysicalCensus {V : Type} [fieldInstance1 : Finite V] (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat) : Determined(Int, populationSum (fun graph : GammaFixedGraph action =>
      ((populationProduct (fun orbit : PermutationOrbit (action.product action) =>
        (fun {V} action gamma graph orbit => (@arithmeticPrefix.gammaCrossingFactor V action gamma graph orbit).val) action gamma graph orbit) : Nat) : Int)))
  gammaPhysicalCycle {V : Type} [fieldInstance1 : Finite V] (action : LabelIso V V) (base : V) (gamma : PermutationOrbit action → List Nat) : Determined(Int, if 2 ≤ Nat.card V ∧ (∀ orbit, gammaPeriod action orbit =
        gammaPeriod action (permutationOrbitOf action base)) then
      ((fun n => (@arithmeticPrefix.arithmeticPrefix.electionAVBlockPhi n).val) (gammaPeriod action (permutationOrbitOf action base)) *
        (Nat.card (PermutationOrbit action) - 1).factorial *
        (gammaPeriod action (permutationOrbitOf action base)) ^
          (Nat.card (PermutationOrbit action) - 1) *
        populationProduct (fun orbit : PermutationOrbit action => 2 ^ (gamma orbit).length - 1) : Nat)
    else 0)
  gammaTreeWeight {V : Type} [fieldInstance1 : Finite V] (nodes : V → GammaNode) (root : V) (parent : V → V) : Determined(Nat, populationProduct (fun child : {v : V // v ≠ root} =>
      (fun parent childPeriod => (@arithmeticPrefix.gammaParentWeight parent childPeriod).val) (nodes (parent child.val)) (nodes child.val).fst))
  headerMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) : Determined(Nat, populationSum (fun graph : SomewhereStrongGraph V => (fun {V} [fieldInstance1 : Finite V] capacity E => (@arithmeticPrefix.massWeight V fieldInstance1 capacity E).val) capacity graph.val.val))
  ordinaryKernel (n : Nat) : Determined(Int, n * (arithmeticPrefix.strongRoot.val) n)
  partitionCapacity {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (block : Quotient partition) : Determined(Nat, 2^(fun {V} [fieldInstance1 : Finite V] weight allowed => (@arithmeticPrefix.retainedMass V fieldInstance1 weight allowed).val) (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val)-1)
  predecessorMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b p : V) : Determined(Nat, populationSum (fun graph : TwoRootTerminalGraph V a b =>
      if graph.val p a then (fun {V} [fieldInstance1 : Finite V] capacity E => (@arithmeticPrefix.massWeight V fieldInstance1 capacity E).val) capacity graph.val else 0))

structure PublicationArithmeticData4 where
  arithmeticPrefix : PublicationArithmeticData3
  terminalMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b : V) : Determined(Nat, populationSum (fun graph : {E : V → V → Prop // TwoRootTerminal E a b} => (fun {V} [fieldInstance1 : Finite V] capacity E => (@arithmeticPrefix.arithmeticPrefix.massWeight V fieldInstance1 capacity E).val) capacity graph.val))
  twoRootMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b : V) : Determined(Nat, populationSum (fun graph : TwoHeaderStrongGraph V a b => (fun {V} [fieldInstance1 : Finite V] capacity E => (@arithmeticPrefix.arithmeticPrefix.massWeight V fieldInstance1 capacity E).val) capacity graph.val))
  unsignedBlock {V : Type} [fieldInstance1 : Finite V] (weight : V → Nat) (allowed : V → Prop) : Determined(Nat, if Nat.card V=1 then Nat.card {v : V // allowed v} else
      populationSum (fun v : {v : V // allowed v} => 2^weight v.val-1) ^ (Nat.card V-2) *
        populationSum (fun v : {v : V // allowed v} =>
          (2^weight v.val-1)*2^((fun {V} [fieldInstance1 : Finite V] weight allowed => (@arithmeticPrefix.arithmeticPrefix.retainedMass V fieldInstance1 weight allowed).val) weight allowed-weight v.val)))
  compactMassRemainder (weights selected : List Nat) : Determined(List Nat, (fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) ((fun {C} labels mass counts => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.expandMassHistogram C labels mass counts).val) ((fun weights => (@arithmeticPrefix.sortedMassValues weights).val) weights) id
      (fun w => weights.count w - selected.count w)))
  electionT2PhysicalChoiceReturnedKey {N : Type} (vertices : FiniteListing N) (nodes : N→ Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) : Determined(Nat×List Nat, (fun root retained => (@arithmeticPrefix.electionT2EqSourceBlockReturnedOrbit root retained).val) (nodes data.fst) ((fun {N} vertices nodes data => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionT2PhysicalChoiceRetainedWord N vertices nodes data).val) vertices nodes data))
  massCounterRows (weights : List Nat) : Determined(List (Nat × Nat), ((fun weights => (@arithmeticPrefix.sortedMassValues weights).val) weights).map (fun w => (w, weights.count w)))
  bareEveryWordFraction : {program : ∀ (word : List Nat), Rat //
    ∀ word, (program word).num = (fun mode word => (@arithmeticPrefix.electionValidPrimitive mode word).val) .every word ∧
        (program word).den = 1}
  closedFanTotal : {program : ∀ {V : Type} [Finite V] (capacity : V → Nat) (a b : V), Nat //
    ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
        program capacity a b = (fun {V} [fieldInstance1 : Finite V] capacity a b => (@terminalMass V fieldInstance1 capacity a b).val) capacity a b}
  closedTwoHeaderMass : {program : ∀ (first second : Nat) (weights : List Nat), Nat //
    ∀ first second weights, program first second weights =
        (fun {V} [fieldInstance1 : Finite V] capacity a b => (@twoRootMass V fieldInstance1 capacity a b).val) (fun v => 2^((fun first second weights => (@arithmeticPrefix.arithmeticPrefix.twoHeaderMassCoordinates first second weights).val) first second weights v)-1) none (some none)}
  correctionKernel (mode : ElectionMode) (n : Nat) : Determined(Int, ((fun mode => (@arithmeticPrefix.electionStrong mode).val) mode n : Int) - (fun n => (@arithmeticPrefix.ordinaryKernel n).val) n)
  fanBlockMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) {a b : V} (block : AnchoredBlock V a b) (observe : V → Nat) : Determined(Nat, let outside := {v : V // ¬block.val v}
    let first : outside := ⟨a,block.property.1⟩
    capacity a^Nat.card outside *
      populationProduct (fun v : {v : outside // v≠first} => capacity v.val.val) *
      populationSum (fun entry : {v : V // block.val v} =>
        populationSum (fun p : {v : V // block.val v} =>
          (fun {V} [fieldInstance1 : Finite V] capacity a b p => (@arithmeticPrefix.predecessorMass V fieldInstance1 capacity a b p).val) (fun v : {v : V // block.val v} => capacity v.val)
            entry ⟨b,block.property.2⟩ p *
          (fun {V} [fieldInstance1 : Finite V] root fallback observe => (@arithmeticPrefix.arithmeticPrefix.fanEndpoint V fieldInstance1 root fallback observe).val) first (capacity entry.val*observe entry.val+capacity p.val*observe p.val)
            (fun v => (capacity entry.val+capacity p.val)*observe v.val))))
  gammaNumericCensus (word : List GammaNode) : Determined(Int,
    if positive : ∀ i : Fin word.length, 0 < (word[i.val]'(arithmetic_census_word_index_lt word i)).fst then
      (fun {V} [fieldInstance1 : Finite V] action gamma => (@arithmeticPrefix.gammaPhysicalCensus V fieldInstance1 action gamma).val)
        (cyclicAtlasPermutation (fun i : Fin word.length => (word[i.val]'(arithmetic_census_word_index_lt word i)).fst) positive)
        (fun orbit => (word[((cyclicAtlasOrbitIndexLabels
          (fun i : Fin word.length => (word[i.val]'(arithmetic_census_word_index_lt word i)).fst) positive).forward orbit).val]'(arithmetic_census_orbit_index_lt word positive orbit)).snd)
    else 0)
  gammaTreeSum {V : Type} [fieldInstance1 : Finite V] (nodes : V → GammaNode) (root : V) (allowed : V → Prop) : Determined(Nat, populationSum (fun tree : GammaTree V root allowed => (fun {V} [fieldInstance1 : Finite V] nodes root parent => (@arithmeticPrefix.gammaTreeWeight V fieldInstance1 nodes root parent).val) nodes root tree.val))
  groupedHeaderMass : {program : ∀ (weights : List Nat), Nat //
    ∀ weights, program weights =
        (fun {V} [fieldInstance1 : Finite V] capacity => (@arithmeticPrefix.headerMass V fieldInstance1 capacity).val) (fun i : Fin weights.length => 2^(weights[i.val]'i.isLt)-1)}
  partitionFactor {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) : Determined(Nat, populationProduct (fun block : Quotient partition =>
      (fun {V} [fieldInstance1 : Finite V] weight allowed => (@unsignedBlock V fieldInstance1 weight allowed).val) (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val)) *
        (fun {V} [fieldInstance1 : Finite V] capacity => (@arithmeticPrefix.headerMass V fieldInstance1 capacity).val) ((fun {V} [fieldInstance1 : Finite V] partition weight allowed block => (@arithmeticPrefix.partitionCapacity V fieldInstance1 partition weight allowed block).val) partition weight allowed))
  protectedBlockFactor {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (a b : V) (block : Quotient partition) : Determined(Nat, populationSum (fun root : ProtectedLocalRoot partition a b block (fun v => allowed v.val) =>
      (fun {V} [fieldInstance1 : Finite V] weight allowed root => (@arithmeticPrefix.fixedRootFactor V fieldInstance1 weight allowed root).val) (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val) root.val))
  retainedSubsetKernel (weights : List Nat) (total : Nat) : Determined(Int, let mass := fun i : Fin weights.length => weights[i.val]'i.isLt
    populationSum (fun allowed : Fin weights.length → Prop =>
      if (fun {V} [fieldInstance1 : Finite V] weight allowed => (@arithmeticPrefix.arithmeticPrefix.retainedMass V fieldInstance1 weight allowed).val) mass allowed=total then
        (-1 : Int)^(weights.length-Nat.card {i : Fin weights.length // allowed i}) *
          ((fun {V} [fieldInstance1 : Finite V] weight allowed => (@unsignedBlock V fieldInstance1 weight allowed).val) mass allowed : Int) else 0))
  standaloneUnlabeledMsSub (word selected : List Nat) : Determined(List Nat, (fun weights selected => (@compactMassRemainder weights selected).val) word selected)

structure PublicationArithmeticData5 where
  arithmeticPrefix : PublicationArithmeticData4
  standaloneUnlabeledMsSubs (word : List Nat) : Determined(List (List Nat), (standaloneUnlabeledCounterSubsets ((fun weights => (@arithmeticPrefix.massCounterRows weights).val) word)).map (fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val))
  bareEveryWordCount (word : List Nat) : Determined(Int, ((arithmeticPrefix.bareEveryWordFraction.val) word).num)
  closedCanonicalTwoHeaderMass (first second : Nat) (weights : List Nat) : Determined(Nat, if first≤second then (arithmeticPrefix.closedTwoHeaderMass.val) first second ((fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) weights)
    else (arithmeticPrefix.closedTwoHeaderMass.val) second first ((fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) weights))
  gammaBlockCoefficient {V : Type} [fieldInstance1 : Finite V] (vertices : FiniteListing V) (nodes : V → GammaNode) (choice : GammaChoice V) : Determined(Int, (-1 : Int) ^ Nat.card {v : {v : V // v ≠ choice.fst} // ¬ choice.snd v} *
      ((fun {V} [fieldInstance1 : Finite V] nodes root allowed => (@arithmeticPrefix.gammaTreeSum V fieldInstance1 nodes root allowed).val) nodes choice.fst (fun v => ¬ (fun {V} choice v => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaExcluded V choice v).val) choice v) : Int) *
        (2 ^ (((fun {N} vertices nodes data => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionT2PhysicalChoiceRetainedWord N vertices nodes data).val) vertices nodes choice).map
          (fun node => node.snd.length)).sum : Nat))
  gammaPartitionWord {I : Type} (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I) (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) : Determined(List GammaNode, (quotientListing cycles partition).elements.map (fun block =>
      (fun {N} vertices nodes data => (@arithmeticPrefix.electionT2PhysicalChoiceReturnedKey N vertices nodes data).val) (partitionBlockListing cycles partition block)
        (fun v => nodes v.val) (choices block)))
  groupedMassKernel : {program : ∀ (weights : List Nat) (total : Nat), Int //
    ∀ weights total, program weights total = (fun weights total => (@arithmeticPrefix.retainedSubsetKernel weights total).val) weights total}
  protectedFactor {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (a b : V) : Determined(Nat, populationProduct ((fun {V} [fieldInstance1 : Finite V] partition weight allowed a b block => (@arithmeticPrefix.protectedBlockFactor V fieldInstance1 partition weight allowed a b block).val) partition weight allowed a b) *
      (fun {V} [fieldInstance1 : Finite V] capacity a b => (@arithmeticPrefix.twoRootMass V fieldInstance1 capacity a b).val) ((fun {V} [fieldInstance1 : Finite V] partition weight allowed block => (@arithmeticPrefix.arithmeticPrefix.partitionCapacity V fieldInstance1 partition weight allowed block).val) partition weight allowed) (Quotient.mk partition a) (Quotient.mk partition b))
  electionAssemblyStep (blocks children : ElectionStock) (word : List Nat) (observe : KeyObservation) : Determined(Int, if word = [] then observe [] else
      (((fun word => (@standaloneUnlabeledMsSubs word).val) word).map (fun selected => if selected = [] then 0 else
        ((fun word selected => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.standaloneUnlabeledMsChoice word selected).val) word selected : Int) *
          blocks selected (fun left => children ((fun word selected => (@arithmeticPrefix.standaloneUnlabeledMsSub word selected).val) word selected) (fun right =>
            (2^(fun left right => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.unrestrictedCycleCross left right).val) selected right : Nat) * observe ((fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) (left++right)))))).sum)
  electionSourceStep (ordinary : Nat → List Nat → Int) (valid : List Nat → Int) (children : ElectionStock) (word : List Nat) (observe : KeyObservation) : Determined(Int, if word = [] then -observe [] else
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
            marked * children ((fun word selected => (@arithmeticPrefix.standaloneUnlabeledMsSub word selected).val) previous selected) observe))).sum else 0)).sum)
  gammaPartitionCensus {V : Type} [fieldInstance1 : Finite V] (vertices : FiniteListing V) (nodes : V → GammaNode) (partition : Setoid V) (observe : List GammaNode → Int) : Determined(Int, populationSum (fun choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block) =>
      populationProduct (fun block : Quotient partition =>
        (fun {V} [fieldInstance1 : Finite V] vertices nodes choice => (@gammaBlockCoefficient V fieldInstance1 vertices nodes choice).val) (partitionBlockListing vertices partition block)
          (fun v => nodes v.val) (choices block)) *
        observe ((quotientListing vertices partition).elements.map (fun block =>
          (fun {N} vertices nodes data => (@arithmeticPrefix.electionT2PhysicalChoiceReturnedKey N vertices nodes data).val) (partitionBlockListing vertices partition block)
            (fun v => nodes v.val) (choices block)))))
  gammaInverseSum {I : Type} [fieldInstance1 : Finite I] (cycles : FiniteListing I) (nodes : I → GammaNode) (lookup : List GammaNode → Int) : Determined(Int, populationSum (fun partition : {P : Setoid I // P ≠ discretePartition I} =>
      (-1 : Int) ^ (Nat.card I - Nat.card (Quotient partition.val) + 1) *
        (fun {V} [fieldInstance1 : Finite V] vertices nodes partition observe => (@gammaPartitionCensus V fieldInstance1 vertices nodes partition observe).val) cycles nodes partition.val lookup))
  sccPrograms : {program : ((Nat → List Nat → Int) → (List Nat → Int) → ElectionStock) ×
    ((Nat → List Nat → Int) → (List Nat → Int) → ElectionStock) //
    (∀ ordinary valid word observe, program.1 ordinary valid word observe =
      (fun ordinary valid children word observe => (@electionSourceStep ordinary valid children word observe).val) ordinary valid (fun child observation =>
        if child.sum < word.sum then program.1 ordinary valid child observation else 0) word observe) ∧
    (∀ ordinary valid word observe, program.2 ordinary valid word observe =
      (fun blocks children word observe => (@electionAssemblyStep blocks children word observe).val) (program.1 ordinary valid) (fun child observation =>
        if child.sum < word.sum then program.2 ordinary valid child observation else 0) word observe)}
  electionFixedFunctional (ordinary : Nat → List Nat → Int) (valid : List Nat → Int) (word : List Nat) : Determined(Int, (sccPrograms.val.2) ordinary valid word (fun _ => 1))
  gammaCompilerStep (word : List GammaNode) (previous : GammaEarlier word) : Determined(Int,
    if positive : ∀ i : Fin word.length, 0 < (word[i.val]'(arithmetic_census_word_index_lt word i)).fst then
      let sizes := fun i : Fin word.length => (word[i.val]'(arithmetic_census_word_index_lt word i)).fst
      let vertices := cyclicAtlasVertexListing (finListing word.length) sizes
      let action := cyclicAtlasPermutation sizes positive
      let payload := fun orbit => (word[((cyclicAtlasOrbitIndexLabels sizes positive).forward orbit).val]'(arithmetic_census_orbit_index_lt word positive orbit)).snd
      match vertices.elements with
      | [] => 0
      | base :: rest => if rest = [] then 1 else
        (-1 : Int) ^ (Nat.card (PermutationOrbit action) + 1) * (fun {V} [fieldInstance1 : Finite V] action base gamma => (@arithmeticPrefix.arithmeticPrefix.gammaPhysicalCycle V fieldInstance1 action base gamma).val) action base payload +
          (fun {I} [fieldInstance1 : Finite I] cycles nodes lookup => (@gammaInverseSum I fieldInstance1 cycles nodes lookup).val) (permutationOrbitListing vertices action)
            (fun orbit => (gammaPeriod action orbit, payload orbit))
            (fun next => if smaller : next.length < word.length then previous next smaller else 0)
    else 0)
  gammaCompiler : {program : List GammaNode → Int //
    ∀ word, program word = (fun word previous => (@gammaCompilerStep word previous).val) word (fun next smaller => program next)}
  compiledSomePrimitive (word : List Nat) : Determined(Int, if ∀ d ∈ word, 0 < d then (gammaCompiler.val) ((fun word => (@arithmeticPrefix.arithmeticPrefix.electionT2EqInitial word).val) word) else 0)
  electionPrimitiveCompiler : Determined(ElectionMode → List Nat → Int, fun
  | .some => (fun word => (@compiledSomePrimitive word).val)
    | .every => (fun word => (@bareEveryWordCount word).val))
  electionModeFixed (mode : ElectionMode) (word : List Nat) : Determined(Int, (fun ordinary valid word => (@electionFixedFunctional ordinary valid word).val) (arithmeticPrefix.arithmeticPrefix.cOrdinaryPrimitive.val) ((electionPrimitiveCompiler.val) mode) word)

structure PublicationArithmeticData6 where
  arithmeticPrefix : PublicationArithmeticData5
  electionModeNumerator (mode : ElectionMode) (loops : Bool) (n : Nat) : Determined(Int, populationSum (fun parts : CyclePartition n =>
      let profile := cyclePartitionNumericProfile n parts
      (((fun profile => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticCycleClassWeight profile).val) profile *
        2^(if loops then ((fun profile => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.unrestrictedCycleProfileWord profile).val) profile).length else 0) : Nat) : Int) *
        (fun mode word => (@arithmeticPrefix.electionModeFixed mode word).val) mode ((fun profile => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.unrestrictedCycleProfileWord profile).val) profile)))

def arithmeticData : PublicationArithmeticData6 := by sorry

theorem cyclic_permutation_program (size : Nat) [NeZero size] (positive : 0 < size) :
  (cyclicPermutation size positive).forward = (fun v => v + 1) ∧
  (cyclicPermutation size positive).backward = (fun v => v - 1) := by sorry

theorem election_mode_program {V : Type u} (E : V → V → Prop) :
  ElectionModeValid .some E = SomeElectionReducible E ∧ ElectionModeValid .every E = EveryElectionReducible E := by sorry

theorem factorial_program : Factorial = Nat.factorial := by sorry

theorem arithmetic_data_unique (candidate : PublicationArithmeticData6) :
  candidate = arithmeticData := by sorry

abbrev Values.data1 := arithmeticData.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix
abbrev Values.data2 := arithmeticData.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix
abbrev Values.data3 := arithmeticData.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix
abbrev Values.data4 := arithmeticData.arithmeticPrefix.arithmeticPrefix
abbrev Values.data5 := arithmeticData.arithmeticPrefix
abbrev Values.data6 := arithmeticData

abbrev Values.NonSourceElectionRegions := fun {V} E => (@Values.data2.NonSourceElectionRegions V E).val
abbrev Values.moment := fun n s => (@Values.data2.moment n s).val
abbrev Values.distribution := fun n j => (@Values.data3.distribution n j).val
abbrev Values.headers := fun {n} E => (@Values.data2.headers n E).val
abbrev Values.somewhere := fun n => (@Values.data2.somewhere n).val
abbrev Values.strongRoot := Values.data2.strongRoot.val
abbrev Values.everywhere := fun n => (@Values.data2.everywhere n).val
abbrev Values.ordinaryKernel := fun n => (@Values.data3.ordinaryKernel n).val
abbrev Values.correctionKernel := fun mode n => (@Values.data4.correctionKernel mode n).val
abbrev Values.headerMass := fun {V} [fieldInstance1 : Finite V] capacity => (@Values.data3.headerMass V fieldInstance1 capacity).val
abbrev Values.partitionSign := fun {V} partition => (@Values.data2.partitionSign V partition).val
abbrev Values.partitionFactor := fun {V} [fieldInstance1 : Finite V] partition weight allowed => (@Values.data4.partitionFactor V fieldInstance1 partition weight allowed).val
abbrev Values.gammaPhysicalCensus := fun {V} [fieldInstance1 : Finite V] action gamma => (@Values.data3.gammaPhysicalCensus V fieldInstance1 action gamma).val
abbrev Values.gammaPhysicalCycle := fun {V} [fieldInstance1 : Finite V] action base gamma => (@Values.data3.gammaPhysicalCycle V fieldInstance1 action base gamma).val
abbrev Values.gammaInverseSum := fun {I} [fieldInstance1 : Finite I] cycles nodes lookup => (@Values.data5.gammaInverseSum I fieldInstance1 cycles nodes lookup).val
abbrev Values.gammaNumericCensus := fun word => (@Values.data4.gammaNumericCensus word).val
abbrev Values.gammaPartitionWord := fun {I} cycles nodes partition choices => (@Values.data5.gammaPartitionWord I cycles nodes partition choices).val
abbrev Values.standardGammaDeterminant := fun {V} [fieldInstance1 : Finite V] matrix => (@Values.data2.standardGammaDeterminant V fieldInstance1 matrix).val
abbrev Values.gammaMinor := fun {n} nodes parents row column => (@Values.data3.gammaMinor n nodes parents row column).val
abbrev Values.gammaTreeSum := fun {V} [fieldInstance1 : Finite V] nodes root allowed => (@Values.data4.gammaTreeSum V fieldInstance1 nodes root allowed).val
abbrev Values.GammaWordValid := fun word => (@Values.data1.GammaWordValid word).val
abbrev Values.gammaCompiler := Values.data5.gammaCompiler.val
abbrev Values.electionValidPrimitive := fun mode word => (@Values.data3.electionValidPrimitive mode word).val
abbrev Values.electionPrimitiveCompiler := Values.data5.electionPrimitiveCompiler.val
abbrev Values.electionModeFixed := fun mode word => (@Values.data5.electionModeFixed mode word).val
abbrev Values.unrestrictedCycleProfileWord := fun profile => (@Values.data1.unrestrictedCycleProfileWord profile).val
abbrev Values.electionModeNumerator := fun mode loops n => (@Values.data6.electionModeNumerator mode loops n).val
abbrev Values.electionPhysicalOrbitNumber := fun mode loops n => (@Values.data2.electionPhysicalOrbitNumber mode loops n).val
abbrev Values.groupedMassKernel := Values.data5.groupedMassKernel.val
abbrev Values.groupedHeaderMass := Values.data4.groupedHeaderMass.val
abbrev Values.ExactlyOnePredecessor := fun {V} E v => (@Values.data1.ExactlyOnePredecessor V E v).val
abbrev Values.ExactlyTwoPredecessors := fun {V} E v => (@Values.data1.ExactlyTwoPredecessors V E v).val
abbrev Values.predecessorMass := fun {V} [fieldInstance1 : Finite V] capacity a b p => (@Values.data3.predecessorMass V fieldInstance1 capacity a b p).val
abbrev Values.flatFanMass := fun {V} [fieldInstance1 : Finite V] capacity a b different observe => (@Values.data3.flatFanMass V fieldInstance1 capacity a b different observe).val
abbrev Values.fanBlockMass := fun {V} [fieldInstance1 : Finite V] capacity {a b} block observe => (@Values.data4.fanBlockMass V fieldInstance1 capacity a b block observe).val
abbrev Values.terminalMass := fun {V} [fieldInstance1 : Finite V] capacity a b => (@Values.data4.terminalMass V fieldInstance1 capacity a b).val
abbrev Values.closedCanonicalTwoHeaderMass := fun first second weights => (@Values.data5.closedCanonicalTwoHeaderMass first second weights).val
abbrev Values.twoRootMass := fun {V} [fieldInstance1 : Finite V] capacity a b => (@Values.data4.twoRootMass V fieldInstance1 capacity a b).val
abbrev Values.protectedFactor := fun {V} [fieldInstance1 : Finite V] partition weight allowed a b => (@Values.data5.protectedFactor V fieldInstance1 partition weight allowed a b).val
abbrev Values.electionT2ActualRetainedNonrootWord := fun {N} vertices root excluded => (@Values.data1.electionT2ActualRetainedNonrootWord N vertices root excluded).val
abbrev Values.gammaExcluded := fun {V} choice v => (@Values.data2.gammaExcluded V choice v).val
abbrev Values.electionT2ActualExcludedWord := fun {N} vertices excluded => (@Values.data1.electionT2ActualExcludedWord N vertices excluded).val
abbrev Values.electionT2EqSourceTreeTupleNodes := fun root retained excluded => (@Values.data1.electionT2EqSourceTreeTupleNodes root retained excluded).val

theorem publication_some_components : ∀ n (E : Fin n → Fin n → Prop), SomeElectionReducible E ↔
    Values.NonSourceElectionRegions E ∧
      ∀ C : SourceComponent E, ∃ h, T1T2Collapse (componentRelation E C.val) h := by sorry

theorem publication_every_components : ∀ n (E : Fin n → Fin n → Prop), EveryElectionReducible E ↔
    Values.NonSourceElectionRegions E ∧
      ∀ C : SourceComponent E, ∀ h, T1T2Collapse (componentRelation E C.val) h := by sorry

theorem publication_moments_binomial : ∀ n s, s ≤ n → n.choose s * Values.moment n s =
    ∑ j ∈ Finset.range (n+1), j.choose s * Values.distribution n j := by sorry

theorem publication_moments_inversion : ∀ n j, j ≤ n → (Values.distribution n j : Int) =
    ∑ t ∈ Finset.range (n-j+1), (-1 : Int)^t * ((j+t).choose j : Int) *
      (n.choose (j+t) : Int) * (Values.moment n (j+t) : Int) := by sorry

theorem publication_moments_no_single_header : ∀ n, 2 ≤ n → ∀ E : Fin n → Fin n → Prop, Strong E → Values.headers E ≠ 1 := by sorry

theorem publication_moments_singleton_class_empty : ∀ n, 2 ≤ n → Values.distribution n 1 = 0 := by sorry

theorem publication_moments_somewhere_count : ∀ n, (Values.somewhere n : Int) = ∑ t ∈ Finset.range n,
    (-1 : Int)^(t+2) * (n.choose (t+1) : Int) * (Values.moment n (t+1) : Int) := by sorry

theorem publication_moments_one_root : ∀ n, 1 ≤ n → Values.moment n 1 = Values.strongRoot n := by sorry

theorem publication_moments_all_roots : ∀ n, Values.moment n n = Values.everywhere n := by sorry

theorem publication_moments_everywhere_class : ∀ n, Values.everywhere n = Values.distribution n n := by sorry

theorem publication_moments_total : ∀ n, (∑ j ∈ Finset.range (n+1), Values.distribution n j) = strong n := by sorry

theorem publication_labeled_elections : ∀ mode, ∃ B D : Nat → Nat → Nat → Int, (∀ ku km, B 0 ku km = if ku=0 ∧ km=0 then 1 else 0) ∧
(∀ n ku km, n < ku+km → B n ku km = 0) ∧
(∀ n, B (n+1) 0 0 = 0) ∧
(∀ n ku km, B (n+1) ku km = ∑ i ∈ Finset.range (n+1), (n.choose i : Int) *
    ((if 0 < ku then Values.ordinaryKernel (i+1) * B (n-i) (ku-1) km else 0) +
     (if 0 < km then Values.correctionKernel mode (i+1) * B (n-i) ku (km-1) else 0))) ∧
(∀ ku km, D 0 ku km = if ku=0 ∧ km=0 then 1 else 0) ∧
(∀ n ku km, n < ku+km → D n ku km = 0) ∧
(∀ n, D (n+1) 0 0 = 0) ∧
(∀ n ku km, ku ≤ n+1 → km ≤ n+1 → D (n+1) ku km =
    ∑ a ∈ Finset.range (ku+1), ∑ b ∈ Finset.range (km+1), ∑ i ∈ Finset.range (n+1),
      (if a+b=0 then 0 else (-1 : Int)^(a+b+1)) * ((n+1).choose (i+1) : Int) *
      B (i+1) a b * (2^((i+1)*(ku-a)) : Nat) * D (n-i) (ku-a) (km-b)) ∧
(∀ n, (election mode n : Int) =
    ∑ ku ∈ Finset.range (n+1), ∑ km ∈ Finset.range (n+1), D n ku km) := by sorry

theorem publication_mass_recurrence : ∀ (V : Type) [Finite V] (_base : V) (weight : V → Nat), 2 ≤ Nat.card V →
    (Values.headerMass (fun v => 2^weight v-1) : Int) =
      (-1 : Int)^(Nat.card V+1) *
        ((Nat.card V-1).factorial * populationProduct (fun v => 2^weight v-1) : Nat) +
      populationSum (fun partition : Setoid V => Values.partitionSign partition *
        populationSum (fun allowed : V → Prop => (-1 : Int)^(Nat.card V-Nat.card {v : V // allowed v}) *
          (Values.partitionFactor partition weight allowed : Int))) := by sorry

theorem publication_mass_recurrence_decreases : ∀ (V : Type) [Finite V] (partition : Setoid V), Values.partitionSign partition≠0 →
    Nat.card (Quotient partition)<Nat.card V := by sorry

theorem publication_mass_recurrence_singleton : ∀ (V : Type) [Finite V], Nat.card V=1 → ∀ capacity : V → Nat, Values.headerMass capacity=1 := by sorry

theorem publication_mass_recurrence_unit : ∀ n, Values.headerMass (fun _ : Fin n => 1)=Values.somewhere n := by sorry

theorem publication_gamma_recurrence : ∀ (V : Type) [Finite V] (vertices : FiniteListing V) (base : V)
    (action : LabelIso V V), 2 ≤ Nat.card V → ∀ gamma : PermutationOrbit action → List Nat,
    (∀ orbit d, d ∈ gamma orbit → 0 < d) →
    Values.gammaPhysicalCensus action gamma =
      (-1 : Int) ^ (Nat.card (PermutationOrbit action) + 1) * Values.gammaPhysicalCycle action base gamma +
      Values.gammaInverseSum (permutationOrbitListing vertices action)
        (fun orbit => (gammaPeriod action orbit, gamma orbit)) Values.gammaNumericCensus := by sorry

theorem publication_gamma_decreases : ∀ (I : Type) [Finite I] (cycles : FiniteListing I) (nodes : I → GammaNode)
    (partition : Setoid I), partition ≠ discretePartition I →
    ∀ choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block),
      (Values.gammaPartitionWord cycles nodes partition choices).length < Nat.card I := by sorry

theorem publication_determinant : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    let determinant := Values.standardGammaDeterminant (Values.gammaMinor nodes parents)
    determinant = (Values.gammaTreeSum nodes (0 : Fin (n+1)) (fun v => v ∈ parents) : Int) ∧
    0 ≤ determinant ∧
    ((∃ v, ¬ (nodes 0).fst ∣ (nodes v).fst) → determinant = 0) := by sorry

theorem publication_producers_gamma : ∀ word, Values.GammaWordValid word → Values.gammaCompiler word = Values.gammaNumericCensus word := by sorry

theorem publication_producers_primitive : ∀ mode word, Values.electionPrimitiveCompiler mode word = Values.electionValidPrimitive mode word := by sorry

theorem publication_producers_fixed : ∀ mode (V : Type) [Finite V] (action : LabelIso V V),
    Values.electionModeFixed mode (Values.unrestrictedCycleProfileWord (orbitProfile action)) =
      (Nat.card (FixedElectionGraph mode action) : Int) := by sorry

theorem publication_producers_classes : ∀ mode n loops, Values.electionModeNumerator mode loops n =
    ((Values.electionPhysicalOrbitNumber mode loops n * n.factorial : Nat) : Int) := by sorry

theorem publication_mass_unit : ∀ n, Values.groupedHeaderMass (List.replicate n 1) = Values.somewhere n := by sorry

theorem publication_terminal_fan_structure : ∀ n (E : Fin n → Fin n → Prop) a b, TwoRootTerminal E a b →
    Values.ExactlyOnePredecessor E a ∧ Values.ExactlyOnePredecessor E b ∧
    (∀ v, v ≠ a → v ≠ b → Values.ExactlyTwoPredecessors E v) ∧ (∀ root, T1T2Collapse E root) := by sorry

theorem publication_terminal_fan_count : ∀ n (a b : Fin n), b ≠ a →
    Nat.card {E : Fin n → Fin n → Prop // TwoRootTerminal E a b} =
      (n-2).factorial * 3^(n-2) := by sorry

theorem publication_terminal_fans_recurrence : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b p : V) (different : b≠a),
    Values.predecessorMass capacity a b p = Values.flatFanMass capacity a b different (fun v => @ite Nat (v=p) (Classical.propDecidable (v=p)) 1 0) +
      populationSum (fun block : AnchoredBlock V a b =>
        Values.fanBlockMass capacity block (fun v => @ite Nat (v=p) (Classical.propDecidable (v=p)) 1 0)) := by sorry

theorem publication_terminal_fans_decreases : ∀ (V : Type) [Finite V] (a b : V) (block : AnchoredBlock V a b),
    Nat.card {v : V // block.val v}<Nat.card V := by sorry

theorem publication_terminal_fans_total : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
    populationSum (fun p => Values.predecessorMass capacity a b p)=Values.terminalMass capacity a b := by sorry

theorem publication_two_all_labels : ∀ (V : Type) [Finite V] (mass : V → Nat) (a b : V), a≠b →
    Values.closedCanonicalTwoHeaderMass (mass a) (mass b)
      ((ordinaryTwoMarkListing (ordinaryListing V) a b).elements.map (fun v => mass v.val)) =
      Values.twoRootMass (fun v => 2^(mass v)-1) a b := by sorry

theorem publication_two_second_moment : ∀ n, 2≤n →
    Values.closedCanonicalTwoHeaderMass 1 1 (List.replicate (n-2) 1) = Values.moment n 2 := by sorry

theorem publication_two_root_recurrence : ∀ (V : Type) [Finite V] (weight : V → Nat) (a b : V), a≠b →
    (Values.twoRootMass (fun v => 2^weight v-1) a b : Int) =
      (Values.terminalMass (fun v => 2^weight v-1) a b : Int) +
      populationSum (fun partition : Setoid V => Values.partitionSign partition *
        populationSum (fun allowed : V → Prop => (-1 : Int)^(Nat.card V-Nat.card {v : V // allowed v}) *
          (Values.protectedFactor partition weight allowed a b : Int))) := by sorry

theorem publication_gamma_matrix_tree_determinant : ∀ {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V)
    (periods : ∀ v, 0 < (nodes v).fst) (payloads : ∀ v d, d ∈ (nodes v).snd → 0 < d), let retained := (Values.electionT2ActualRetainedNonrootWord vertices choice.fst (Values.gammaExcluded choice)).map nodes
    let absent := (Values.electionT2ActualExcludedWord vertices (Values.gammaExcluded choice)).map nodes
    Values.standardGammaDeterminant
      (Values.gammaMinor (Values.electionT2EqSourceTreeTupleNodes (nodes choice.fst) retained absent)
        ((List.finRange (retained.length+absent.length+1)).take (retained.length+1)))=
      (Values.gammaTreeSum nodes choice.fst (fun v => ¬Values.gammaExcluded choice v) : Int) := by sorry

theorem publication_gamma_unit_census : ∀ {V : Type} [Finite V] (action : LabelIso V V), Values.gammaPhysicalCensus action (fun _ => [1]) = (Nat.card (GammaFixedGraph action) : Int) := by sorry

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
