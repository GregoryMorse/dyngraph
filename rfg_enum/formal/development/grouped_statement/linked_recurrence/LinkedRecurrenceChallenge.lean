module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
section
universe u
variable {V : Type u}
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v


def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def sortedMassList (weights : List Nat) : List Nat :=
  weights.mergeSort (fun a b => decide (a ≤ b))

end

section

abbrev MassValueClass (weights : List Nat) := {w : Nat // w ∈ weights}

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

theorem mem_sorted_mass_values {w : Nat} (weights : List Nat) :
    w ∈ sortedMassValues weights ↔ w ∈ weights := by sorry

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
universe u w
variable {V : Type u} {W : Type w}
def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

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

def StrongSimpleGraph (V : Type u) := {E : V → V → Prop // Strong E ∧ Loopless E}

def SomewhereStrongGraph (V : Type u) :=
  {graph : StrongSimpleGraph V // ∃ h, T1T2Collapse graph.val h}

inductive ElectionMode where
  | some
  | every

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
universe u w
variable {V : Type u} {W : Type w}
structure LabelIso (V : Type u) (W : Type w) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w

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

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

end

section
universe u
def numericCycleProfileWeight (profile : NumericCycleProfile) : Nat :=
  ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum

end

section

def electionAVBlockPhi (n : Nat) : Nat :=
  ((List.range n).map (fun index=>if Nat.gcd (index+1) n=1 then 1 else 0)).sum

end

section
universe u w
variable {A : Type u} {B : A → Type w}
def listSigma (xs : List A) (values : ∀ a, List (B a)) : List (Sigma B) :=
  xs.flatMap (fun a => (values a).map (fun b => ⟨a, b⟩))

end

section
universe u
variable {V : Type u}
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
def electionRelationFixed (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b,E a b ↔ E (permutation.forward a) (permutation.forward b)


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
def Binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => Binomial n k + Binomial n (k + 1)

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
universe u w
variable {V : Type u} {W : Type w}
structure GraphIso (E : V → V → Prop) (F : W → W → Prop) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w
  edge_iff : ∀ a b, E a b ↔ F (forward a) (forward b)

def PermutationStep (permutation : LabelIso V V) (a b : V) : Prop :=
  b = permutation.forward a ∨ a = permutation.forward b

def SamePermutationOrbit (permutation : LabelIso V V) (a b : V) : Prop :=
  Reach (PermutationStep permutation) a b

end

section
universe u
variable {V : Type u}
def arithmeticCycleClassWeight (profile : NumericCycleProfile) : Nat :=
  Factorial (numericCycleProfileWeight profile) / numericCycleCentralizerFactor profile

end

section
universe u w
variable {V : Type u} {W : Type w}
def PartitionOneCell (R : Setoid V) : Prop := ∃ a, ∀ b, R.r b a

end

section
universe u
variable {V : Type u}
def inducedRelation (E : V → V → Prop) (S : V → Prop)
    (a b : {v : V // S v}) : Prop := E a.val b.val

abbrev PartitionBlock (partition : Setoid V) (block : Quotient partition) :=
  {v : V // Quotient.mk partition v = block}

end

section
universe u w
variable {V : Type u} {W : Type w}
def HasUnpointedHeader (E : V → V → Prop) : Prop := ∃ root, T1T2Collapse E root

end

section
universe u
variable {V : Type u}
abbrev SimpleCoreFamily (Q : (V → V → Prop) → Prop) :=
  {E : V → V → Prop // Loopless E ∧ Q E}

def PartitionCross (E : V → V → Prop) (R : Setoid V) (a b : V) : Prop :=
  ¬ R.r a b ∧ ∃ x y, R.r x a ∧ R.r y b ∧ E x y

def PartitionEligible (E : V → V → Prop) (R : Setoid V) (p v : V) : Prop :=
  PartitionCross E R p v ∧ ∀ x, PartitionCross E R x v → R.r x p

end

section
universe u w
variable {V : Type u} {A : Type w}
def PartitionNormal (E : V → V → Prop) (R : Setoid V) : Prop :=
  ∀ p v, ¬ PartitionEligible E R p v

end

section
universe u w
variable {V : Type u} {W : Type w}
def discretePartition (V : Type u) : Setoid V where
  r := Eq
  iseqv := ⟨Eq.refl, Eq.symm, Eq.trans⟩

end

section
universe u w
variable {A : Type u} {B : Type w}
noncomputable def uniqueList (xs : List A) : List A := by
  classical
  exact xs.foldr (fun a tail => if a ∈ tail then tail else a :: tail) []

theorem uniqueList_nodup (xs : List A) : (uniqueList xs).Nodup := by sorry

end

section
universe u
variable {V : Type u}
noncomputable def subtypeVertices (S : V → Prop) (vertices : List V) :
    List {v : V // S v} := by
  classical
  exact vertices.filterMap (fun v => if h : S v then some ⟨v, h⟩ else none)

end

section
universe u w
variable {V : Type u} {W : Type w}
abbrev RootComplement (a : V) := {v : V // v ≠ a}

end

section

abbrev ElectionT2PhysicalRootRetainedChoice (N : Type) :=
  Sigma (fun root : N => RootComplement root→Prop)


def electionT2EqSourceBlockPayloadLoop (rootPeriod : Nat) : List (Nat×List Nat)→List Nat→List Nat
  | [],payload => payload
  | node::rest,payload => electionT2EqSourceBlockPayloadLoop rootPeriod rest
      (payload++node.snd.map (fun gamma => (node.fst/rootPeriod)*gamma))


def electionT2EqSourceBlockReturnedOrbit (root : Nat×List Nat) (retained : List (Nat×List Nat)) : Nat×List Nat :=
  (root.fst,sortedMassList (electionT2EqSourceBlockPayloadLoop root.fst retained root.snd))


end

section
universe u w
variable {V : Type u} {W : Type w}
def LabelIso.product (first : LabelIso V V) (second : LabelIso W W) : LabelIso (V × W) (V × W) where
  forward := fun v => (first.forward v.fst, second.forward v.snd)
  backward := fun v => (first.backward v.fst, second.backward v.snd)
  left_inverse := fun v => Prod.ext (first.left_inverse v.fst) (second.left_inverse v.snd)
  right_inverse := fun v => Prod.ext (first.right_inverse v.fst) (second.right_inverse v.snd)

end

section
universe u w
variable {I : Type u} {V : Type w}
def cyclicAtlasOrigin (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (i : I) : CyclicAtlasVertex sizes :=
  ⟨i, ⟨0, positive i⟩⟩

theorem cyclic_atlas_orbit_iff_index (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (a b : CyclicAtlasVertex sizes) :
    SamePermutationOrbit (cyclicAtlasPermutation sizes positive) a b ↔ a.fst = b.fst := by sorry

end

section

abbrev ElectionT2EqOrbitWord := List (Nat × List Nat)

def electionT2EqInitial (word : List Nat) : ElectionT2EqOrbitWord :=
  (sortedMassList word).map (fun length => (length,[1]))

end

section
universe u
variable {V : Type u}
def AnchoredBlock (V : Type u) (h a : V) :=
  {selected : V → Prop // ¬ selected h ∧ selected a}

def TwoHeaderStrongGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // Loopless E ∧ Strong E ∧ T1T2Collapse E a ∧ T1T2Collapse E b}

def AtLeastTwoPredecessors (E : V → V → Prop) (v : V) : Prop :=
  ∃ p q, E p v ∧ E q v ∧ p ≠ q

structure TwoRootTerminal (E : V → V → Prop) (a b : V) : Prop where
  distinct : a ≠ b
  loopless : Loopless E
  strong : Strong E
  atFirst : T1T2Collapse E a
  atSecond : T1T2Collapse E b
  ordinary : ∀ v, v ≠ a → v ≠ b → AtLeastTwoPredecessors E v

end

section
universe u w
variable {B : Type u} {C : Type w}
abbrev TwoRootTerminalGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // TwoRootTerminal E a b}

end

section
universe u
variable {V : Type u}
def ExactlyTwoPredecessors (E : V → V → Prop) (v : V) : Prop :=
  ∃ p q, E p v ∧ E q v ∧ p ≠ q ∧ ∀ r, E r v → r = p ∨ r = q

def ExactlyOnePredecessor (E : V → V → Prop) (v : V) : Prop :=
  ∃ p, E p v ∧ ∀ q, E q v → q = p


abbrev OrdinaryTwoMark (a b : V) := {v : V // v ≠ a ∧ v ≠ b}

def MergeGroup (R : Setoid V) (p v x : V) : Prop := R.r x p ∨ R.r x v

def MergeRelation (R : Setoid V) (p v x y : V) : Prop :=
  R.r x y ∨ (MergeGroup R p v x ∧ MergeGroup R p v y)

end

section

noncomputable def electionT2ActualRetainedNonrootWord {N : Type} (vertices : FiniteListing N)
    (root : N) (excluded : N→Prop) : List N := by
  classical
  exact vertices.elements.filter (fun v => decide (v≠root ∧ ¬excluded v))

def electionT2EqSourceTreeTupleNodes (root : Nat×List Nat) (retained excluded : List (Nat×List Nat)) :
    Fin (retained.length+excluded.length+1)→Nat×List Nat :=
  fun i => (root::(retained++excluded))[i.val]'(by
    have bound:=i.isLt
    simp only [List.length_cons,List.length_append]
    omega)

noncomputable def electionT2ActualExcludedWord {N : Type} (vertices : FiniteListing N)
    (excluded : N→Prop) : List N := by
  classical
  exact vertices.elements.filter (fun v => decide (excluded v))

end

section
universe u w
variable {V : Type u} {W : Type w}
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
theorem merge_group_equiv {R : Setoid V} {p v x y : V}
    (same : R.r x y) (member : MergeGroup R p v y) : MergeGroup R p v x := by sorry

def mergePartition (R : Setoid V) (p v : V) : Setoid V where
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

def PartitionStep (E : V → V → Prop) (R S : Setoid V) : Prop :=
  ∃ p v, PartitionEligible E R p v ∧ S = mergePartition R p v

end

section
universe u w
variable {A : Type u} {B : Type w}
theorem mem_uniqueList {a : A} {xs : List A} : a ∈ uniqueList xs ↔ a ∈ xs := by sorry

noncomputable def listingFromCover (xs : List A) (complete : ∀ a, a ∈ xs) : FiniteListing A :=
  ⟨uniqueList xs, uniqueList_nodup xs, fun a => mem_uniqueList.mpr (complete a)⟩

noncomputable def quotientListing (listing : FiniteListing A) (setoid : Setoid A) :
    FiniteListing (Quotient setoid) :=
  listingFromCover (listing.elements.map (Quotient.mk setoid)) (by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h a => exact List.mem_map.mpr ⟨a, listing.complete a, rfl⟩)

end

section
universe u
variable {V : Type u}
theorem subtypeVertices_complete {S : V → Prop} (vertices : List V)
    (cover : ∀ v, S v → v ∈ vertices) :
    ∀ w : {v : V // S v}, w ∈ subtypeVertices S vertices := by sorry

end

section
universe u w
variable {A : Type u} {B : Type w}
noncomputable def subtypeListing (listing : FiniteListing A) (P : A → Prop) :
    FiniteListing {a // P a} :=
  listingFromCover (subtypeVertices P listing.elements)
    (subtypeVertices_complete listing.elements (fun a _ => listing.complete a))

end

section
universe u w z
variable {I : Type u} {C : Type w} {V : Type z}
noncomputable def remainingCycleListing (cycles : FiniteListing I) (anchor : I) :
    FiniteListing (RootComplement anchor) := subtypeListing cycles (fun i => i ≠ anchor)

end

section

noncomputable def electionT2PhysicalChoiceRetainedWord {N : Type} (vertices : FiniteListing N)
    (nodes : N→Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) : List (Nat×List Nat) :=
  ((subtypeListing (remainingCycleListing vertices data.fst) data.snd).elements.map (fun v => nodes v.val.val))

noncomputable def electionT2PhysicalChoiceReturnedKey {N : Type} (vertices : FiniteListing N)
    (nodes : N→Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) : Nat×List Nat :=
  electionT2EqSourceBlockReturnedOrbit (nodes data.fst) (electionT2PhysicalChoiceRetainedWord vertices nodes data)

end

section
universe u
variable {V : Type u}
noncomputable def partitionBlockListing (vertices : FiniteListing V) (partition : Setoid V)
    (block : Quotient partition) : FiniteListing (PartitionBlock partition block) :=
  subtypeListing vertices _

noncomputable def ordinaryTwoMarkListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (OrdinaryTwoMark a b) := subtypeListing vertices _

end

section

theorem sorted_mass_values_nodup (weights : List Nat) : (sortedMassValues weights).Nodup := by sorry

end

section
universe u w
variable {A : Type u} {B : Type w}
theorem nodup_map_on {xs : List A} {f : A → B} (nodup : xs.Nodup)
    (injective : ∀ a, a ∈ xs → ∀ b, b ∈ xs → f a = f b → a = b) :
    (xs.map f).Nodup := by sorry

end

section

def massValueClassListing (weights : List Nat) : FiniteListing (MassValueClass weights) where
  elements := (sortedMassValues weights).attach.map (fun w =>
    ⟨w.val, (mem_sorted_mass_values weights).mp w.property⟩)
  nodup := by
    have attached : (sortedMassValues weights).attach.Nodup := by
      apply List.Pairwise.of_map (S := fun a b : Nat => a ≠ b) Subtype.val
        (fun _ _ different same => different (congrArg Subtype.val same))
      rw [List.attach_map_subtype_val]
      exact sorted_mass_values_nodup weights
    apply nodup_map_on attached
    intro a _ b _ same
    exact Subtype.ext (congrArg (fun w : MassValueClass weights => w.val) same)
  complete w := by
    apply List.mem_map.mpr
    let representative : {w // w ∈ sortedMassValues weights} :=
      ⟨w.val, (mem_sorted_mass_values weights).mpr w.property⟩
    exact ⟨representative, List.mem_attach _ representative, rfl⟩

end

section
universe u
variable {V : Type u}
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

abbrev RationalSeries := Nat → Rat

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

abbrev ElectionModeOriginalUnlabeledLoopedGraphs (mode : ElectionMode) (V : Type) :=
  Quotient (graphFamilyPlainSetoid ((ElectionModeValid mode) : (V→V→Prop)→Prop))

abbrev ElectionModeOriginalUnlabeledGraphs (mode : ElectionMode) (V : Type) :=
  Quotient (graphFamilyPlainSetoid (fun E : V→V→Prop => Loopless E ∧ ElectionModeValid mode E))

end

section
universe u w
variable {V : Type u} {W : Type w}
def componentRelation (E : V → V → Prop) (C : Component E) := inducedRelation E (fun v => componentOf E v = C)

end

section
universe u
variable {V : Type u}
def ComponentEntryAt (E : V → V → Prop) (C : Component E) (h : {v : V // componentOf E v = C}) : Prop :=
  ∀ a b, E a b → componentOf E b = C → componentOf E a ≠ C → b = h.val

def NonSourceElectionRegions (E : V → V → Prop) : Prop :=
  ∀ C : Component E, ¬ Source (Condensation E) C →
    ∃ h : {v : V // componentOf E v = C}, ComponentEntryAt E C h ∧ T1T2Collapse (componentRelation E C) h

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

noncomputable def permutationOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (PermutationOrbit permutation) := quotientListing vertices (permutationOrbitSetoid permutation)


end

section
universe u
variable {V : Type u}
theorem permutation_orbit_representative_exists (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) :
    ∃ v, permutationOrbitOf permutation v = orbit := by sorry

noncomputable def permutationOrbitRepresentative (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) : V :=
  Classical.choose (permutation_orbit_representative_exists permutation orbit)

end

section
universe u w z
variable {V : Type u} {W : Type w} {I : Type z}
def cyclicAtlasOrbitIndexLabels (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :
    LabelIso (PermutationOrbit (cyclicAtlasPermutation sizes positive)) I where
  forward := Quotient.lift Sigma.fst (fun a b same => (cyclic_atlas_orbit_iff_index sizes positive a b).mp same)
  backward := fun i => permutationOrbitOf (cyclicAtlasPermutation sizes positive) (cyclicAtlasOrigin sizes positive i)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h v => exact Quotient.sound ((cyclic_atlas_orbit_iff_index sizes positive _ v).mpr rfl)
  right_inverse := fun _ => rfl

end

section
universe u w
variable {A : Type u} {B : A → Type w}
theorem mem_listSigma {xs : List A} {values : ∀ a, List (B a)} {a : A} {b : B a} :
    Sigma.mk a b ∈ listSigma xs values ↔ a ∈ xs ∧ b ∈ values a := by sorry

theorem listSigma_nodup {xs : List A} {values : ∀ a, List (B a)}
    (nodup : xs.Nodup) (rows : ∀ a, (values a).Nodup) : (listSigma xs values).Nodup := by sorry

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

section
universe u w z
variable {V : Type u} {W : Type w} {I : Type z}
noncomputable def cyclicAtlasVertexListing (cycles : FiniteListing I) (sizes : I → Nat) :
    FiniteListing (CyclicAtlasVertex sizes) := sigmaListing cycles (fun i => finListing (sizes i))

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
section

abbrev GammaNode := Nat × List Nat


def gammaParentWeight (parent : GammaNode) (childPeriod : Nat) : Nat :=
  if childPeriod % parent.fst = 0 then
    parent.fst * (2 ^ (parent.snd.map (fun d => Nat.gcd d (childPeriod / parent.fst))).sum - 1)
  else 0


def gammaMinor {n : Nat} (nodes : Fin (n+1) → GammaNode)
    (parents : List (Fin (n+1))) (row column : Fin n) : Int :=
  (parents.map (fun parent =>
    if parent.val = row.val+1 then 0 else
      (if column = row then (gammaParentWeight (nodes parent) (nodes row.succ).fst : Int) else 0) -
      (if column.val+1 = parent.val then (gammaParentWeight (nodes parent) (nodes row.succ).fst : Int) else 0))).sum


def standardGammaDeterminant {V : Type} [Finite V] (matrix : V → V → Int) : Int := by
  letI := Fintype.ofFinite V
  exact Matrix.det matrix


end

section
universe u v
def populationProduct {A : Type u} [Finite A] {R : Type v} [CommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∏ a, weight a

end

section

def gammaTreeWeight {V : Type} [Finite V] (nodes : V → GammaNode)
    (root : V) (parent : V → V) : Nat :=
  populationProduct (fun child : {v : V // v ≠ root} =>
    gammaParentWeight (nodes (parent child.val)) (nodes child.val).fst)


abbrev GammaTree (V : Type) (root : V) (allowed : V → Prop) :=
  {parent : V → V // parent root = root ∧
    Acyclic (fun a b => b ≠ root ∧ a = parent b) ∧
    Flow (fun a b => b ≠ root ∧ a = parent b) root ∧
    ∀ child, child ≠ root → allowed (parent child)}


end

section
universe u v
def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

end

section

def gammaTreeSum {V : Type} [Finite V] (nodes : V → GammaNode)
    (root : V) (allowed : V → Prop) : Nat :=
  populationSum (fun tree : GammaTree V root allowed => gammaTreeWeight nodes root tree.val)


structure StandardGammaDeterminantSpecification : Prop where
  trees : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    standardGammaDeterminant (gammaMinor nodes parents)=
      (gammaTreeSum nodes (0 : Fin (n+1)) (fun v => v ∈ parents) : Int)
  nonnegative : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    0 ≤ standardGammaDeterminant (gammaMinor nodes parents)
  forbidden : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    (∃ v, ¬ (nodes 0).fst ∣ (nodes v).fst) →
    standardGammaDeterminant (gammaMinor nodes parents)=0

def groupedMassCycle (weights : List Nat) : Int :=
  (-1 : Int)^(weights.length+1)*
    ((weights.length-1).factorial*(weights.map (fun w => 2^w-1)).prod : Nat)

abbrev GroupedMassChoice (weights : List Nat) :=
  ∀ w : MassValueClass weights, Fin (weights.count w.val+1)

instance grouped_mass_classes_finite (weights : List Nat) : Finite (MassValueClass weights) := by sorry

def groupedMassMoment (weights : List Nat) (counts : GroupedMassChoice weights) (weight : Nat → Nat) : Nat :=
  populationSum (fun w : MassValueClass weights => (counts w).val*weight w.val)


def groupedMassFactor (weights : List Nat) (counts : GroupedMassChoice weights) : Int :=
  (-1 : Int)^(weights.length-groupedMassMoment weights counts (fun _ => 1)) *
    ((if weights.length=1 then groupedMassMoment weights counts (fun _ => 1) else
      groupedMassMoment weights counts (fun w => 2^w-1)^(weights.length-2) *
        groupedMassMoment weights counts (fun w => (2^w-1)*2^(groupedMassMoment weights counts id-w)) : Nat) : Int)


instance grouped_mass_choices_finite (weights : List Nat) : Finite (GroupedMassChoice weights) := by sorry

def groupedMassMultiplicity (weights : List Nat) (counts : GroupedMassChoice weights) : Int :=
  populationProduct (fun w : MassValueClass weights => ((weights.count w.val).choose (counts w).val : Int))


def groupedMassKernel (weights : List Nat) (total : Nat) : Int :=
  populationSum (fun counts : GroupedMassChoice weights => groupedMassMultiplicity weights counts *
    (if groupedMassMoment weights counts id=total then groupedMassFactor weights counts else 0))

def groupedMassExpansion (weights : List Nat) (counts : GroupedMassChoice weights) : List Nat :=
  expandMassHistogram (massValueClassListing weights).elements Subtype.val (fun w => (counts w).val)

def groupedMassPairEvaluation (weights : List Nat) (value : List Nat → List Nat → Int) : Int :=
  populationSum (fun counts : GroupedMassChoice weights =>
    let selected := sortedMassList (groupedMassExpansion weights counts)
    groupedMassMultiplicity weights counts*value selected (compactMassRemainder weights selected))

def groupedMassAssemblyFuel : Nat → List Nat → (List Nat → Int) → Int
  | 0, [], value => value []
  | 0, _::_, _ => 0
  | _+1, [], value => value []
  | fuel+1, head::tail, value =>
    groupedMassPairEvaluation tail (fun retained remainder =>
      ((List.finRange (head+retained.sum+1)).map (fun total =>
        groupedMassKernel (sortedMassList (head::retained)) total.val *
          groupedMassAssemblyFuel fuel remainder (fun state => value (sortedMassList (total.val::state))))).sum)

def groupedMassAssembly (weights : List Nat) (value : List Nat → Int) : Int :=
  groupedMassAssemblyFuel weights.length weights value

def groupedHeaderMassFuel : Nat → List Nat → Int
  | 0, _ => 0
  | _+1, [] => 0
  | _+1, [_] => 1
  | fuel+1, first::second::rest =>
    let weights := first::second::rest
    groupedMassCycle weights + groupedMassAssembly weights (fun state =>
      if state.length<weights.length then
        (-1 : Int)^(weights.length-state.length+1)*groupedHeaderMassFuel fuel state else 0)


def groupedHeaderMass (weights : List Nat) : Nat :=
  (groupedHeaderMassFuel weights.length weights).toNat

def somewhere (n : Nat) : Nat := Nat.card (SomewhereStrongGraph (Fin n))

end

section
universe u
variable {V : Type u} [Finite V]
def massWeight (capacity : V → Nat) (E : V → V → Prop) : Nat :=
  populationProduct (fun v => capacity v ^ Nat.card {w : V // E v w})

end

section
universe u
variable {V : Type u} [Finite V]
instance finiteSomewhereGraphs [Finite V] : Finite (SomewhereStrongGraph V) := by sorry

end

section
universe u
variable {V : Type u} [Finite V]
def headerMass (capacity : V → Nat) : Nat :=
  populationSum (fun graph : SomewhereStrongGraph V => massWeight capacity graph.val.val)

end

section
universe u
variable {V : Type u} [Finite V]
def retainedMass (weight : V → Nat) (allowed : V → Prop) : Nat :=
  populationSum (fun v : {v : V // allowed v} => weight v.val)

end

section
universe u
variable {V : Type u} [Finite V]
def unsignedBlock (weight : V → Nat) (allowed : V → Prop) : Nat :=
  if Nat.card V=1 then Nat.card {v : V // allowed v} else
    populationSum (fun v : {v : V // allowed v} => 2^weight v.val-1) ^ (Nat.card V-2) *
      populationSum (fun v : {v : V // allowed v} =>
        (2^weight v.val-1)*2^(retainedMass weight allowed-weight v.val))

end

section

def retainedSubsetKernel (weights : List Nat) (total : Nat) : Int :=
  let mass := fun i : Fin weights.length => weights[i.val]'i.isLt
  populationSum (fun allowed : Fin weights.length → Prop =>
    if retainedMass mass allowed=total then
      (-1 : Int)^(weights.length-Nat.card {i : Fin weights.length // allowed i}) *
        (unsignedBlock mass allowed : Int) else 0)

structure GroupedMassKernelSpecification : Prop where
  exact : ∀ weights total,groupedMassKernel weights total=retainedSubsetKernel weights total
  above : ∀ weights total,weights.sum<total → groupedMassKernel weights total=0
  singleton : ∀ weight total,groupedMassKernel [weight] total=if total=weight then 1 else 0

structure GroupedMassEvaluationSpecification : Prop where
  kernel : GroupedMassKernelSpecification
  fuel : ∀ fuel weights,weights.length≤fuel → groupedHeaderMassFuel fuel weights=
    (headerMass (fun i : Fin weights.length => 2^(weights[i.val]'i.isLt)-1) : Int)
  count : ∀ weights,groupedHeaderMass weights=
    headerMass (fun i : Fin weights.length => 2^(weights[i.val]'i.isLt)-1)
  nonnegative : ∀ fuel weights,weights.length≤fuel → 0≤groupedHeaderMassFuel fuel weights
  unit : ∀ n,groupedHeaderMass (List.replicate n 1)=somewhere n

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


def bareEveryWordFraction (word : List Nat) : Rat := by sorry


def bareEveryWordCount (word : List Nat) : Int := (bareEveryWordFraction word).num


def electionOrdinaryPrimitive (period : Nat) (word : List Nat) : Int :=
  if positive : ∀ d ∈ word, 0 < d then
    ((period^(word.length-1) * Nat.card (PointedEquivariantRegion
      (numericCycleProfilePermutation (standaloneUnlabeledWordProfile word positive)))) : Nat)
  else 0


def cOrdinaryPrimitive (period : Nat) (word : List Nat) : Int := by sorry

theorem cycle_partition_finite (n : Nat) : Finite (CyclePartition n) := by sorry

end

attribute [local instance] cycle_partition_finite

section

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

def bareEveryElectionFixed (word : List Nat) : Int :=
  electionFixedFunctional cOrdinaryPrimitive bareEveryWordCount word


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

def bareEveryElectionNumerator (loops : Bool) (n : Nat) : Int :=
  populationSum (fun parts : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n parts
    ((arithmeticCycleClassWeight profile *
      2^(if loops then (unrestrictedCycleProfileWord profile).length else 0) : Nat) : Int) *
      bareEveryElectionFixed (unrestrictedCycleProfileWord profile))


structure BareEveryElectionSpecification : Prop where
  integral : ∀ word, (bareEveryWordFraction word).den=1
  primitive : ∀ word, bareEveryWordCount word=electionValidPrimitive .every word
  ordinary : ∀ period word, cOrdinaryPrimitive period word=electionOrdinaryPrimitive period word
  fixed : ∀ (V : Type) [Finite V] (action : LabelIso V V),
    bareEveryElectionFixed (unrestrictedCycleProfileWord (orbitProfile action))=
      (Nat.card (FixedElectionGraph .every action) : Int)
  classes : ∀ n loops, bareEveryElectionNumerator loops n=
    ((electionPhysicalOrbitNumber .every loops n*n.factorial : Nat) : Int)

end

section
universe u
variable {V : Type u} [Finite V]
instance finitePartitions [Finite V] : Finite (Setoid V) := by sorry

end

section
universe u
variable {V : Type u} [Finite V]
instance finitePartitionBlock [Finite V] (partition : Setoid V) (block : Quotient partition) :
    Finite (PartitionBlock partition block) := by sorry

end

section
universe u
variable {V : Type u} [Finite V]
def partitionCapacity (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop)
    (block : Quotient partition) : Nat :=
  2^retainedMass (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val)-1

end

section
universe u
variable {V : Type u} [Finite V]
def partitionFactor (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) : Nat :=
  populationProduct (fun block : Quotient partition =>
    unsignedBlock (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val)) *
      headerMass (partitionCapacity partition weight allowed)

end

section
universe u
variable {V : Type u} [Finite V]
def partitionSign (partition : Setoid V) : Int :=
  if Nat.card (Quotient partition)=Nat.card V then 0 else
    (-1 : Int)^(Nat.card V-Nat.card (Quotient partition)+1)

end

section
universe u
variable {V : Type u} [Finite V]
structure MassSpecification : Prop where
  recurrence : ∀ (V : Type) [Finite V] (_base : V) (weight : V → Nat), 2 ≤ Nat.card V →
    (headerMass (fun v => 2^weight v-1) : Int) =
      (-1 : Int)^(Nat.card V+1) *
        ((Nat.card V-1).factorial * populationProduct (fun v => 2^weight v-1) : Nat) +
      populationSum (fun partition : Setoid V => partitionSign partition *
        populationSum (fun allowed : V → Prop => (-1 : Int)^(Nat.card V-Nat.card {v : V // allowed v}) *
          (partitionFactor partition weight allowed : Int)))
  decreases : ∀ (V : Type) [Finite V] (partition : Setoid V), partitionSign partition≠0 →
    Nat.card (Quotient partition)<Nat.card V
  singleton : ∀ (V : Type) [Finite V], Nat.card V=1 → ∀ capacity : V → Nat, headerMass capacity=1
  unit : ∀ n, headerMass (fun _ : Fin n => 1)=somewhere n

end

section

def sShift (f : RationalSeries) : RationalSeries | 0 => 0 | n+1 => f n

def strongRoot : Nat → Nat
  | 0 => 0
  | n+1 => Nat.card (StrongRootedGraph (Fin (n+1)) ⟨0,Nat.zero_lt_succ n⟩)

def ordinaryKernel (n : Nat) : Int := n * strongRoot n

def everywhere (n : Nat) : Nat := Nat.card (RootSubsetGraph (Fin n) (fun _ => True))

def electionStrong (mode : ElectionMode) : Nat → Nat :=
  ElectionMode.casesOn (motive := fun _ => Nat → Nat) mode somewhere everywhere

def correctionKernel (mode : ElectionMode) (n : Nat) : Int :=
  (electionStrong mode n : Int) - ordinaryKernel n


def election (mode : ElectionMode) (n : Nat) : Nat :=
  Nat.card (SimpleCoreFamily (V := Fin n) (ElectionModeValid mode))

structure ElectionSpecification (mode : ElectionMode) (B D : Nat → Nat → Nat → Int) : Prop where
  blockEmpty : ∀ ku km, B 0 ku km = if ku=0 ∧ km=0 then 1 else 0
  blockAbove : ∀ n ku km, n < ku+km → B n ku km = 0
  blockZero : ∀ n, B (n+1) 0 0 = 0
  blockStep : ∀ n ku km, B (n+1) ku km = ∑ i ∈ Finset.range (n+1), (n.choose i : Int) *
    ((if 0 < ku then ordinaryKernel (i+1) * B (n-i) (ku-1) km else 0) +
     (if 0 < km then correctionKernel mode (i+1) * B (n-i) ku (km-1) else 0))
  dagEmpty : ∀ ku km, D 0 ku km = if ku=0 ∧ km=0 then 1 else 0
  dagAbove : ∀ n ku km, n < ku+km → D n ku km = 0
  dagZero : ∀ n, D (n+1) 0 0 = 0
  dagStep : ∀ n ku km, ku ≤ n+1 → km ≤ n+1 → D (n+1) ku km =
    ∑ a ∈ Finset.range (ku+1), ∑ b ∈ Finset.range (km+1), ∑ i ∈ Finset.range (n+1),
      (if a+b=0 then 0 else (-1 : Int)^(a+b+1)) * ((n+1).choose (i+1) : Int) *
      B (i+1) a b * (2^((i+1)*(ku-a)) : Nat) * D (n-i) (ku-a) (km-b)
  graphCount : ∀ n, (election mode n : Int) =
    ∑ ku ∈ Finset.range (n+1), ∑ km ∈ Finset.range (n+1), D n ku km


abbrev GammaChoice (V : Type) := (root : V) × ({v : V // v ≠ root} → Prop)

def gammaExcluded {V : Type} (choice : GammaChoice V) (v : V) : Prop :=
  ∃ w : {v : V // v ≠ choice.fst}, w.val = v ∧ ¬ choice.snd w


def gammaBlockCoefficient {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V) : Int :=
  (-1 : Int) ^ Nat.card {v : {v : V // v ≠ choice.fst} // ¬ choice.snd v} *
    (gammaTreeSum nodes choice.fst (fun v => ¬ gammaExcluded choice v) : Int) *
      (2 ^ ((electionT2PhysicalChoiceRetainedWord vertices nodes choice).map
        (fun node => node.snd.length)).sum : Nat)


instance gammaOrbitFinite {V : Type} [Finite V] (action : LabelIso V V) :
    Finite (PermutationOrbit action) := by sorry

def gammaPhysicalCycle {V : Type} [Finite V] (action : LabelIso V V) (base : V)
    (gamma : PermutationOrbit action → List Nat) : Int :=
  if 2 ≤ Nat.card V ∧ (∀ orbit, gammaPeriod action orbit =
      gammaPeriod action (permutationOrbitOf action base)) then
    (electionAVBlockPhi (gammaPeriod action (permutationOrbitOf action base)) *
      (Nat.card (PermutationOrbit action) - 1).factorial *
      (gammaPeriod action (permutationOrbitOf action base)) ^
        (Nat.card (PermutationOrbit action) - 1) *
      populationProduct (fun orbit : PermutationOrbit action => 2 ^ (gamma orbit).length - 1) : Nat)
  else 0


def gammaCrossingFactor {V : Type} (action : LabelIso V V)
    (gamma : PermutationOrbit action → List Nat) (graph : GammaFixedGraph action)
    (orbit : PermutationOrbit (action.product action)) : Nat :=
  let pair := permutationOrbitRepresentative (action.product action) orbit
  let first := permutationOrbitOf action pair.fst
  if pair.fst = pair.snd then 1 else if graph.val.val.val pair.fst pair.snd then
    2 ^ ((gamma first).map (fun d => Nat.gcd d
      (gammaPeriod (action.product action) orbit / gammaPeriod action first))).sum - 1
  else 1


def gammaPhysicalCensus {V : Type} [Finite V] (action : LabelIso V V)
    (gamma : PermutationOrbit action → List Nat) : Int :=
  populationSum (fun graph : GammaFixedGraph action =>
    ((populationProduct (fun orbit : PermutationOrbit (action.product action) =>
      gammaCrossingFactor action gamma graph orbit) : Nat) : Int))


def gammaNumericCensus (word : List GammaNode) : Int :=
  if positive : ∀ i : Fin word.length, 0 < (word[i.val]).fst then
    gammaPhysicalCensus
      (cyclicAtlasPermutation (fun i : Fin word.length => (word[i.val]).fst) positive)
      (fun orbit => (word[((cyclicAtlasOrbitIndexLabels
        (fun i : Fin word.length => (word[i.val]).fst) positive).forward orbit).val]).snd)
  else 0


def gammaPartitionWord {I : Type} (cycles : FiniteListing I) (nodes : I → GammaNode)
    (partition : Setoid I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) :
    List GammaNode :=
  (quotientListing cycles partition).elements.map (fun block =>
    electionT2PhysicalChoiceReturnedKey (partitionBlockListing cycles partition block)
      (fun v => nodes v.val) (choices block))


abbrev GammaEarlier (word : List GammaNode) :=
  (next : List GammaNode) → next.length < word.length → Int


def GammaWordValid (word : List GammaNode) : Prop :=
  ∀ node ∈ word, 0 < node.fst ∧ node.snd ≠ [] ∧ ∀ d ∈ node.snd, 0 < d


def moment (n s : Nat) : Nat :=
  Nat.card (RootSubsetGraph (Fin n) (fun h => h.val < s))

end

section
universe u
variable {V : Type u} [Finite V]
def ordinaryListing (V : Type u) [Finite V] : FiniteListing V := by
  classical
  letI := Fintype.ofFinite V
  exact ⟨Finset.univ.toList,Finset.nodup_toList _,by intro v; simp⟩

end

section

def groupedProtectedMassFactor (root : Nat) (weights : List Nat) (counts : GroupedMassChoice weights) : Int :=
  (-1 : Int)^(weights.length-groupedMassMoment weights counts (fun _ => 1)) *
    ((if weights.length=0 then 1 else (2^root-1) *
      ((2^root-1)+groupedMassMoment weights counts (fun w => 2^w-1))^(weights.length-1) *
        2^(groupedMassMoment weights counts id) : Nat) : Int)


def groupedProtectedMassKernel (root : Nat) (weights : List Nat) (total : Nat) : Int :=
  populationSum (fun counts : GroupedMassChoice weights => groupedMassMultiplicity weights counts *
    (if root+groupedMassMoment weights counts id=total then groupedProtectedMassFactor root weights counts else 0))

def groupedSingleProtectedAssembly (root : Nat) (weights : List Nat)
    (value : Nat → List Nat → Int) : Int :=
  groupedMassPairEvaluation weights (fun retained remainder =>
    ((List.finRange (root+retained.sum+1)).map (fun total =>
      groupedProtectedMassKernel root retained total.val * groupedMassAssembly remainder (value total.val))).sum)

def groupedTwoProtectedAssembly (first second : Nat) (weights : List Nat)
    (value : Nat → Nat → List Nat → Int) : Int :=
  groupedMassPairEvaluation weights (fun retained remainder =>
    ((List.finRange (first+retained.sum+1)).map (fun total =>
      groupedProtectedMassKernel first retained total.val *
        groupedSingleProtectedAssembly second remainder (value total.val))).sum)

def twoHeaderMassCoordinates (first second : Nat) (weights : List Nat) : Option (Option (Fin weights.length)) → Nat :=
  Option.rec first (fun rest => Option.rec second (fun i => weights[i.val]'i.isLt) rest)

end

section
universe u
variable {V : Type u} [Finite V]
instance finiteFanBlocks (a b : V) : Finite (AnchoredBlock V a b) := by sorry

end

section
universe u
variable {V : Type u} [Finite V]
def fanEndpoint (root : V) (fallback : Nat) (observe : V → Nat) : Nat :=
  if Nat.card {v : V // v≠root}=0 then fallback else
    (Nat.card {v : V // v≠root}-1).factorial *
      populationSum (fun v : {v : V // v≠root} => observe v.val)

end

section
universe u
variable {V : Type u} [Finite V]
def flatFanMass (capacity : V → Nat) (a b : V) (different : b≠a)
    (observe : V → Nat) : Nat :=
  capacity a^(Nat.card V-1) *
    populationProduct (fun v : {v : V // v≠a} => capacity v.val) *
    fanEndpoint (⟨b,different⟩ : {v : V // v≠a}) (observe b) (fun v => observe v.val)

end

section

abbrev ClosedFanLookup := ∀ (V : Type) [Finite V], (V → Nat) → V → V → V → Nat


def closedFanBlock (prior : ClosedFanLookup) {V : Type} [Finite V] (capacity : V → Nat)
    {a b : V} (block : AnchoredBlock V a b) (observe : V → Nat) : Nat :=
  let outside := {v : V // ¬block.val v}
  let first : outside := ⟨a,block.property.1⟩
  capacity a^Nat.card outside *
    populationProduct (fun v : {v : outside // v≠first} => capacity v.val.val) *
    populationSum (fun entry : {v : V // block.val v} =>
      populationSum (fun p : {v : V // block.val v} =>
        prior {v : V // block.val v} (fun v => capacity v.val) entry ⟨b,block.property.2⟩ p *
          fanEndpoint first (capacity entry.val*observe entry.val+capacity p.val*observe p.val)
            (fun v => (capacity entry.val+capacity p.val)*observe v.val)))

def closedFanStep (prior : ClosedFanLookup) : ClosedFanLookup :=
  fun V _ capacity a b p => if different : b≠a then
    flatFanMass capacity a b different (fun v => if v=p then 1 else 0) +
      populationSum (fun block : AnchoredBlock V a b =>
        closedFanBlock prior capacity block (fun v => if v=p then 1 else 0)) else 0


def closedFanFuel (fuel : Nat) : ClosedFanLookup :=
  Nat.rec (fun _ _ _ _ _ _ => 0) (fun _ prior => closedFanStep prior) fuel


def closedFanPredecessor {V : Type} [Finite V] (capacity : V → Nat) (a b p : V) : Nat :=
  closedFanFuel (Nat.card V) V capacity a b p

def closedFanTotal {V : Type} [Finite V] (capacity : V → Nat) (a b : V) : Nat :=
  populationSum (fun p : V => closedFanPredecessor capacity a b p)

def closedTwoHeaderTerminal (first second : Nat) (weights : List Nat) : Nat :=
  closedFanTotal (fun v => 2^(twoHeaderMassCoordinates first second weights v)-1) none (some none)

def closedTwoHeaderFuel : Nat → Nat → Nat → List Nat → Int
  | 0, _, _, _ => 0
  | fuel+1, first, second, weights =>
    (closedTwoHeaderTerminal first second weights : Int) +
      groupedTwoProtectedAssembly first second weights (fun left right state =>
        if state.length<weights.length then
          (-1 : Int)^((2+weights.length)-(2+state.length)+1)*closedTwoHeaderFuel fuel left right state else 0)


def closedTwoHeaderMass (first second : Nat) (weights : List Nat) : Nat :=
  (closedTwoHeaderFuel (weights.length+1) first second weights).toNat

def closedCanonicalTwoHeaderMass (first second : Nat) (weights : List Nat) : Nat :=
  if first≤second then closedTwoHeaderMass first second (sortedMassList weights)
  else closedTwoHeaderMass second first (sortedMassList weights)

end

section
universe u
variable {V : Type u} [Finite V]
instance finiteTwoRootGraphs (a b : V) : Finite (TwoHeaderStrongGraph V a b) := by sorry

end

section
universe u
variable {V : Type u} [Finite V]
def twoRootMass (capacity : V → Nat) (a b : V) : Nat :=
  populationSum (fun graph : TwoHeaderStrongGraph V a b => massWeight capacity graph.val)

end

section
universe u
variable {V : Type u} [Finite V]
instance finiteTerminalGraphs (a b : V) : Finite {E : V → V → Prop // TwoRootTerminal E a b} := by sorry

end

section
universe u
variable {V : Type u} [Finite V]
def predecessorMass (capacity : V → Nat) (a b p : V) : Nat :=
  populationSum (fun graph : TwoRootTerminalGraph V a b =>
    if graph.val p a then massWeight capacity graph.val else 0)

end

section
universe u
variable {V : Type u} [Finite V]
def terminalMass (capacity : V → Nat) (a b : V) : Nat :=
  populationSum (fun graph : {E : V → V → Prop // TwoRootTerminal E a b} => massWeight capacity graph.val)

end

section
universe u
variable {V : Type u} [Finite V]
def fanBlockMass (capacity : V → Nat) {a b : V} (block : AnchoredBlock V a b)
    (observe : V → Nat) : Nat :=
  let outside := {v : V // ¬block.val v}
  let first : outside := ⟨a,block.property.1⟩
  capacity a^Nat.card outside *
    populationProduct (fun v : {v : outside // v≠first} => capacity v.val.val) *
    populationSum (fun entry : {v : V // block.val v} =>
      populationSum (fun p : {v : V // block.val v} =>
        predecessorMass (fun v : {v : V // block.val v} => capacity v.val)
          entry ⟨b,block.property.2⟩ p *
        fanEndpoint first (capacity entry.val*observe entry.val+capacity p.val*observe p.val)
          (fun v => (capacity entry.val+capacity p.val)*observe v.val)))

end

section
universe u
variable {V : Type u} [Finite V]
structure FanSpecification : Prop where
  recurrence : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b p : V) (different : b≠a),
    predecessorMass capacity a b p = flatFanMass capacity a b different (fun v => if v=p then 1 else 0) +
      populationSum (fun block : AnchoredBlock V a b =>
        fanBlockMass capacity block (fun v => if v=p then 1 else 0))
  decreases : ∀ (V : Type) [Finite V] (a b : V) (block : AnchoredBlock V a b),
    Nat.card {v : V // block.val v}<Nat.card V
  total : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
    populationSum (fun p => predecessorMass capacity a b p)=terminalMass capacity a b

end

section

structure TerminalSpecification : Prop where
  structureTheorem : ∀ n (E : Fin n → Fin n → Prop) a b, TwoRootTerminal E a b →
    ExactlyOnePredecessor E a ∧ ExactlyOnePredecessor E b ∧
    (∀ v, v ≠ a → v ≠ b → ExactlyTwoPredecessors E v) ∧ (∀ root, T1T2Collapse E root)
  count : ∀ n (a b : Fin n), b ≠ a →
    Nat.card {E : Fin n → Fin n → Prop // TwoRootTerminal E a b} =
      (n-2).factorial * 3^(n-2)


structure ClosedFanSpecification : Prop where
  structureAndCount : TerminalSpecification
  fan : FanSpecification
  fuel : ∀ fuel (V : Type) [Finite V] (capacity : V → Nat) (a b p : V), Nat.card V≤fuel →
    closedFanFuel fuel V capacity a b p=predecessorMass capacity a b p
  total : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
    closedFanTotal capacity a b=terminalMass capacity a b

structure ClosedTwoHeaderSpecification : Prop where
  terminal : ClosedFanSpecification
  protectedRootOnly : ∀ root total,groupedProtectedMassKernel root [] total=if total=root then 1 else 0
  fuel : ∀ fuel first second weights,weights.length+1≤fuel →
    closedTwoHeaderFuel fuel first second weights=
      (twoRootMass (fun v => 2^(twoHeaderMassCoordinates first second weights v)-1) none (some none) : Int)
  count : ∀ first second weights,closedTwoHeaderMass first second weights=
    twoRootMass (fun v => 2^(twoHeaderMassCoordinates first second weights v)-1) none (some none)
  allLabels : ∀ (V : Type) [Finite V] (mass : V → Nat) (a b : V),a≠b →
    closedCanonicalTwoHeaderMass (mass a) (mass b)
      ((ordinaryTwoMarkListing (ordinaryListing V) a b).elements.map (fun v => mass v.val))=
      twoRootMass (fun v => 2^(mass v)-1) a b
  nonnegative : ∀ fuel first second weights,weights.length+1≤fuel → 0≤closedTwoHeaderFuel fuel first second weights
  secondMoment : ∀ n,2≤n → closedCanonicalTwoHeaderMass 1 1 (List.replicate (n-2) 1)=moment n 2

def strong (n : Nat) : Nat := Nat.card (StrongSimpleGraph (Fin n))

def headers {n : Nat} (E : Fin n → Fin n → Prop) : Nat :=
  Nat.card {h : Fin n // T1T2Collapse E h}

def distribution (n j : Nat) : Nat :=
  Nat.card {E : Fin n → Fin n → Prop // Strong E ∧ Loopless E ∧ headers E = j}

structure MomentSpecification : Prop where
  binomial : ∀ n s, s ≤ n → n.choose s * moment n s =
    ∑ j ∈ Finset.range (n+1), j.choose s * distribution n j
  inversion : ∀ n j, j ≤ n → (distribution n j : Int) =
    ∑ t ∈ Finset.range (n-j+1), (-1 : Int)^t * ((j+t).choose j : Int) *
      (n.choose (j+t) : Int) * (moment n (j+t) : Int)
  noSingleHeader : ∀ n, 2 ≤ n → ∀ E : Fin n → Fin n → Prop, Strong E → headers E ≠ 1
  singletonClassEmpty : ∀ n, 2 ≤ n → distribution n 1 = 0
  somewhereCount : ∀ n, (somewhere n : Int) = ∑ t ∈ Finset.range n,
    (-1 : Int)^(t+2) * (n.choose (t+1) : Int) * (moment n (t+1) : Int)
  oneRoot : ∀ n, 1 ≤ n → moment n 1 = strongRoot n
  allRoots : ∀ n, moment n n = everywhere n
  everywhereClass : ∀ n, everywhere n = distribution n n
  total : ∀ n, (∑ j ∈ Finset.range (n+1), distribution n j) = strong n


theorem standard_gamma_block_determinant {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V)
    (periods : ∀ v, 0 < (nodes v).fst) (payloads : ∀ v d, d ∈ (nodes v).snd → 0 < d) :
    let retained := (electionT2ActualRetainedNonrootWord vertices choice.fst (gammaExcluded choice)).map nodes
    let absent := (electionT2ActualExcludedWord vertices (gammaExcluded choice)).map nodes
    standardGammaDeterminant
      (gammaMinor (electionT2EqSourceTreeTupleNodes (nodes choice.fst) retained absent)
        ((List.finRange (retained.length+absent.length+1)).take (retained.length+1)))=
      (gammaTreeSum nodes choice.fst (fun v => ¬gammaExcluded choice v) : Int) := by sorry

theorem gamma_partition_word_length {I : Type} [Finite I]
    (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) :
    (gammaPartitionWord cycles nodes partition choices).length = Nat.card (Quotient partition) := by sorry

theorem gamma_partition_word_strictly_shorter {I : Type} [Finite I]
    (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I)
    (different : partition ≠ discretePartition I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) :
    (gammaPartitionWord cycles nodes partition choices).length < Nat.card I := by sorry

theorem gamma_unit_census {V : Type} [Finite V] (action : LabelIso V V) :
    gammaPhysicalCensus action (fun _ => [1]) = (Nat.card (GammaFixedGraph action) : Int) := by sorry

theorem gamma_empty_census (action : LabelIso (Fin 0) (Fin 0))
    (gamma : PermutationOrbit action → List Nat) : gammaPhysicalCensus action gamma = 0 := by sorry

theorem gamma_singleton_census {V : Type} [Finite V] [Subsingleton V] (base : V)
    (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat) :
    gammaPhysicalCensus action gamma = 1 := by sorry

def OrdinaryComponentPort (candidate : Nat → List Nat → Int) : Prop :=
  ∀ period word, candidate period word = electionOrdinaryPrimitive period word

theorem ordinary_component_port_native : OrdinaryComponentPort cOrdinaryPrimitive := by sorry

theorem ordinary_component_port_unique (candidate : Nat → List Nat → Int)
    (specified : OrdinaryComponentPort candidate) : candidate = cOrdinaryPrimitive := by sorry

def EveryRootFractionPort (candidate : List Nat → Rat) : Prop :=
  ∀ word, (candidate word).num = electionValidPrimitive .every word ∧
    (candidate word).den = 1

theorem every_root_fraction_port_native : EveryRootFractionPort bareEveryWordFraction := by sorry

theorem every_root_fraction_port_unique (candidate : List Nat → Rat)
    (specified : EveryRootFractionPort candidate) : candidate = bareEveryWordFraction := by sorry

theorem gamma_choice_finite (V : Type) [Finite V] : Finite (GammaChoice V) := by sorry

end

attribute [local instance] gamma_choice_finite

section

def gammaPartitionCensus {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (partition : Setoid V) (observe : List GammaNode → Int) : Int :=
  populationSum (fun choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block) =>
    populationProduct (fun block : Quotient partition =>
      gammaBlockCoefficient (partitionBlockListing vertices partition block)
        (fun v => nodes v.val) (choices block)) *
      observe ((quotientListing vertices partition).elements.map (fun block =>
        electionT2PhysicalChoiceReturnedKey (partitionBlockListing vertices partition block)
          (fun v => nodes v.val) (choices block))))


def gammaInverseSum {I : Type} [Finite I] (cycles : FiniteListing I)
    (nodes : I → GammaNode) (lookup : List GammaNode → Int) : Int :=
  populationSum (fun partition : {P : Setoid I // P ≠ discretePartition I} =>
    (-1 : Int) ^ (Nat.card I - Nat.card (Quotient partition.val) + 1) *
      gammaPartitionCensus cycles nodes partition.val lookup)


structure GammaPhysicalSpecification : Prop where
  recurrence : ∀ (V : Type) [Finite V] (vertices : FiniteListing V) (base : V)
    (action : LabelIso V V), 2 ≤ Nat.card V → ∀ gamma : PermutationOrbit action → List Nat,
    (∀ orbit d, d ∈ gamma orbit → 0 < d) →
    gammaPhysicalCensus action gamma =
      (-1 : Int) ^ (Nat.card (PermutationOrbit action) + 1) * gammaPhysicalCycle action base gamma +
      gammaInverseSum (permutationOrbitListing vertices action)
        (fun orbit => (gammaPeriod action orbit, gamma orbit)) gammaNumericCensus
  decreases : ∀ (I : Type) [Finite I] (cycles : FiniteListing I) (nodes : I → GammaNode)
    (partition : Setoid I), partition ≠ discretePartition I →
    ∀ choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block),
      (gammaPartitionWord cycles nodes partition choices).length < Nat.card I

def gammaCompilerStep (word : List GammaNode) (previous : GammaEarlier word) : Int :=
  if positive : ∀ i : Fin word.length, 0 < (word[i.val]).fst then
    let sizes := fun i : Fin word.length => (word[i.val]).fst
    let vertices := cyclicAtlasVertexListing (finListing word.length) sizes
    let action := cyclicAtlasPermutation sizes positive
    let payload := fun orbit => (word[((cyclicAtlasOrbitIndexLabels sizes positive).forward orbit).val]).snd
    match vertices.elements with
    | [] => 0
    | base :: rest => if rest = [] then 1 else
      (-1 : Int) ^ (Nat.card (PermutationOrbit action) + 1) * gammaPhysicalCycle action base payload +
        gammaInverseSum (permutationOrbitListing vertices action)
          (fun orbit => (gammaPeriod action orbit, payload orbit))
          (fun next => if smaller : next.length < word.length then previous next smaller else 0)
  else 0


def gammaCompiler (word : List GammaNode) : Int :=
  gammaCompilerStep word (fun next smaller => gammaCompiler next)
termination_by word.length
decreasing_by omega


def compiledSomePrimitive (word : List Nat) : Int :=
  if ∀ d ∈ word, 0 < d then gammaCompiler (electionT2EqInitial word) else 0

def compiledSomeElectionFixed (word : List Nat) : Int :=
  electionFixedFunctional cOrdinaryPrimitive compiledSomePrimitive word


def compiledSomeElectionNumerator (loops : Bool) (n : Nat) : Int :=
  populationSum (fun parts : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n parts
    ((arithmeticCycleClassWeight profile *
      2^(if loops then (unrestrictedCycleProfileWord profile).length else 0) : Nat) : Int) *
      compiledSomeElectionFixed (unrestrictedCycleProfileWord profile))


structure CompiledSomeElectionSpecification : Prop where
  gamma : ∀ word, GammaWordValid word → gammaCompiler word = gammaNumericCensus word
  primitive : ∀ word, compiledSomePrimitive word = electionValidPrimitive .some word
  ordinary : ∀ period word, cOrdinaryPrimitive period word = electionOrdinaryPrimitive period word
  fixed : ∀ (V : Type) [Finite V] (action : LabelIso V V),
    compiledSomeElectionFixed (unrestrictedCycleProfileWord (orbitProfile action)) =
      (Nat.card (FixedElectionGraph .some action) : Int)
  classes : ∀ n loops, compiledSomeElectionNumerator loops n =
    ((electionPhysicalOrbitNumber .some loops n * n.factorial : Nat) : Int)

end

section
universe u v w
structure RecurrenceElectionSpecification : Prop where
  normalForm : ∀ n (E : Fin n → Fin n → Prop), Loopless E → Strong E →
    ∃ N, Reach (PartitionStep E) (discretePartition (Fin n)) N ∧ PartitionNormal E N ∧
      (∀ T, Reach (PartitionStep E) (discretePartition (Fin n)) T →
        PartitionNormal E T → T=N) ∧ (PartitionOneCell N ↔ HasUnpointedHeader E)
  someComponents : ∀ n (E : Fin n → Fin n → Prop), SomeElectionReducible E ↔
    NonSourceElectionRegions E ∧
      ∀ C : SourceComponent E, ∃ h, T1T2Collapse (componentRelation E C.val) h
  everyComponents : ∀ n (E : Fin n → Fin n → Prop), EveryElectionReducible E ↔
    NonSourceElectionRegions E ∧
      ∀ C : SourceComponent E, ∀ h, T1T2Collapse (componentRelation E C.val) h
  moments : MomentSpecification
  labeledElections : ∀ mode, ∃ B D, ElectionSpecification mode B D
  massRecurrence : MassSpecification
  massEvaluation : GroupedMassEvaluationSpecification
  twoProtectedRoots : ClosedTwoHeaderSpecification
  gamma : GammaPhysicalSpecification
  determinant : StandardGammaDeterminantSpecification
  someProducer : CompiledSomeElectionSpecification
  everyProducer : BareEveryElectionSpecification


theorem recurrence_election_package : RecurrenceElectionSpecification := by sorry

end

section

theorem gamma_compiler_equation (word : List GammaNode) :
    gammaCompiler word = gammaCompilerStep word (fun next smaller => gammaCompiler next) := by sorry

end

end ReducibleFlow.Statement
