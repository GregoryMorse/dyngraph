module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
universe u v w

section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
def sortedMassList (weights : List Nat) : List Nat :=
  weights.mergeSort (fun a b => decide (a ≤ b))

abbrev MassValueClass (weights : List Nat) := {w : Nat // w ∈ weights}

def uniqueMassValues : List Nat → List Nat
  | [] => []
  | w :: weights => if w ∈ uniqueMassValues weights then uniqueMassValues weights else w :: uniqueMassValues weights

def sortedMassValues (weights : List Nat) : List Nat := sortedMassList (uniqueMassValues weights)

theorem mem_sorted_mass_values {w : Nat} (weights : List Nat) :
    w ∈ sortedMassValues weights ↔ w ∈ weights := by sorry

theorem sorted_mass_values_nodup (weights : List Nat) : (sortedMassValues weights).Nodup := by sorry

section
variable {C : Type w}
def expandMassHistogram (labels : List C) (mass : C → Nat) (counts : C → Nat) : List Nat :=
  labels.flatMap (fun c => List.replicate (counts c) (mass c))

end

def compactMassRemainder (weights selected : List Nat) : List Nat :=
  sortedMassList (expandMassHistogram (sortedMassValues weights) id
    (fun w => weights.count w - selected.count w))

section
variable {A : Type u}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

end

section
variable {V : Type u}
def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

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

def StrongSimpleGraph (V : Type u) := {E : V → V → Prop // Strong E ∧ Loopless E}

def SomewhereStrongGraph (V : Type u) :=
  {graph : StrongSimpleGraph V // ∃ h, T1T2Collapse graph.val h}

end

section
variable {A : Type u} {B : Type w}
theorem nodup_map_on {xs : List A} {f : A → B} (nodup : xs.Nodup)
    (injective : ∀ a, a ∈ xs → ∀ b, b ∈ xs → f a = f b → a = b) :
    (xs.map f).Nodup := by sorry

end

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

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
def groupedMassCycle (weights : List Nat) : Int :=
  (-1 : Int)^(weights.length+1)*
    ((weights.length-1).factorial*(weights.map (fun w => 2^w-1)).prod : Nat)

abbrev GroupedMassChoice (weights : List Nat) :=
  ∀ w : MassValueClass weights, Fin (weights.count w.val+1)

def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

instance grouped_mass_classes_finite (weights : List Nat) : Finite (MassValueClass weights) := by sorry

def groupedMassMoment (weights : List Nat) (counts : GroupedMassChoice weights) (weight : Nat → Nat) : Nat :=
  populationSum (fun w : MassValueClass weights => (counts w).val*weight w.val)


def groupedMassFactor (weights : List Nat) (counts : GroupedMassChoice weights) : Int :=
  (-1 : Int)^(weights.length-groupedMassMoment weights counts (fun _ => 1)) *
    ((if weights.length=1 then groupedMassMoment weights counts (fun _ => 1) else
      groupedMassMoment weights counts (fun w => 2^w-1)^(weights.length-2) *
        groupedMassMoment weights counts (fun w => (2^w-1)*2^(groupedMassMoment weights counts id-w)) : Nat) : Int)


instance grouped_mass_choices_finite (weights : List Nat) : Finite (GroupedMassChoice weights) := by sorry

def populationProduct {A : Type u} [Finite A] {R : Type v} [CommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∏ a, weight a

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

section
variable {V : Type u} [Finite V]
def massWeight (capacity : V → Nat) (E : V → V → Prop) : Nat :=
  populationProduct (fun v => capacity v ^ Nat.card {w : V // E v w})

end

section
variable {V : Type u} [Finite V]
instance finiteSomewhereGraphs [Finite V] : Finite (SomewhereStrongGraph V) := by sorry

end

section
variable {V : Type u} [Finite V]
def headerMass (capacity : V → Nat) : Nat :=
  populationSum (fun graph : SomewhereStrongGraph V => massWeight capacity graph.val.val)

end

section
variable {V : Type u} [Finite V]
def retainedMass (weight : V → Nat) (allowed : V → Prop) : Nat :=
  populationSum (fun v : {v : V // allowed v} => weight v.val)

end

section
variable {V : Type u} [Finite V]
def unsignedBlock (weight : V → Nat) (allowed : V → Prop) : Nat :=
  if Nat.card V=1 then Nat.card {v : V // allowed v} else
    populationSum (fun v : {v : V // allowed v} => 2^weight v.val-1) ^ (Nat.card V-2) *
      populationSum (fun v : {v : V // allowed v} =>
        (2^weight v.val-1)*2^(retainedMass weight allowed-weight v.val))

end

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

theorem grouped_mass_evaluation_package : GroupedMassEvaluationSpecification := by sorry

end ReducibleFlow.Statement
