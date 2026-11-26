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
structure NumericCycleProfile where
  bound : Nat
  multiplicity : Nat → Nat
  zero : multiplicity 0 = 0
  outside : ∀ length, bound < length → multiplicity length = 0

abbrev NumericCycleProfileIndex (profile : NumericCycleProfile) :=
  Sigma (fun length : Fin (profile.bound + 1) => Fin (profile.multiplicity length.val))

def numericCycleProfileIndexLength (profile : NumericCycleProfile) : NumericCycleProfileIndex profile → Nat :=
  fun index => index.fst.val

def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n


def numericCycleCentralizerFactor (profile : NumericCycleProfile) : Nat :=
  ((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val))).prod *
  ((List.finRange (profile.bound + 1)).map
    (fun length => length.val ^ profile.multiplicity length.val)).prod

inductive ElectionOriginalElevenResidual where
  | rap | ras0 | ras1 | ra1 | rbp | rbs0 | rbs1 | rb1 | c | d | e

def sortedMassList (weights : List Nat) : List Nat :=
  weights.mergeSort (fun a b => decide (a ≤ b))

structure ElectionAVNetworkDualOps (Dual : Type) where
  zero : Dual
  one : Dual
  add : Dual→List Dual→Dual
  scale : Dual→Rat→Dual
  mul : Dual→Dual→Dual


structure ElectionAVBlockTermValues (Dual : Type) where
  link : Dual
  ring : Dual
  multiedge : Dual
  incidence : Dual
  total : Dual


def electionAVBlockLiteralIncidenceTail : List (ElectionOriginalElevenResidual×ElectionOriginalElevenResidual) :=
  [(.ras1,.d),(.ra1,.d),(.rbs0,.c),(.rbs1,.c),(.rb1,.c),
   (.c,.rbp),(.c,.d),(.c,.e),(.d,.rap),(.d,.c),(.d,.e)]

def electionAVBlockLiteralSP {Dual : Type} (ops : ElectionAVNetworkDualOps Dual)
    (s p : ElectionOriginalElevenResidual→Dual) : Dual :=
  ops.add (ops.mul (s .ras0) (p .d))
    (electionAVBlockLiteralIncidenceTail.map (fun pair=>ops.mul (s pair.fst) (p pair.snd)))

def electionAVBlockLiteralPGood {Dual : Type} (ops : ElectionAVNetworkDualOps Dual)
    (s : ElectionOriginalElevenResidual→Dual) (mC mD : Dual) : Dual :=
  let a0:=ops.add (s .ras0) [s .ras1,s .ra1]
  let b0:=ops.add (s .rbs0) [s .rbs1,s .rb1]
  let pmr:=ops.mul a0 (ops.add (ops.scale mD 2) [ops.scale ops.one (-2),ops.scale (s .d) (-1)])
  let pmb:=ops.mul b0 (ops.add (ops.scale mC 2) [ops.scale ops.one (-2),ops.scale (s .c) (-1)])
  let cross:=ops.mul (ops.add mC [ops.scale ops.one (-1)]) (ops.add mD [ops.scale ops.one (-1)])
  let ge2c:=ops.add mC [ops.scale ops.one (-1),ops.scale (s .c) (-1)]
  let ge2d:=ops.add mD [ops.scale ops.one (-1),ops.scale (s .d) (-1)]
  let pme:=ops.add (ops.scale cross 4)
    [ops.scale (ops.mul (s .c) (s .d)) (-1),ops.scale ge2c 2,ops.scale ge2d 2]
  ops.add pmr [pmb,pme]

def electionAVBlockLiteralTerms {Dual : Type} (ops : ElectionAVNetworkDualOps Dual)
    (xd x2 exchange mC mD : Dual) (s p : ElectionOriginalElevenResidual→Dual) (ring : Dual) : ElectionAVBlockTermValues Dual :=
  let pgood:=electionAVBlockLiteralPGood ops s mC mD
  let bm:=ops.scale (ops.add (ops.mul (ops.mul xd xd) pgood) [exchange]) (mkRat 1 2)
  let brm:=ops.scale (ops.mul (ops.mul xd xd) (electionAVBlockLiteralSP ops s p)) (mkRat 1 2)
  let link:=ops.scale (ops.add (ops.mul xd xd) [x2]) (mkRat 1 2)
  ⟨link,ring,bm,brm,ops.add link [ring,bm,ops.scale brm (-1)]⟩

def electionAVBlockPhi (n : Nat) : Nat :=
  ((List.range n).map (fun index=>if Nat.gcd (index+1) n=1 then 1 else 0)).sum

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

theorem numeric_cycle_profile_index_positive (profile : NumericCycleProfile) (index : NumericCycleProfileIndex profile) :
    0 < numericCycleProfileIndexLength profile index := by sorry

inductive K4Label where
  | zero | one | two | three
  deriving DecidableEq


def electionOriginalNetworkClosureTag (signature : Bool × Bool × Bool) : Nat :=
  (if signature.1=true then 2 else 0)+(if signature.2.1=true then 4 else 0)+(if signature.2.2=true then 8 else 0)

abbrev ElectionRationalCycleTable := List (List Nat × Rat)

def electionRationalCycleObservation (table : ElectionRationalCycleTable)
    (observe : List Nat → Rat) : Rat :=
  (table.map (fun entry => entry.snd*observe entry.fst)).sum

section
variable {I : Type u}
abbrev CyclicAtlasVertex (sizes : I → Nat) := Sigma (fun i => Fin (sizes i))

end

abbrev NumericCycleProfileVertex (profile : NumericCycleProfile) :=
  CyclicAtlasVertex (numericCycleProfileIndexLength profile)

section
variable {A : Type u}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

noncomputable def uniqueList (xs : List A) : List A := by
  classical
  exact xs.foldr (fun a tail => if a ∈ tail then tail else a :: tail) []

theorem uniqueList_nodup (xs : List A) : (uniqueList xs).Nodup := by sorry

noncomputable def finiteCardinality (finite : Nonempty (FiniteListing A)) : Nat :=
  (Classical.choice finite).elements.length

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
variable {V : Type u} {W : Type w}
structure LabelIso (V : Type u) (W : Type w) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w

def transportedRelation (iso : LabelIso V W) (E : V → V → Prop) (a b : W) : Prop :=
  E (iso.backward a) (iso.backward b)

end

section
variable {V : Type u}
def PermutationStep (permutation : LabelIso V V) (a b : V) : Prop :=
  b = permutation.forward a ∨ a = permutation.forward b

inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def SamePermutationOrbit (permutation : LabelIso V V) (a b : V) : Prop :=
  Reach (PermutationStep permutation) a b

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def UndirectedSupport (E : V → V → Prop) (a b : V) : Prop :=
  a ≠ b ∧ (E a b ∨ E b a)

def inside (E : V → V → Prop) (S : V → Prop) (a b : V) : Prop :=
  S a ∧ S b ∧ E a b


structure K4MinorModel (H : V → V → Prop) where
  branch : K4Label → V → Prop
  nonempty : ∀ i, ∃ v, branch i v
  connected : ∀ i a b, branch i a → branch i b → Reach (inside H (branch i)) a b
  disjoint : ∀ i j, i ≠ j → ∀ v, branch i v → branch j v → False
  adjacent : ∀ i j, i ≠ j → ∃ a b, branch i a ∧ branch j b ∧ H a b

def NoK4Minor (H : V → V → Prop) : Prop := ¬ Nonempty (K4MinorModel H)

def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

def inducedRelation (E : V → V → Prop) (S : V → Prop)
    (a b : {v : V // S v}) : Prop := E a.val b.val

def RobustSupport (E : V → V → Prop) (B : V → Prop) : Prop :=
  (∃ v, B v) ∧ Strong (inducedRelation (UndirectedSupport E) B) ∧
    ∀ x, B x → Strong (inducedRelation (UndirectedSupport E) (fun v => B v ∧ v ≠ x))

def freshSinkRelation (edges : V → V → Prop) (marks : V → Prop) : Option V → Option V → Prop
  | none, _ => False
  | some a, none => marks a
  | some a, some b => edges a b

def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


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

def PermutationInvariant (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b, E a b ↔ E (permutation.forward a) (permutation.forward b)


def RootSubsetGraph (V : Type u) (selected : V → Prop) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ ∀ h, selected h → T1T2Collapse E h}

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

noncomputable def permutationOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (PermutationOrbit permutation) := quotientListing vertices (permutationOrbitSetoid permutation)


def permutationOrbitOf (permutation : LabelIso V V) (v : V) : PermutationOrbit permutation :=
  Quotient.mk (permutationOrbitSetoid permutation) v

abbrev OrbitVertexFiber (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) :=
  {v : V // permutationOrbitOf permutation v = orbit}

noncomputable def subtypeVertices (S : V → Prop) (vertices : List V) :
    List {v : V // S v} := by
  classical
  exact vertices.filterMap (fun v => if h : S v then some ⟨v, h⟩ else none)

theorem subtypeVertices_complete {S : V → Prop} (vertices : List V)
    (cover : ∀ v, S v → v ∈ vertices) :
    ∀ w : {v : V // S v}, w ∈ subtypeVertices S vertices := by sorry

end

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

def numericCycleProfileWeight (profile : NumericCycleProfile) : Nat :=
  ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum

def cyclicPermutation (size : Nat) (positive : 0 < size) : LabelIso (Fin size) (Fin size) := by
  letI : NeZero size := ⟨Nat.ne_of_gt positive⟩
  exact {
    forward := fun v => v + 1
    backward := fun v => v - 1
    left_inverse := fun v => by grind
    right_inverse := fun v => by grind }

section
variable {A : Type u} {B : A → Type w}
def listSigma (xs : List A) (values : ∀ a, List (B a)) : List (Sigma B) :=
  xs.flatMap (fun a => (values a).map (fun b => ⟨a, b⟩))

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

def unrestrictedCycleProfileWord (profile : NumericCycleProfile) : List Nat :=
  ((sigmaListing (finListing (profile.bound + 1))
    (fun length => finListing (profile.multiplicity length.val))).elements.map
      (numericCycleProfileIndexLength profile))

section
variable {I : Type u}
def cyclicAtlasPermutation (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :
    LabelIso (CyclicAtlasVertex sizes) (CyclicAtlasVertex sizes) where
  forward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).forward v.snd⟩
  backward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).backward v.snd⟩
  left_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).left_inverse j)
  right_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).right_inverse j)

end

def numericCycleProfilePermutation (profile : NumericCycleProfile) :
    LabelIso (NumericCycleProfileVertex profile) (NumericCycleProfileVertex profile) :=
  cyclicAtlasPermutation (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)

section
variable {V C : Type}
def electionOriginalPoleClosure (edges : V → V → Prop) (first second : V)
    (forward backward : Bool) (a b : V) : Prop :=
  edges a b ∨ (forward=true ∧ a=first ∧ b=second) ∨ (backward=true ∧ a=second ∧ b=first)

def ElectionOriginalProperBlockCondition (edges : V → V → Prop) : Prop :=
  ((∀ vertex,¬edges vertex vertex) ∧ Strong edges ∧ RobustSupport edges (fun _ => True) ∧
    ∀ root,T1T2Collapse edges root) ∧ ∃ a b : V,a≠b

noncomputable def electionOriginalActualClosureSignature (edges : V → V → Prop) (first second : V) : Bool × Bool × Bool := by
  classical
  exact (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure edges first second true false)),
    decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure edges first second false true)),
    decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure edges first second true true)))


end

section
variable {A : Type u}
noncomputable def subtypeListing (listing : FiniteListing A) (P : A → Prop) :
    FiniteListing {a // P a} :=
  listingFromCover (subtypeVertices P listing.elements)
    (subtypeVertices_complete listing.elements (fun a _ => listing.complete a))

end

section
variable {V : Type u}
noncomputable def orbitVertexFiberListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) : FiniteListing (OrbitVertexFiber permutation orbit) :=
  subtypeListing vertices _

noncomputable def PermutationOrbitLength (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) : Nat :=
  finiteCardinality ⟨orbitVertexFiberListing vertices permutation orbit⟩

noncomputable def PermutationOrbitInventory (vertices : FiniteListing V) (permutation : LabelIso V V) : Nat → Nat :=
  fun length => ((permutationOrbitListing vertices permutation).elements.map
    (fun orbit => if PermutationOrbitLength vertices permutation orbit = length then 1 else 0)).sum

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
abbrev CycleFunctional := (List Nat → Rat) → Rat

abbrev BareClass := ElectionOriginalElevenResidual

def bareClassIndex : BareClass → Nat :=
  ElectionOriginalElevenResidual.rec (motive := fun _ => Nat) 0 1 2 3 4 5 6 7 8 9 10


def cMul (bound : Nat) (left right : CycleFunctional) : CycleFunctional :=
  fun observe => left (fun p => right (fun q =>
    if p.sum + q.sum ≤ bound then observe (sortedMassList (p ++ q)) else 0))

def cAdd (bound : Nat) (stocks : List CycleFunctional) : CycleFunctional :=
  fun observe => (stocks.map (fun stock => stock (fun word =>
    if word.sum ≤ bound then observe word else 0))).sum

def cX : CycleFunctional := fun observe => observe [1]

abbrev BareCell := BareClass × BareClass × BareClass


def bareSeriesRun (bound : Nat) (promoted joined : BareClass → CycleFunctional)
    (cells : List BareCell) (initial : BareClass → CycleFunctional) : BareClass → CycleFunctional :=
  cells.foldl (fun stored cell q => if bareClassIndex q=bareClassIndex cell.2.2 then
    cAdd bound [stored q,cMul bound cX (cMul bound (promoted cell.1) (joined cell.2.1))]
    else stored q) initial


def cOne : CycleFunctional := fun observe => observe []

def barePromoted (bound : Nat) (primitive : BareClass → CycleFunctional) (q : BareClass) : CycleFunctional :=
  if 8≤bareClassIndex q then cAdd bound [primitive q,cOne] else primitive q


def cZero : CycleFunctional := fun _ => 0

def bareSeriesCells : List BareCell :=
  [(.c,.c,.c),(.c,.e,.ras1),(.c,.rap,.ras1),(.c,.ras0,.ras1),(.c,.ras1,.ras1),(.c,.ra1,.c),
   (.d,.d,.d),(.d,.e,.rbs1),(.d,.rbp,.rbs1),(.d,.rbs0,.rbs1),(.d,.rbs1,.rbs1),(.d,.rb1,.d),
   (.e,.c,.ra1),(.e,.d,.rb1),(.e,.ras1,.ras0),(.e,.rbs1,.rbs0),
   (.rap,.c,.ra1),(.rap,.ras1,.ras0),(.rbp,.d,.rb1),(.rbp,.rbs1,.rbs0)]


def cScale (bound : Nat) (scalar : Rat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => scalar * stock (fun word => if word.sum ≤ bound then observe word else 0)

def cPower (bound : Nat) (stock : CycleFunctional) (k : Nat) : CycleFunctional :=
  Nat.rec cOne (fun _ previous => cMul bound previous stock) k

def cExp (bound : Nat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => ((List.range (bound+1)).map (fun k =>
    mkRat 1 k.factorial * cPower bound stock k observe)).sum

def cAdams (bound period : Nat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => stock (fun word => if word.sum * period ≤ bound
    then observe (word.map (fun d => d*period)) else 0)

def cSetExponent (bound : Nat) (stock : CycleFunctional) (k : Nat) : CycleFunctional :=
  Nat.rec cZero (fun index previous => cAdd bound [previous,
    cScale bound (mkRat 1 (index+1)) (cAdams bound (index+1) stock)]) k

def cSet (bound : Nat) (stock : CycleFunctional) : CycleFunctional :=
  cExp bound (cSetExponent bound stock bound)

def barePrimitive (bound : Nat) (series : BareClass → CycleFunctional) : BareClass → CycleFunctional :=
  let mc := cSet bound (series .c)
  let md := cSet bound (series .d)
  let a := cAdd bound [series .ras0,series .ras1,series .ra1]
  let b := cAdd bound [series .rbs0,series .rbs1,series .rb1]
  ElectionOriginalElevenResidual.rec (motive := fun _ => CycleFunctional)
    (cMul bound a (cAdd bound [cScale bound 2 md,cScale bound (-1) cOne]))
    cZero cZero cZero
    (cMul bound b (cAdd bound [cScale bound 2 mc,cScale bound (-1) cOne]))
    cZero cZero cZero
    (cAdd bound [cScale bound 2 mc,cScale bound (-2) cOne,cScale bound (-1) (series .c)])
    (cAdd bound [cScale bound 2 md,cScale bound (-2) cOne,cScale bound (-1) (series .d)])
    (cAdd bound [cScale bound 4 (cMul bound mc md),cScale bound (-2) mc,cScale bound (-2) md])


def bareStep (bound : Nat) (series : BareClass → CycleFunctional) : BareClass → CycleFunctional :=
  let promoted := barePromoted bound (barePrimitive bound series)
  let joined := fun q => cAdd bound [promoted q,series q]
  bareSeriesRun bound promoted joined bareSeriesCells (fun _ => cZero)


def bareIteration (bound fuel : Nat) : BareClass → CycleFunctional :=
  Nat.rec (fun _ => cZero) (fun _ previous => bareStep bound previous) fuel

def bareLetter (period : Nat) : CycleFunctional := fun observe=>observe [period]


def bareExchange (bound : Nat) (series : BareClass→CycleFunctional) : CycleFunctional :=
  let paired := cAdams bound 2 (series .c)
  let onepair := cAdd bound [paired,cAdams bound 2 (series .d)]
  cMul bound (bareLetter 2) (cAdd bound [cScale bound 2 (cSet bound paired),
    cScale bound (-2) cOne,cScale bound (mkRat (-1) 2) onepair])


def bareCycleOps (bound : Nat) : ElectionAVNetworkDualOps CycleFunctional where
  zero := cZero
  one := cOne
  add := fun first rest=>cAdd bound (first::rest)
  scale := fun stock scalar=>cScale bound scalar stock
  mul := cMul bound


structure BareMatrix where
  aa : CycleFunctional
  ab : CycleFunctional
  ba : CycleFunctional
  bb : CycleFunctional

def bareMatrixMul (bound : Nat) (a b : BareMatrix) : BareMatrix :=
  ⟨cAdd bound [cMul bound a.aa b.aa,cMul bound a.ab b.ba],
   cAdd bound [cMul bound a.aa b.ab,cMul bound a.ab b.bb],
   cAdd bound [cMul bound a.ba b.aa,cMul bound a.bb b.ba],
   cAdd bound [cMul bound a.ba b.ab,cMul bound a.bb b.bb]⟩


def bareMatrixOne : BareMatrix := ⟨cOne,cZero,cZero,cOne⟩

def bareRingInner (bound period : Nat) (transfer : BareMatrix) (initial : CycleFunctional)
    (steps : Nat) : BareMatrix×CycleFunctional :=
  (List.range steps).foldl (fun stored index=>
    let power := bareMatrixMul bound stored.1 transfer
    let out := if 3≤period*(index+1) then cAdd bound [stored.2,
      cScale bound (mkRat (electionAVBlockPhi period : Int) (period*(index+1)))
        (cAdd bound [power.aa,power.bb])] else stored.2
    (power,out)) (bareMatrixOne,initial)


def bareRingTransfer (bound period : Nat) (promoted : BareClass→CycleFunctional) : BareMatrix :=
  let boundary := bareLetter period
  let empty := cMul bound boundary (cAdams bound period (promoted .c))
  let occupied := cMul bound boundary (cAdd bound
    [cAdams bound period (promoted .rap),cAdams bound period (promoted .e)])
  ⟨empty,occupied,empty,cZero⟩


def bareRingRun (bound : Nat) (promoted : BareClass→CycleFunctional)
    (fuel : Nat) (initial : CycleFunctional) : CycleFunctional :=
  Nat.rec initial (fun index previous=>
    (bareRingInner bound (index+1) (bareRingTransfer bound (index+1) promoted) previous
      (bound/(index+1)+(if index+1=1 then 1 else 0))).2) fuel


def bareBlockTerms (bound : Nat) : ElectionAVBlockTermValues CycleFunctional :=
  let series := bareIteration bound (bound+3)
  let primitive := barePrimitive bound series
  let promoted := barePromoted bound primitive
  electionAVBlockLiteralTerms (bareCycleOps bound) cX (bareLetter 2)
    (bareExchange bound series) (cSet bound (series .c)) (cSet bound (series .d))
    series primitive (bareRingRun bound promoted bound cZero)

def bareBlockCoefficient (bound : Nat) (profile : NumericCycleProfile) : Rat :=
  (bareBlockTerms bound).total (fun word=>if word=unrestrictedCycleProfileWord profile then 1 else 0)

def bareCoefficient (bound : Nat) (q : BareClass) (profile : NumericCycleProfile) : Rat :=
  bareIteration bound (bound+3) q
    (fun word => if word=unrestrictedCycleProfileWord profile then 1 else 0)


def barePoleAction {V : Type} (action : LabelIso V V) :
    LabelIso (Sum (Fin 2) V) (Sum (Fin 2) V) where
  forward := Sum.map id action.forward
  backward := Sum.map id action.backward
  left_inverse := fun v => by cases v <;> simp [action.left_inverse]
  right_inverse := fun v => by cases v <;> simp [action.right_inverse]


def bareLast : Fin 2 := ⟨1,by decide⟩


def bareFirst : Fin 2 := ⟨0,by decide⟩

def bareBranchCondition {V : Type} (edges : Sum (Fin 2) V→Sum (Fin 2) V→Prop) : Prop :=
  let first := Sum.inl bareFirst
  let last := Sum.inl bareLast
  let closure := electionOriginalPoleClosure edges first last true true
  Loopless edges ∧ RobustSupport closure (fun _=>True) ∧ NoK4Minor (UndirectedSupport closure) ∧
    Nonempty V ∧ Strong (fun a b=>edges (Sum.inr a) (Sum.inr b) ∨ edges (Sum.inr b) (Sum.inr a)) ∧
    ¬edges first last ∧ ¬edges last first


def bareQuery (tag : Nat) (series promoteA promoteB survival : Bool) : BareClass→Prop :=
  ElectionOriginalElevenResidual.rec (motive := fun _=>Prop)
    (tag=2 ∧ promoteA=false ∧ series=false ∧ survival=false)
    (tag=2 ∧ promoteA=false ∧ series=true ∧ survival=false)
    (tag=2 ∧ promoteA=false ∧ series=true ∧ survival=true)
    (tag=2 ∧ promoteA=true)
    (tag=4 ∧ promoteB=false ∧ series=false ∧ survival=false)
    (tag=4 ∧ promoteB=false ∧ series=true ∧ survival=false)
    (tag=4 ∧ promoteB=false ∧ series=true ∧ survival=true)
    (tag=4 ∧ promoteB=true) (tag=10) (tag=12) (tag=14)


def barePrefix {V : Type} (both : Bool) (edges : V→V→Prop) (first : V) :
    Option V→Option V→Prop
  | none,none => False
  | none,some v => v=first
  | some v,none => v=first ∧ both=true
  | some a,some b => edges a b


def bareResidualCondition {V : Type} (edges : Sum (Fin 2) V→Sum (Fin 2) V→Prop)
    (q : BareClass) : Prop :=
  let first := Sum.inl bareFirst
  let last := Sum.inl bareLast
  bareQuery
    (electionOriginalNetworkClosureTag (electionOriginalActualClosureSignature edges first last))
    (decide (∃ joint,¬Reach (deleteVertex (UndirectedSupport edges) (Sum.inr joint)) first last))
    (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (freshSinkRelation edges (fun v=>v=first)) none (some last) true true)))
    (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (barePrefix false edges first) none (some last) true true)))
    (decide (∃ forward backward : Bool,(forward=true ∨ backward=true) ∧
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (barePrefix true edges first) none (some last) forward backward))) q


def barePhysicalCount {V : Type} (action : LabelIso V V) (q : BareClass) : Nat :=
  Nat.card {edges : Sum (Fin 2) V→Sum (Fin 2) V→Prop //
    bareBranchCondition edges ∧ transportedRelation (barePoleAction action) edges=edges ∧
      bareResidualCondition edges q}


def bareObservation (tables : BareClass → ElectionRationalCycleTable) : BareClass → CycleFunctional :=
  fun q => electionRationalCycleObservation (tables q)

structure BareAlgebraSpecification : Prop where
  seed : ∀ bound, bareIteration bound 0=fun _=>cZero
  closed : ∀ bound, 0<bound → bareStep bound (bareIteration bound (bound+3))=bareIteration bound (bound+3)
  stable : ∀ bound, 0<bound → ∀ fuel, bound+3≤fuel → bareIteration bound fuel=bareIteration bound (bound+3)
  unique : ∀ bound, 0<bound → ∀ candidate : BareClass → ElectionRationalCycleTable,
    (∀ q, bareStep bound (bareObservation candidate) q=bareObservation candidate q) →
      bareObservation candidate=bareIteration bound (bound+3)

structure BareGraphSpecification : Prop where
  algebra : BareAlgebraSpecification
  normalization : ∀ (V : Type) (vertices : FiniteListing V) (action : LabelIso V V)
    (profile : NumericCycleProfile), PermutationOrbitInventory vertices action=profile.multiplicity →
    ∀ bound, 0<bound → ∀ q, bareCoefficient bound q profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (barePhysicalCount action q : Int) (numericCycleCentralizerFactor profile) else 0
  coefficient : ∀ bound, 0<bound → ∀ (q : BareClass) (profile : NumericCycleProfile),
    bareCoefficient bound q profile =
      if numericCycleProfileWeight profile≤bound then
        mkRat (barePhysicalCount (numericCycleProfilePermutation profile) q : Int)
          (numericCycleCentralizerFactor profile) else 0
  compatible : ∀ first last, 0<first → 0<last → ∀ q profile,
    numericCycleProfileWeight profile≤first → numericCycleProfileWeight profile≤last →
      bareCoefficient first q profile=bareCoefficient last q profile

def bareBlockPhysicalCount {V : Type} (action : LabelIso V V) : Nat :=
  Nat.card {graph : {edges : V→V→Prop // ElectionOriginalProperBlockCondition edges} //
    transportedRelation action graph.val=graph.val}

structure BareBlockSpecification : Prop where
  series : BareGraphSpecification
  normalization : ∀ (V : Type) (vertices : FiniteListing V) (action : LabelIso V V)
    (profile : NumericCycleProfile), PermutationOrbitInventory vertices action=profile.multiplicity →
    ∀ bound, 0<bound → bareBlockCoefficient bound profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (bareBlockPhysicalCount action : Int) (numericCycleCentralizerFactor profile) else 0
  coefficient : ∀ bound, 0<bound → ∀ profile, bareBlockCoefficient bound profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (bareBlockPhysicalCount (numericCycleProfilePermutation profile) : Int)
          (numericCycleCentralizerFactor profile) else 0
  compatible : ∀ first last, 0<first → 0<last → ∀ profile,
    numericCycleProfileWeight profile≤first → numericCycleProfileWeight profile≤last →
      bareBlockCoefficient first profile=bareBlockCoefficient last profile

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

def cTreeStep (bound : Nat) (tree : CycleFunctional) : CycleFunctional :=
  let forest := cSet bound tree
  let cone := cMul bound cX (cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne])
  let child := cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne, cScale bound (-1) tree]
  cMul bound cone child

def cPrefix (bound : Nat) (stock : CycleFunctional) (word : List Nat) : CycleFunctional :=
  word.foldl (fun accumulator period => cMul bound accumulator (cAdams bound period stock)) cOne

def cCompose (bound : Nat) (outer inner : CycleFunctional) : CycleFunctional :=
  fun observe => outer (fun word => cPrefix bound inner word observe)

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

def cArticulation (bound : Nat) : CycleFunctional :=
  cMul bound cX (cOperands (bound-1)).rooted


def cKillFirst (stock : CycleFunctional) : CycleFunctional := fun observe =>
  stock (fun word => if 1 ∈ word then 0 else observe word)


def blockTreeDerangement (block : Nat → CycleFunctional) (bound : Nat) : CycleFunctional :=
  cCompose bound (cKillFirst (block bound)) (cArticulation bound)


def cUnpointedFixed (profile : NumericCycleProfile) : Nat :=
  Nat.card {graph : RootSubsetGraph (NumericCycleProfileVertex profile) (fun _ => True) //
    PermutationInvariant (numericCycleProfilePermutation profile) graph.val}


def cPoint (bound : Nat) (stock : CycleFunctional) : CycleFunctional := fun observe =>
  stock (fun word => if (word.erase 1).sum ≤ bound then
    (word.count 1 : Rat) * observe (sortedMassList (word.erase 1)) else 0)


def blockTreeBody (block : Nat → CycleFunctional) (pointed : Bool) (bound : Nat) : CycleFunctional :=
  Bool.casesOn pointed (block bound) (cPoint bound (block (bound+1)))


def blockTreeStep (block : Nat → CycleFunctional) (bound : Nat) (root : CycleFunctional) : CycleFunctional :=
  cMul bound cX (cSet bound (cCompose bound (blockTreeBody block true bound) root))


def blockTreeRoot (block : Nat → CycleFunctional) (bound : Nat) : CycleFunctional :=
  cIterate (blockTreeStep block bound) (bound+1)


def blockTreeIndex (block : Nat → CycleFunctional) (bound : Nat) : CycleFunctional :=
  let root := blockTreeRoot block bound
  cAdd bound [root, cCompose bound (blockTreeBody block false bound) root,
    cScale bound (-1) (cMul bound root (cCompose bound (blockTreeBody block true bound) root))]


structure BlockTreeSpecification (block : Nat → CycleFunctional) : Prop where
  convergence : ∀ bound, blockTreeRoot block bound = cArticulation bound
  coefficient : ∀ bound profile, 0 < numericCycleProfileWeight profile →
    numericCycleProfileWeight profile ≤ bound →
      blockTreeIndex block bound (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0) =
        mkRat (cUnpointedFixed profile : Int) (numericCycleCentralizerFactor profile)
  compatible : ∀ first last profile, 0 < numericCycleProfileWeight profile →
    numericCycleProfileWeight profile ≤ first → numericCycleProfileWeight profile ≤ last →
      blockTreeIndex block first (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0) =
        blockTreeIndex block last (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0)
  specialization : ∀ bound, blockTreeDerangement block bound = cKillFirst (blockTreeIndex block bound)
  derangement : ∀ bound profile, 0 < numericCycleProfileWeight profile →
    numericCycleProfileWeight profile ≤ bound → profile.multiplicity 1 = 0 →
      blockTreeDerangement block bound (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0) =
        mkRat (cUnpointedFixed profile : Int) (numericCycleCentralizerFactor profile)


def bareCompleteBlock (bound : Nat) : CycleFunctional :=
  Nat.casesOn bound cZero (fun previous=>(bareBlockTerms (previous+1)).total)

structure BareUnpointedSpecification : Prop where
  blocks : BareBlockSpecification
  blockTree : BlockTreeSpecification bareCompleteBlock

theorem bare_unpointed_package : BareUnpointedSpecification := by sorry

end ReducibleFlow.Statement
