module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent statement with native-order, self-contained parameters.
All mathematical clauses remain; eight data values have explicit total specifications. -/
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

def RootSubsetGraph (V : Type u) (selected : V → Prop) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ ∀ h, selected h → T1T2Collapse E h}

def attachReturn {V : Type u}
    (E : V → V → Prop) (u h : V) : Option V → Option V → Prop
  | some a, some b => E a b
  | some a, none => a = u
  | none, some b => b = h
  | none, none => False

def SeseBlockStructure (V : Type u) :=
  {triple : (V → V → Prop) × (V × V) //
    (∀ x, ¬ triple.1 x x) ∧ Strong triple.1 ∧
      ∀ root, T1T2Collapse (attachReturn triple.1 triple.2.2 triple.2.1) root}

abbrev RationalSeries := Nat → Rat

def Acyclic {V : Type u} (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

def deleteVertex {V : Type u} (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b

def ValidFlatGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Acyclic (deleteVertex E h) ∧
    (∀ v, ¬ E v v) ∧ (∀ root, T1T2Collapse E root)}

def returnLeafBase {V : Type u} (F : Option V → Option V → Prop) (a b : V) : Prop := F (some a) (some b)

structure ReturnLeafCertificate {V : Type u}
    (h : V) (F : Option V → Option V → Prop) : Prop where
  baseStrong : Strong (returnLeafBase F)
  flat : Acyclic (deleteVertex F (some h))
  loopless : ∀ v, ¬ F v v
  everywhere : ∀ root, T1T2Collapse F root
  outgoing : ∀ v, F none v ↔ v = some h
  incoming : ∃ u, ∀ v, F v none ↔ v = some u

def ReturnLeafGraph (V : Type u) (h : V) :=
  {F : Option V → Option V → Prop // ReturnLeafCertificate h F}

def sortedMassList (weights : List Nat) : List Nat :=
  weights.mergeSort (fun a b => decide (a ≤ b))

structure LabelIso (V : Type u) (W : Type w) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w

def PermutationInvariant {V : Type u} (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b, E a b ↔ E (permutation.forward a) (permutation.forward b)

structure NumericCycleProfile where
  bound : Nat
  multiplicity : Nat → Nat
  zero : multiplicity 0 = 0
  outside : ∀ length, bound < length → multiplicity length = 0

local notation "natPower" => (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat _)))

def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n

def numericCycleCentralizerFactor (profile : NumericCycleProfile) : Nat :=
  (@List.prod Nat _ (@One.ofOfNat1 Nat _) ((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val)))) *
  (@List.prod Nat _ (@One.ofOfNat1 Nat _) ((List.finRange (profile.bound + 1)).map
    (fun length => natPower length.val (profile.multiplicity length.val))))

def PermutationStep {V : Type u} (permutation : LabelIso V V) (a b : V) : Prop :=
  b = permutation.forward a ∨ a = permutation.forward b

def SamePermutationOrbit {V : Type u} (permutation : LabelIso V V) (a b : V) : Prop :=
  Reach (PermutationStep permutation) a b

def permutationOrbitSetoid {V : Type u} (permutation : LabelIso V V) : Setoid V :=
  ⟨SamePermutationOrbit permutation, by sorry⟩

def PermutationOrbit {V : Type u} (permutation : LabelIso V V) := Quotient (permutationOrbitSetoid permutation)

def permutationOrbitOf {V : Type u}
    (permutation : LabelIso V V) (v : V) : PermutationOrbit permutation :=
  Quotient.mk (permutationOrbitSetoid permutation) v

abbrev OrbitVertexFiber {V : Type u}
    (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) :=
  {v : V // permutationOrbitOf permutation v = orbit}

structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, by sorry, by sorry⟩

def numericCycleProfileWeight (profile : NumericCycleProfile) : Nat :=
  @List.sum Nat _ (@Zero.ofOfNat0 Nat _) ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val))

abbrev NumericCycleProfileIndex (profile : NumericCycleProfile) :=
  Sigma (fun length : Fin (profile.bound + 1) => Fin (profile.multiplicity length.val))

def numericCycleProfileIndexLength (profile : NumericCycleProfile) : NumericCycleProfileIndex profile → Nat :=
  fun index => index.fst.val

def listSigma {A : Type u} {B : A → Type w}
    (xs : List A) (values : ∀ a, List (B a)) : List (Sigma B) :=
  xs.flatMap (fun a => (values a).map (fun b => ⟨a, b⟩))

def sigmaListing {A : Type u} {B : A → Type w}
    (first : FiniteListing A) (second : ∀ a, FiniteListing (B a)) :
    FiniteListing (Sigma B) :=
  ⟨listSigma first.elements (fun a => (second a).elements),
    by sorry, by sorry⟩

def unrestrictedCycleProfileWord (profile : NumericCycleProfile) : List Nat :=
  ((sigmaListing (finListing (profile.bound + 1))
    (fun length => finListing (profile.multiplicity length.val))).elements.map
      (numericCycleProfileIndexLength profile))

inductive ElectionOriginalElevenResidual where
  | rap | ras0 | ras1 | ra1 | rbp | rbs0 | rbs1 | rb1 | c | d | e

structure ElectionAVNetworkDualOps (Dual : Type) where
  zero : Dual
  one : Dual
  add : Dual→ List Dual→ Dual
  scale : Dual→ Rat→ Dual
  mul : Dual→ Dual→ Dual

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
    (s p : ElectionOriginalElevenResidual→ Dual) : Dual :=
  ops.add (ops.mul (s .ras0) (p .d))
    (electionAVBlockLiteralIncidenceTail.map (fun pair=>ops.mul (s pair.fst) (p pair.snd)))

def electionAVBlockLiteralPGood {Dual : Type} (ops : ElectionAVNetworkDualOps Dual)
    (s : ElectionOriginalElevenResidual→ Dual) (mC mD : Dual) : Dual :=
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
    (xd x2 exchange mC mD : Dual) (s p : ElectionOriginalElevenResidual→ Dual) (ring : Dual) : ElectionAVBlockTermValues Dual :=
  let pgood:=electionAVBlockLiteralPGood ops s mC mD
  let bm:=ops.scale (ops.add (ops.mul (ops.mul xd xd) pgood) [exchange]) (mkRat 1 2)
  let brm:=ops.scale (ops.mul (ops.mul xd xd) (electionAVBlockLiteralSP ops s p)) (mkRat 1 2)
  let link:=ops.scale (ops.add (ops.mul xd xd) [x2]) (mkRat 1 2)
  ⟨link,ring,bm,brm,ops.add link [ring,bm,ops.scale brm (-1)]⟩

def electionAVBlockPhi (n : Nat) : Nat :=
  @List.sum Nat _ (@Zero.ofOfNat0 Nat _) ((List.range n).map (fun index=>if Nat.gcd (index+1) n=1 then 1 else 0))

def electionOriginalPoleClosure {V : Type} (edges : V → V → Prop) (first second : V)
    (forward backward : Bool) (a b : V) : Prop :=
  edges a b ∨ (forward=true ∧ a=first ∧ b=second) ∨ (backward=true ∧ a=second ∧ b=first)

def UndirectedSupport {V : Type u} (E : V → V → Prop) (a b : V) : Prop :=
  a ≠ b ∧ (E a b ∨ E b a)

def inside {V : Type u} (E : V → V → Prop) (S : V → Prop) (a b : V) : Prop :=
  S a ∧ S b ∧ E a b

inductive K4Label where
  | zero | one | two | three
  deriving DecidableEq

structure K4MinorModel {V : Type u}
    (H : V → V → Prop) where
  branch : K4Label → V → Prop
  nonempty : ∀ i, ∃ v, branch i v
  connected : ∀ i a b, branch i a → branch i b → Reach (inside H (branch i)) a b
  disjoint : ∀ i j, i ≠ j → ∀ v, branch i v → branch j v → False
  adjacent : ∀ i j, i ≠ j → ∃ a b, branch i a ∧ branch j b ∧ H a b

def NoK4Minor {V : Type u} (H : V → V → Prop) : Prop := ¬ Nonempty (K4MinorModel H)

def inducedRelation {V : Type u} (E : V → V → Prop) (S : V → Prop) (a b : {v : V // S v}) : Prop := E a.val b.val

def RobustSupport {V : Type u} (E : V → V → Prop) (B : V → Prop) : Prop :=
  (∃ v, B v) ∧ Strong (inducedRelation (UndirectedSupport E) B) ∧
    ∀ x, B x → Strong (inducedRelation (UndirectedSupport E) (fun v => B v ∧ v ≠ x))

def freshSinkRelation {V : Type u}
    (edges : V → V → Prop) (marks : V → Prop) : Option V → Option V → Prop
  | none, _ => False
  | some a, none => marks a
  | some a, some b => edges a b

def ElectionOriginalProperBlockCondition {V : Type} (edges : V → V → Prop) : Prop :=
  ((∀ vertex,¬edges vertex vertex) ∧ Strong edges ∧ RobustSupport edges (fun _ => True) ∧
    ∀ root,T1T2Collapse edges root) ∧ ∃ a b : V,a≠b

noncomputable def electionOriginalActualClosureSignature {V : Type}
    (edges : V → V → Prop) (first second : V) : Bool × Bool × Bool := by
  classical
  exact (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure edges first second true false)),
    decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure edges first second false true)),
    decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure edges first second true true)))

def electionOriginalNetworkClosureTag (signature : Bool × Bool × Bool) : Nat :=
  (if signature.1=true then 2 else 0)+(if signature.2.1=true then 4 else 0)+(if signature.2.2=true then 8 else 0)

def transportedRelation {V : Type u} {W : Type w}
    (iso : LabelIso V W) (E : V → V → Prop) (a b : W) : Prop :=
  E (iso.backward a) (iso.backward b)

abbrev ElectionRationalCycleTable := List (List Nat × Rat)

def electionRationalCycleObservation (table : ElectionRationalCycleTable)
    (observe : List Nat → Rat) : Rat :=
  @List.sum Rat _ (@Zero.ofOfNat0 Rat _) (table.map (fun entry => entry.snd*observe entry.fst))

structure GraphIso {V : Type u} {W : Type w}
    (E : V → V → Prop) (F : W → W → Prop) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w
  edge_iff : ∀ a b, E a b ↔ F (forward a) (forward b)

def RootedIsomorphic {V : Type u} (root : V) (E F : V → V → Prop) : Prop :=
  ∃ iso : GraphIso E F, iso.forward root = root

def rootedFamilySetoid {V : Type u} (root : V) (P : (V → V → Prop) → Prop) : Setoid {E // P E} := by sorry

def SameSCC {V : Type u} (E : V → V → Prop) (a b : V) : Prop :=
  Reach E a b ∧ Reach E b a

def DeletedSCC {V : Type u} (E : V → V → Prop) (root t v : V) : Prop :=
  v ≠ root ∧ SameSCC (deleteVertex E root) t v

def ElectionOriginalUniqueEntryEdge {V : Type} (E : V→ V→ Prop) : Prop :=
  Strong E ∧ ∀ root t,t≠root→∃ edge : V×V,
    (¬DeletedSCC E root t edge.fst ∧ DeletedSCC E root t edge.snd ∧ E edge.fst edge.snd) ∧
      ∀ other : V×V,(¬DeletedSCC E root t other.fst ∧ DeletedSCC E root t other.snd ∧ E other.fst other.snd)→ other=edge

def Flow {V : Type u} (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v

structure RootedParentTree (V : Type u) (h : V) where
  parent : V → V
  root : parent h = h
  acyclic : Acyclic (fun a b => b ≠ h ∧ a = parent b)
  flow : Flow (fun a b => b ≠ h ∧ a = parent b) h

def TreeArc {V : Type u} {h : V} (tree : RootedParentTree V h) (a b : V) : Prop :=
  b ≠ h ∧ a = tree.parent b

def doubledTree {V : Type u} {h : V} (tree : RootedParentTree V h) (a b : V) : Prop :=
  TreeArc tree a b ∨ TreeArc tree b a

def Dominates {V : Type u} (E : V → V → Prop) (root x target : V) : Prop :=
  x = root ∨ x = target ∨ ¬ Reach (deleteVertex E x) root target

def HUreducible {V : Type u} (E : V → V → Prop) (root : V) : Prop :=
  ∃ F : V → V → Prop,
    (∀ u v, F u v → E u v) ∧
    Acyclic F ∧
    (∀ u v, E u v → ¬ F u v → Dominates E root v u)

def SingleEntryAfterDeletion {V : Type u} (E : V → V → Prop) : Prop :=
  ∀ root t, t ≠ root →
    ∀ u v p q, ¬ DeletedSCC E root t u → DeletedSCC E root t v →
      ¬ DeletedSCC E root t p → DeletedSCC E root t q →
      E u v → E p q → v = q

def returnRelation {V : Type u}
    (E : V → V → Prop) (S : V → Prop) (b : {w // S w}) :
    Option {w // S w} → Option {w // S w} → Prop
  | some a, some d => E a.val d.val
  | some a, none => ∃ w, ¬ S w ∧ E a.val w
  | none, some d => d = b
  | none, none => False

def RootReturnCertificates {V : Type u} (E : V → V → Prop) (h : V) : Prop :=
  ∀ t, t ≠ h → ∃ b : {q // DeletedSCC E h t q},
    (∀ a d, ¬ DeletedSCC E h t a → DeletedSCC E h t d → E a d → d = b.val) ∧
      ∀ root, T1T2Collapse (returnRelation E (DeletedSCC E h t) b) root

def ChildRegion {V : Type u} (E : V → V → Prop) (S : V → Prop) (root t v : V) : Prop :=
  S v ∧ DeletedSCC (inside E S) root t v

inductive EntryHierarchy {V : Type u}
    (E : V → V → Prop) : (V → Prop) → V → Prop where
  | node {S root}
      (rootIn : S root)
      (entry : ∀ u v, ¬ S u → S v → E u v → v = root)
      (header : V → V)
      (headerIn : ∀ t, S t → t ≠ root → ChildRegion E S root t (header t))
      (children : ∀ t, S t → t ≠ root →
        EntryHierarchy E (ChildRegion E S root t) (header t)) :
      EntryHierarchy E S root

inductive HierarchyDescent {V : Type u}
    (E : V → V → Prop) (S : V → Prop) (root : V) :
    (V → Prop) → V → Prop where
  | self : HierarchyDescent E S root S root
  | child {P : V → Prop} {p t e : V}
      (parent : HierarchyDescent E S root P p)
      (member : P t) (different : t ≠ p)
      (headerIn : ChildRegion E P p t e)
      (certificate : EntryHierarchy E (ChildRegion E P p t) e) :
      HierarchyDescent E S root (ChildRegion E P p t) e

def sccSetoid {V : Type u} (E : V → V → Prop) : Setoid V := by sorry

def Component {V : Type u} (E : V → V → Prop) := Quotient (sccSetoid E)

def DominatorCone {V : Type u} (E : V → V → Prop) (h x v : V) : Prop := Dominates E h x v

def UniqueConeEscapeTargets {V : Type u} (E : V → V → Prop) (h : V) : Prop :=
  ∀ x, x ≠ h → ∀ a d p q,
    DominatorCone E h x a → ¬ DominatorCone E h x d →
    DominatorCone E h x p → ¬ DominatorCone E h x q → E a d → E p q → d = q

def componentOf {V : Type u} (E : V → V → Prop) (v : V) : Component E :=
  Quotient.mk (sccSetoid E) v

def quotientRelation {V : Type u} {Q : Type v} (E : V → V → Prop) (f : V → Q) (a b : Q) : Prop :=
  a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ E x y

def rootSkeleton {V : Type u} (E : V → V → Prop) (h : V) :=
  quotientRelation E (componentOf (deleteVertex E h))

def ExitSource {V : Type u} (E : V → V → Prop) (S : V → Prop) (a : V) : Prop :=
  S a ∧ ∃ b, ¬ S b ∧ E a b

def MaximalBiconnectedBlock {V : Type u} (E : V → V → Prop) (B : V → Prop) : Prop :=
  RobustSupport E B ∧ ∀ S, RobustSupport E S →
    (∀ v, B v → S v) → ∀ v, S v → B v

def protectedOptionLabels {V : Type u} {W : Type w}
    (iso : LabelIso V W) : LabelIso (Option V) (Option W) := by sorry

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators

def everywhere (n : Nat) : Nat := Nat.card (RootSubsetGraph (Fin n) (fun _ => True))

def blocks (n : Nat) : Nat := Nat.card (SeseBlockStructure (Fin n))

-- Preserve the original module boundary for matcher memoization only.

def sShift (f : RationalSeries) : RationalSeries | 0 => 0 | n+1 => f n

def sExp (f : RationalSeries) : RationalSeries
  | 0 => 1
  | n+1 => mkRat 1 (n+1) * (@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange (n+1)).map (fun i =>
      (i.val+1 : Nat)*f (i.val+1)*sExp f (n-i.val))))
termination_by n => n
decreasing_by omega

def sProduct (f g : RationalSeries) : RationalSeries :=
  fun n => (@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange (n+1)).map (fun i => f i.val*g (n-i.val))))

def sOne : RationalSeries := fun n => if n=0 then 1 else 0

def numerator (tau : RationalSeries) : RationalSeries :=
  sProduct (sProduct tau (sExp tau)) (fun n => 2*sExp tau n-sOne n)

def flat (n : Nat) : Nat := Nat.card (ValidFlatGraph (Fin (n+1)) (0 : Fin (n+1)))

def flatCoefficients : RationalSeries := fun n => mkRat (flat n : Int) n.factorial

def denominator (tau : RationalSeries) : RationalSeries :=
  fun n => 2*sExp tau n-sOne n-2*sProduct tau (sExp tau) n

def returns (n : Nat) : Nat := Nat.card (ReturnLeafGraph (Fin (n+1)) (0 : Fin (n+1)))

def returnCoefficients : RationalSeries := fun n => mkRat (returns n : Int) n.factorial

def sPower (f : RationalSeries) : Nat → RationalSeries := Nat.rec sOne (fun _ previous => sProduct previous f)

def sCompose (f g : RationalSeries) : RationalSeries :=
  fun n => (@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange (n+1)).map (fun k => f k.val*sPower g k.val n)))

structure SeriesSpecification (tau marked blockSeries : RationalSeries) : Prop where
  tauZero : tau 0=0
  flat : flatCoefficients=sExp tau
  tauEquation : tau=sShift (sProduct
    (fun n => 2*sExp tau n-sOne n)
    (fun n => 2*sExp tau n-sOne n-tau n))
  denominatorUnit : denominator tau 0=1
  markedEquation : sProduct (denominator tau) marked=numerator tau
  returns : returnCoefficients=fun n => sExp tau n+marked n
  blockZero : blockSeries 0=0
  blockEquation : blockSeries=sShift (sCompose returnCoefficients blockSeries)

abbrev CycleFunctional := (List Nat → Rat) → Rat

def cX : CycleFunctional := fun observe => observe [1]

def cScale (bound : Nat) (scalar : Rat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => scalar * stock (fun word => if word.sum ≤ bound then observe word else 0)

def cMul (bound : Nat) (left right : CycleFunctional) : CycleFunctional :=
  fun observe => left (fun p => right (fun q =>
    if p.sum + q.sum ≤ bound then observe (sortedMassList (p ++ q)) else 0))

def cAdd (bound : Nat) (stocks : List CycleFunctional) : CycleFunctional :=
  fun observe => (@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) (stocks.map (fun stock => stock (fun word =>
    if word.sum ≤ bound then observe word else 0))))

def cOne : CycleFunctional := fun observe => observe []

def cPower (bound : Nat) (stock : CycleFunctional) (k : Nat) : CycleFunctional :=
  Nat.rec cOne (fun _ previous => cMul bound previous stock) k

def cExp (bound : Nat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => (@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.range (bound+1)).map (fun k =>
    mkRat 1 k.factorial * cPower bound stock k observe)))

def cAdams (bound period : Nat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => stock (fun word => if word.sum * period ≤ bound
    then observe (word.map (fun d => d*period)) else 0)

def cZero : CycleFunctional := fun _ => 0

def cSetExponent (bound : Nat) (stock : CycleFunctional) (k : Nat) : CycleFunctional :=
  Nat.rec cZero (fun index previous => cAdd bound [previous,
    cScale bound (mkRat 1 (index+1)) (cAdams bound (index+1) stock)]) k

def cSet (bound : Nat) (stock : CycleFunctional) : CycleFunctional :=
  cExp bound (cSetExponent bound stock bound)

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

def cKillFirst (stock : CycleFunctional) : CycleFunctional := fun observe =>
  stock (fun word => if 1 ∈ word then 0 else observe word)

def cardinalUnpointedFixed {V : Type} (action : LabelIso V V) : Nat :=
  Nat.card {graph : RootSubsetGraph V (fun _ => True) //
    PermutationInvariant action graph.val}

def cardinalCycleInventory {V : Type} (action : LabelIso V V) (length : Nat) : Nat :=
  Nat.card {orbit : PermutationOrbit action //
    Nat.card (OrbitVertexFiber action orbit)=length}

def CardinalInventoryLaw (claim : {V : Type} → LabelIso V V → NumericCycleProfile → Prop) : Prop :=
  ∀ (V : Type) [Finite V] (action : LabelIso V V) (profile : NumericCycleProfile),
    cardinalCycleInventory action=profile.multiplicity → claim action profile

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

abbrev BareClass := ElectionOriginalElevenResidual

def bareClassIndex : BareClass → Nat :=
  ElectionOriginalElevenResidual.rec (motive := fun _ => Nat) 0 1 2 3 4 5 6 7 8 9 10

abbrev BareCell := BareClass × BareClass × BareClass

def bareSeriesRun (bound : Nat) (promoted joined : BareClass → CycleFunctional)
    (cells : List BareCell) (initial : BareClass → CycleFunctional) : BareClass → CycleFunctional :=
  cells.foldl (fun stored cell q => if bareClassIndex q=bareClassIndex cell.2.2 then
    cAdd bound [stored q,cMul bound cX (cMul bound (promoted cell.1) (joined cell.2.1))]
    else stored q) initial

def barePromoted (bound : Nat) (primitive : BareClass → CycleFunctional) (q : BareClass) : CycleFunctional :=
  if 8≤bareClassIndex q then cAdd bound [primitive q,cOne] else primitive q

def bareSeriesCells : List BareCell :=
  [(.c,.c,.c),(.c,.e,.ras1),(.c,.rap,.ras1),(.c,.ras0,.ras1),(.c,.ras1,.ras1),(.c,.ra1,.c),
   (.d,.d,.d),(.d,.e,.rbs1),(.d,.rbp,.rbs1),(.d,.rbs0,.rbs1),(.d,.rbs1,.rbs1),(.d,.rb1,.d),
   (.e,.c,.ra1),(.e,.d,.rb1),(.e,.ras1,.ras0),(.e,.rbs1,.rbs0),
   (.rap,.c,.ra1),(.rap,.ras1,.ras0),(.rbp,.d,.rb1),(.rbp,.rbs1,.rbs0)]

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

def bareExchange (bound : Nat) (series : BareClass→ CycleFunctional) : CycleFunctional :=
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

def bareRingTransfer (bound period : Nat) (promoted : BareClass→ CycleFunctional) : BareMatrix :=
  let boundary := bareLetter period
  let empty := cMul bound boundary (cAdams bound period (promoted .c))
  let occupied := cMul bound boundary (cAdd bound
    [cAdams bound period (promoted .rap),cAdams bound period (promoted .e)])
  ⟨empty,occupied,empty,cZero⟩

def bareRingRun (bound : Nat) (promoted : BareClass→ CycleFunctional)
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

def bareCompleteBlock (bound : Nat) : CycleFunctional :=
  Nat.casesOn bound cZero (fun previous=>(bareBlockTerms (previous+1)).total)

def bareBlockCoefficient (bound : Nat) (profile : NumericCycleProfile) : Rat :=
  (bareBlockTerms bound).total (fun word=>if word=unrestrictedCycleProfileWord profile then 1 else 0)

def bareCoefficient (bound : Nat) (q : BareClass) (profile : NumericCycleProfile) : Rat :=
  bareIteration bound (bound+3) q
    (fun word => if word=unrestrictedCycleProfileWord profile then 1 else 0)

def barePoleAction {V : Type} (action : LabelIso V V) :
    LabelIso (Sum (Fin 2) V) (Sum (Fin 2) V) := by sorry

def bareLast : Fin 2 := ⟨1,by decide⟩

def bareFirst : Fin 2 := ⟨0,by decide⟩

def bareQuery (tag : Nat) (series promoteA promoteB survival : Bool) : BareClass→ Prop :=
  ElectionOriginalElevenResidual.rec (motive := fun _=>Prop)
    (tag=2 ∧ promoteA=false ∧ series=false ∧ survival=false)
    (tag=2 ∧ promoteA=false ∧ series=true ∧ survival=false)
    (tag=2 ∧ promoteA=false ∧ series=true ∧ survival=true)
    (tag=2 ∧ promoteA=true)
    (tag=4 ∧ promoteB=false ∧ series=false ∧ survival=false)
    (tag=4 ∧ promoteB=false ∧ series=true ∧ survival=false)
    (tag=4 ∧ promoteB=false ∧ series=true ∧ survival=true)
    (tag=4 ∧ promoteB=true) (tag=10) (tag=12) (tag=14)

def bareObservation (tables : BareClass → ElectionRationalCycleTable) : BareClass → CycleFunctional :=
  fun q => electionRationalCycleObservation (tables q)

structure BareAlgebraSpecification : Prop where
  seed : ∀ bound, bareIteration bound 0=fun _=>cZero
  closed : ∀ bound, 0<bound → bareStep bound (bareIteration bound (bound+3))=bareIteration bound (bound+3)
  stable : ∀ bound, 0<bound → ∀ fuel, bound+3≤fuel → bareIteration bound fuel=bareIteration bound (bound+3)
  unique : ∀ bound, 0<bound → ∀ candidate : BareClass → ElectionRationalCycleTable,
    (∀ q, bareStep bound (bareObservation candidate) q=bareObservation candidate q) →
      bareObservation candidate=bareIteration bound (bound+3)

def ueeRooted (n : Nat) : Rat := Nat.card (Quotient (rootedFamilySetoid (Sum.inl () : Sum Unit (Fin n))
  (fun E => Loopless E ∧ ElectionOriginalUniqueEntryEdge E)))

def phi (n : Nat) : Nat := ((List.range n).map (fun i => if Nat.gcd (i+1) n=1 then 1 else 0)).sum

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

def blockTreeDerangement (block : Nat → CycleFunctional) (bound : Nat) : CycleFunctional :=
  cCompose bound (cKillFirst (block bound)) (cArticulation bound)

structure CardinalBlockTreeSpecification (block : Nat → CycleFunctional) : Prop where
  convergence : ∀ bound, blockTreeRoot block bound=cArticulation bound
  coefficient : CardinalInventoryLaw (fun action profile =>
    ∀ bound, 0<numericCycleProfileWeight profile → numericCycleProfileWeight profile≤bound →
      blockTreeIndex block bound
        (fun word => if word=unrestrictedCycleProfileWord profile then 1 else 0)=
          mkRat (cardinalUnpointedFixed action : Int) (numericCycleCentralizerFactor profile))
  compatible : ∀ first last profile, 0<numericCycleProfileWeight profile →
    numericCycleProfileWeight profile≤first → numericCycleProfileWeight profile≤last →
      blockTreeIndex block first (fun word => if word=unrestrictedCycleProfileWord profile then 1 else 0)=
        blockTreeIndex block last (fun word => if word=unrestrictedCycleProfileWord profile then 1 else 0)
  specialization : ∀ bound, blockTreeDerangement block bound=cKillFirst (blockTreeIndex block bound)
  derangement : CardinalInventoryLaw (fun action profile =>
    ∀ bound, 0<numericCycleProfileWeight profile → numericCycleProfileWeight profile≤bound →
      profile.multiplicity 1=0 →
        blockTreeDerangement block bound
          (fun word => if word=unrestrictedCycleProfileWord profile then 1 else 0)=
            mkRat (cardinalUnpointedFixed action : Int) (numericCycleCentralizerFactor profile))

-- Preserve the original module boundary for matcher memoization only.

def sQuotient (den num : RationalSeries) : RationalSeries
  | 0 => num 0
  | n+1 => num (n+1)-(@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange (n+1)).map (fun i => den (i.val+1)*sQuotient den num (n-i.val))))
termination_by n => n
decreasing_by omega

def sLog (content : RationalSeries) : RationalSeries
  | 0 => 0
  | n+1 => content (n+1)-mkRat 1 (n+1)*(@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange n).map (fun i =>
      (i.val+1 : Nat)*sLog content (i.val+1)*content (n-i.val))))
termination_by n => n
decreasing_by omega

def adams (period : Nat) (content : RationalSeries) : RationalSeries :=
  fun degree => if period∣degree then content (degree/period) else 0

def unrootedUEEOperator (rooted : RationalSeries) : RationalSeries :=
  let child := sShift rooted
  fun degree => (@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange degree).map (fun i => (phi (i.val+1) : Rat)*mkRat 1 (i.val+1)*
    sLog (sQuotient (fun mass => sOne mass-adams (i.val+1) child mass) sOne) degree)))-
      sProduct child (sProduct child (sQuotient (fun mass => sOne mass-child mass) sOne)) degree

def edges {n : Nat} (E : Fin n → Fin n → Prop) : Nat :=
  Nat.card {pair : Fin n × Fin n // E pair.1 pair.2}

def bareBranchCondition {V : Type} (edges : Sum (Fin 2) V→ Sum (Fin 2) V→ Prop) : Prop :=
  let first := Sum.inl bareFirst
  let last := Sum.inl bareLast
  let closure := electionOriginalPoleClosure edges first last true true
  Loopless edges ∧ RobustSupport closure (fun _=>True) ∧ NoK4Minor (UndirectedSupport closure) ∧
    Nonempty V ∧ Strong (fun a b=>edges (Sum.inr a) (Sum.inr b) ∨ edges (Sum.inr b) (Sum.inr a)) ∧
    ¬edges first last ∧ ¬edges last first

def barePrefix {V : Type} (both : Bool) (edges : V→ V→ Prop) (first : V) :
    Option V→ Option V→ Prop
  | none,none => False
  | none,some v => v=first
  | some v,none => v=first ∧ both=true
  | some a,some b => edges a b

def bareResidualCondition {V : Type} (edges : Sum (Fin 2) V→ Sum (Fin 2) V→ Prop)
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
  Nat.card {edges : Sum (Fin 2) V→ Sum (Fin 2) V→ Prop //
    bareBranchCondition edges ∧ transportedRelation (barePoleAction action) edges=edges ∧
      bareResidualCondition edges q}

structure CardinalBareGraphSpecification : Prop where
  algebra : BareAlgebraSpecification
  normalization : CardinalInventoryLaw (fun action profile =>
    ∀ bound, 0<bound → ∀ q, bareCoefficient bound q profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (barePhysicalCount action q : Int) (numericCycleCentralizerFactor profile) else 0)

def bareBlockPhysicalCount {V : Type} (action : LabelIso V V) : Nat :=
  Nat.card {graph : {edges : V→ V→ Prop // ElectionOriginalProperBlockCondition edges} //
    transportedRelation action graph.val=graph.val}

structure CardinalBareBlockSpecification : Prop where
  series : CardinalBareGraphSpecification
  normalization : CardinalInventoryLaw (fun action profile =>
    ∀ bound, 0<bound → bareBlockCoefficient bound profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (bareBlockPhysicalCount action : Int) (numericCycleCentralizerFactor profile) else 0)

structure CardinalBareUnpointedSpecification : Prop where
  blocks : CardinalBareBlockSpecification
  blockTree : CardinalBlockTreeSpecification bareCompleteBlock

structure EdgeSpecification : Prop where
  upper : ∀ n (E : Fin n → Fin n → Prop), Strong E → Loopless E →
    (∀ h, T1T2Collapse E h) → edges E ≤ 2*(n-1)
  doubledTree : ∀ n (h : Fin n) (tree : RootedParentTree (Fin n) h),
    Strong (doubledTree tree) ∧ Loopless (doubledTree tree) ∧
    (∀ root, T1T2Collapse (doubledTree tree) root) ∧ edges (doubledTree tree) = 2*(n-1)

structure StructuralSpecification : Prop where
  hu : ∀ n (E : Fin n → Fin n → Prop) h, Flow E h →
    (T1T2Collapse E h ↔ HUreducible E h)
  singleEntry : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    ((∀ h, T1T2Collapse E h) ↔ SingleEntryAfterDeletion E)
  reversal : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    (∀ h, T1T2Collapse E h) → ∀ h, T1T2Collapse (fun a b => E b a) h

structure EverywhereGeometrySpecification : Prop where
  returns : ∀ n (E : Fin n → Fin n → Prop) h, Strong E → T1T2Collapse E h →
    ((∀ root, T1T2Collapse E root) ↔
      (∀ root, T1T2Collapse (rootSkeleton E h) root) ∧ RootReturnCertificates E h)
  sese : ∀ n (E : Fin n → Fin n → Prop) (S : Fin n → Prop) root e outside,
    Strong E → (∀ r, T1T2Collapse E r) →
    EntryHierarchy E (fun _ => True) root →
    HierarchyDescent E (fun _ => True) root S e → ¬S outside →
      ∃ a, ExitSource E S a ∧ ∀ w, ExitSource E S w → w=a
  flat : ∀ n (E : Fin n → Fin n → Prop) h,
    Strong E → Acyclic (deleteVertex E h) →
      ((∀ root, T1T2Collapse E root) ↔ UniqueConeEscapeTargets E h)
  returnDeletion : ∀ n (E : Fin n → Fin n → Prop) r,
    (∀ root, T1T2Collapse E root) →
    Strong (inducedRelation E (fun v => v≠r)) →
      ∀ root, T1T2Collapse (inducedRelation E (fun v => v≠r)) root
  uniqueReturn : ∀ n (E : Fin n → Fin n → Prop) x u v, Strong E →
    (∀ a b, a≠x → b≠x → Reach (inside E (fun w => w≠x)) a b) →
    u≠x → v≠x → u≠v → E u x → E v x →
      ¬T1T2Collapse E u ∨ ¬T1T2Collapse E v

structure SupportSpecification : Prop where
  blocks : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    ((∀ r, T1T2Collapse E r) ↔ ∀ B, MaximalBiconnectedBlock E B →
      ∀ r, T1T2Collapse (inducedRelation E B) r)
  minor : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    (∀ r, T1T2Collapse E r) → NoK4Minor (UndirectedSupport E)
  induced : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    (∀ r, T1T2Collapse E r) → ∀ S,
      NoK4Minor (UndirectedSupport (inducedRelation E S))

def cRootedPopulation {V : Type} (action : LabelIso V V) : Nat :=
  Nat.card {graph : RootSubsetGraph (Option V) (fun _ => True) //
    PermutationInvariant (protectedOptionLabels action) graph.val}

def cRootedCoefficient (bound : Nat) (profile : NumericCycleProfile) : Rat :=
  (cOperands bound).rooted (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0)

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

structure CardinalCycleSpecification : Prop where
  equations : ∀ bound, CycleFunctionalEquations bound (cOperands bound)
  normalization : CardinalInventoryLaw (fun action profile =>
    ∀ bound, cRootedCoefficient bound profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (cRootedPopulation action : Int) (numericCycleCentralizerFactor profile) else 0)

def oneMinus (rooted : RationalSeries) : RationalSeries := fun n => sOne n-sShift rooted n

def eulerTrace (content : RationalSeries) : RationalSeries := fun n =>
  (@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange n).map (fun i => if n%(i.val+1)=0 then mkRat 1 (i.val+1)*content (n/(i.val+1)) else 0)))

def rootedUEEOperator (rooted : RationalSeries) : RationalSeries :=
  sExp (eulerTrace (sProduct (sShift rooted) (sQuotient (oneMinus rooted) sOne)))

def ueeSetoid (V : Type) : Setoid {E : V → V → Prop // Loopless E ∧ ElectionOriginalUniqueEntryEdge E} := by sorry

def ueeUnrooted (n : Nat) : Rat :=
  Nat.card {graph : Quotient (ueeSetoid (Fin n)) // Nonempty (Fin n)}

theorem every_root_geometry : EverywhereGeometrySpecification := by sorry

theorem single_entry_and_reversal : StructuralSpecification := by sorry

theorem sharp_edge_bound : EdgeSpecification := by sorry

theorem every_root_species : ∃ tau marked blockSeries,
    SeriesSpecification tau marked blockSeries ∧
    (∀ n, blockSeries n=mkRat (blocks n : Int) n.factorial) ∧
    (∀ n, mkRat (everywhere (n+1) : Int) n.factorial=
      sCompose flatCoefficients blockSeries n) ∧
    (∀ t p c, SeriesSpecification t p c → t=tau ∧ p=marked ∧ c=blockSeries) := by sorry

theorem unique_entry_species : ueeRooted=rootedUEEOperator ueeRooted ∧
    ueeUnrooted=unrootedUEEOperator ueeRooted ∧
    ∀ a b : RationalSeries, a=rootedUEEOperator a →
      b=unrootedUEEOperator a → a=ueeRooted ∧ b=ueeUnrooted := by sorry

theorem support_structure : SupportSpecification := by sorry

theorem rooted_cycle_index : CardinalCycleSpecification := by sorry

theorem unpointed_cycle_index : CardinalBareUnpointedSpecification := by sorry

structure StructuralDataSpecification : Prop where
  fin : ∀ n, (finListing n).elements = List.finRange n
  orbit : ∀ {V : Type u} (action : LabelIso V V),
    (permutationOrbitSetoid action).r = SamePermutationOrbit action
  option : ∀ {V : Type u} {W : Type w} (labels : LabelIso V W),
    (protectedOptionLabels labels).forward = Option.map labels.forward
  rooted : ∀ {V : Type u} (root : V) (P : (V → V → Prop) → Prop),
    (rootedFamilySetoid root P).r = fun a b => RootedIsomorphic root a.val b.val
  scc : ∀ {V : Type u} (E : V → V → Prop), (sccSetoid E).r = SameSCC E
  sigma : ∀ {A : Type u} {B : A → Type w} (first : FiniteListing A) (second : (a : A) → FiniteListing (B a)),
    (sigmaListing first second).elements = listSigma first.elements (fun a => (second a).elements)
  pole : ∀ {V : Type} (action : LabelIso V V), (barePoleAction action).forward = Sum.map id action.forward
  uee : ∀ V, (ueeSetoid V).r = fun a b => Nonempty (GraphIso a.val b.val)

theorem structural_data_package : StructuralDataSpecification.{u,w} := by sorry

open scoped BigOperators

def coverageTargets (rows mandatory free : Nat) : Int :=
  ∑ v ∈ Finset.range (mandatory+1), (-1 : Int)^(mandatory-v) *
    (mandatory.choose v : Int) * ((2^(v+free)-1)^rows : Nat)

/-- Exact source/sink-refined DAG table. The first-source layer is removed
before every recursive call; all zero and out-of-range cells are explicit. -/
def dagTable : Nat → Nat → Nat → Int
  | 0, sources, sinks => if sources=0 ∧ sinks=0 then 1 else 0
  | n+1, sources, sinks => if sources=0 ∨ n+1<sources ∨ n+1<sinks then 0 else
      ((n+1).choose sources : Int) *
      ∑ isolated ∈ Finset.range (sources+1),
      ∑ lowerSources ∈ Finset.range (n+1-sources+1),
      ∑ lowerSinks ∈ Finset.range (n+1-sources+1),
        dagTable (n+1-sources) lowerSources lowerSinks *
          ((sources.choose isolated : Int) *
            coverageTargets (sources-isolated) lowerSources (n+1-sources-lowerSources) *
            (if isolated+lowerSinks=sinks then 1 else 0))
termination_by n => n
decreasing_by all_goals omega

def flatStrongFormula (n : Nat) : Int :=
  ∑ sources ∈ Finset.range (n+1), ∑ sinks ∈ Finset.range (n+1),
    dagTable n sources sinks * (2^(n-sources) : Nat) * (2^(n-sinks) : Nat)

def FlatStrongNumberOutput (candidate : Nat → Nat) : Prop :=
  ∀ n, candidate n = Nat.card {E : Option (Fin n) → Option (Fin n) → Prop //
    Strong E ∧ Acyclic (deleteVertex E none) ∧ Loopless E}

def flatStrongNumber (n : Nat) : Nat := (flatStrongFormula n).toNat

theorem flat_strong_family_package : FlatStrongNumberOutput flatStrongNumber := by sorry

theorem flat_strong_program : ∀ n, flatStrongNumber n = (flatStrongFormula n).toNat := by sorry

theorem series_programs :
  (∀ f n, sShift f n = Nat.casesOn n 0 f) ∧
  (∀ f, sPower f = Nat.rec sOne (fun _ previous => sProduct previous f)) ∧
  (∀ f, sExp f 0 = 1 ∧ ∀ n, sExp f (n+1) =
    mkRat 1 (n+1) * (@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange (n+1)).map (fun i =>
      (i.val+1 : Nat)*f (i.val+1)*sExp f (n-i.val))))) ∧
  (∀ den num, sQuotient den num 0 = num 0 ∧ ∀ n, sQuotient den num (n+1) =
    num (n+1)-(@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange (n+1)).map (fun i => den (i.val+1)*sQuotient den num (n-i.val))))) ∧
  (∀ content, sLog content 0 = 0 ∧ ∀ n, sLog content (n+1) =
    content (n+1)-mkRat 1 (n+1)*(@List.sum Rat _ (@MulZeroClass.toZero Rat (@instMulZeroClassOfSemiring Rat Rat.semiring)) ((List.finRange n).map (fun i =>
      (i.val+1 : Nat)*sLog content (i.val+1)*content (n-i.val))))) := by sorry

end ReducibleFlow.Statement
