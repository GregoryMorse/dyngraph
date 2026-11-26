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

def RootSubsetGraph (V : Type u) (selected : V → Prop) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ ∀ h, selected h → T1T2Collapse E h}

def PartitionOneCell (R : Setoid V) : Prop := ∃ a, ∀ b, R.r b a

def SameSCC (E : V → V → Prop) (a b : V) : Prop :=
  Reach E a b ∧ Reach E b a

def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


def DeletedSCC (E : V → V → Prop) (root t v : V) : Prop :=
  v ≠ root ∧ SameSCC (deleteVertex E root) t v

def returnRelation (E : V → V → Prop) (S : V → Prop) (b : {w // S w}) :
    Option {w // S w} → Option {w // S w} → Prop
  | some a, some d => E a.val d.val
  | some a, none => ∃ w, ¬ S w ∧ E a.val w
  | none, some d => d = b
  | none, none => False

def RootReturnCertificates (E : V → V → Prop) (h : V) : Prop :=
  ∀ t, t ≠ h → ∃ b : {q // DeletedSCC E h t q},
    (∀ a d, ¬ DeletedSCC E h t a → DeletedSCC E h t d → E a d → d = b.val) ∧
      ∀ root, T1T2Collapse (returnRelation E (DeletedSCC E h t) b) root

def inducedRelation (E : V → V → Prop) (S : V → Prop)
    (a b : {v : V // S v}) : Prop := E a.val b.val

def sccSetoid (E : V → V → Prop) : Setoid V where
  r := SameSCC E
  iseqv := ⟨sameSCC_refl E, sameSCC_symm, sameSCC_trans⟩

def Component (E : V → V → Prop) := Quotient (sccSetoid E)

def componentOf (E : V → V → Prop) (v : V) : Component E :=
  Quotient.mk (sccSetoid E) v

def componentRelation (E : V → V → Prop) (C : Component E) := inducedRelation E (fun v => componentOf E v = C)

def HasUnpointedHeader (E : V → V → Prop) : Prop := ∃ root, T1T2Collapse E root

def inside (E : V → V → Prop) (S : V → Prop) (a b : V) : Prop :=
  S a ∧ S b ∧ E a b


def Condensation (E : V → V → Prop) (C D : Component E) : Prop :=
  C ≠ D ∧ ∃ a b, componentOf E a = C ∧ componentOf E b = D ∧ E a b

def Source (E : V → V → Prop) (root : V) : Prop := ∀ v, ¬ E v root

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

def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

def Dominates (E : V → V → Prop) (root x target : V) : Prop :=
  x = root ∨ x = target ∨ ¬ Reach (deleteVertex E x) root target


def HUreducible (E : V → V → Prop) (root : V) : Prop :=
  ∃ F : V → V → Prop,
    (∀ u v, F u v → E u v) ∧
    Acyclic F ∧
    (∀ u v, E u v → ¬ F u v → Dominates E root v u)


def ExitSource (E : V → V → Prop) (S : V → Prop) (a : V) : Prop :=
  S a ∧ ∃ b, ¬ S b ∧ E a b

def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v


def insertEdge (E : V → V → Prop) (a b u v : V) : Prop :=
  E u v ∨ (u = a ∧ v = b)

def SomeElectionReducible (E : V → V → Prop) : Prop :=
  ∃ election : HeaderElection E, T1T2Collapse (electionRelation E election) none

def ComponentEntryAt (E : V → V → Prop) (C : Component E) (h : {v : V // componentOf E v = C}) : Prop :=
  ∀ a b, E a b → componentOf E b = C → componentOf E a ≠ C → b = h.val

def NonSourceElectionRegions (E : V → V → Prop) : Prop :=
  ∀ C : Component E, ¬ Source (Condensation E) C →
    ∃ h : {v : V // componentOf E v = C}, ComponentEntryAt E C h ∧ T1T2Collapse (componentRelation E C) h

def ChildRegion (E : V → V → Prop) (S : V → Prop) (root t v : V) : Prop :=
  S v ∧ DeletedSCC (inside E S) root t v

inductive EntryHierarchy (E : V → V → Prop) : (V → Prop) → V → Prop where
  | node {S root}
      (rootIn : S root)
      (entry : ∀ u v, ¬ S u → S v → E u v → v = root)
      (header : V → V)
      (headerIn : ∀ t, S t → t ≠ root → ChildRegion E S root t (header t))
      (children : ∀ t, S t → t ≠ root →
        EntryHierarchy E (ChildRegion E S root t) (header t)) :
      EntryHierarchy E S root

inductive HierarchyDescent (E : V → V → Prop) (S : V → Prop) (root : V) :
    (V → Prop) → V → Prop where
  | self : HierarchyDescent E S root S root
  | child {P : V → Prop} {p t e : V}
      (parent : HierarchyDescent E S root P p)
      (member : P t) (different : t ≠ p)
      (headerIn : ChildRegion E P p t e)
      (certificate : EntryHierarchy E (ChildRegion E P p t) e) :
      HierarchyDescent E S root (ChildRegion E P p t) e

def PartitionCross (E : V → V → Prop) (R : Setoid V) (a b : V) : Prop :=
  ¬ R.r a b ∧ ∃ x y, R.r x a ∧ R.r y b ∧ E x y

def PartitionEligible (E : V → V → Prop) (R : Setoid V) (p v : V) : Prop :=
  PartitionCross E R p v ∧ ∀ x, PartitionCross E R x v → R.r x p

def PartitionNormal (E : V → V → Prop) (R : Setoid V) : Prop :=
  ∀ p v, ¬ PartitionEligible E R p v

noncomputable def blockVertex (S : V → Prop) (a : V) : Option {w // ¬ S w} := by
  classical
  exact if h : S a then none else some ⟨a, h⟩

def discretePartition (V : Type u) : Setoid V where
  r := Eq
  iseqv := ⟨Eq.refl, Eq.symm, Eq.trans⟩

inductive Path (E : V → V → Prop) : V → List V → V → Prop where
  | nil {a} : Path E a [] a
  | cons {a b c xs} : E a b → Path E b xs c →
      a ∉ xs ++ [c] → Path E a (a :: xs) c

def DominatorCone (E : V → V → Prop) (h x v : V) : Prop := Dominates E h x v

def UniqueConeEscapeTargets (E : V → V → Prop) (h : V) : Prop :=
  ∀ x, x ≠ h → ∀ a d p q,
    DominatorCone E h x a → ¬ DominatorCone E h x d →
    DominatorCone E h x p → ¬ DominatorCone E h x q → E a d → E p q → d = q


def MergeGroup (R : Setoid V) (p v x : V) : Prop := R.r x p ∨ R.r x v

def MergeRelation (R : Setoid V) (p v x y : V) : Prop :=
  R.r x y ∨ (MergeGroup R p v x ∧ MergeGroup R p v y)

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

def attachReturn (E : V → V → Prop) (u h : V) : Option V → Option V → Prop
  | some a, some b => E a b
  | some a, none => a = u
  | none, some b => b = h
  | none, none => False

def SeseBlockStructure (V : Type u) :=
  {triple : (V → V → Prop) × (V × V) //
    (∀ x, ¬ triple.1 x x) ∧ Strong triple.1 ∧
      ∀ root, T1T2Collapse (attachReturn triple.1 triple.2.2 triple.2.1) root}

def ValidFlatGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Acyclic (deleteVertex E h) ∧
    (∀ v, ¬ E v v) ∧ (∀ root, T1T2Collapse E root)}

def returnLeafBase (F : Option V → Option V → Prop) (a b : V) : Prop := F (some a) (some b)


structure ReturnLeafCertificate (h : V) (F : Option V → Option V → Prop) : Prop where
  baseStrong : Strong (returnLeafBase F)
  flat : Acyclic (deleteVertex F (some h))
  loopless : ∀ v, ¬ F v v
  everywhere : ∀ root, T1T2Collapse F root
  outgoing : ∀ v, F none v ↔ v = some h
  incoming : ∃ u, ∀ v, F v none ↔ v = some u

def ReturnLeafGraph (V : Type u) (h : V) :=
  {F : Option V → Option V → Prop // ReturnLeafCertificate h F}

def UndirectedSupport (E : V → V → Prop) (a b : V) : Prop :=
  a ≠ b ∧ (E a b ∨ E b a)

def RobustSupport (E : V → V → Prop) (B : V → Prop) : Prop :=
  (∃ v, B v) ∧ Strong (inducedRelation (UndirectedSupport E) B) ∧
    ∀ x, B x → Strong (inducedRelation (UndirectedSupport E) (fun v => B v ∧ v ≠ x))

structure RootedParentTree (V : Type u) (h : V) where
  parent : V → V
  root : parent h = h
  acyclic : Acyclic (fun a b => b ≠ h ∧ a = parent b)
  flow : Flow (fun a b => b ≠ h ∧ a = parent b) h

def TreeArc {h : V} (tree : RootedParentTree V h) (a b : V) : Prop :=
  b ≠ h ∧ a = tree.parent b

def doubledTree {h : V} (tree : RootedParentTree V h) (a b : V) : Prop :=
  TreeArc tree a b ∨ TreeArc tree b a

def StrongRootedGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ T1T2Collapse E h}

def PointedRegion (V : Type u) := Sigma (fun h : V => StrongRootedGraph V h)

def freshSinkRelation (edges : V → V → Prop) (marks : V → Prop) : Option V → Option V → Prop
  | none, _ => False
  | some a, none => marks a
  | some a, some b => edges a b

def SingleEntryAfterDeletion (E : V → V → Prop) : Prop :=
  ∀ root t, t ≠ root →
    ∀ u v p q, ¬ DeletedSCC E root t u → DeletedSCC E root t v →
      ¬ DeletedSCC E root t p → DeletedSCC E root t q →
      E u v → E p q → v = q


def MaximalBiconnectedBlock (E : V → V → Prop) (B : V → Prop) : Prop :=
  RobustSupport E B ∧ ∀ S, RobustSupport E S →
    (∀ v, B v → S v) → ∀ v, S v → B v

noncomputable def subtypeVertices (S : V → Prop) (vertices : List V) :
    List {v : V // S v} := by
  classical
  exact vertices.filterMap (fun v => if h : S v then some ⟨v, h⟩ else none)

theorem subtypeVertices_complete {S : V → Prop} (vertices : List V)
    (cover : ∀ v, S v → v ∈ vertices) :
    ∀ w : {v : V // S v}, w ∈ subtypeVertices S vertices := by sorry

end

section
variable {V : Type u} {W : Type w}
structure LabelIso (V : Type u) (W : Type w) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w

def protectedOptionLabels (iso : LabelIso V W) : LabelIso (Option V) (Option W) where
  forward := Option.map iso.forward
  backward := Option.map iso.backward
  left_inverse v := by cases v with
    | none => rfl
    | some v => exact congrArg some (iso.left_inverse v)
  right_inverse v := by cases v with
    | none => rfl
    | some v => exact congrArg some (iso.right_inverse v)

def transportedRelation (iso : LabelIso V W) (E : V → V → Prop) (a b : W) : Prop :=
  E (iso.backward a) (iso.backward b)

structure GraphIso (E : V → V → Prop) (F : W → W → Prop) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w
  edge_iff : ∀ a b, E a b ↔ F (forward a) (forward b)

end

section
variable {V : Type u}
def PermutationInvariant (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b, E a b ↔ E (permutation.forward a) (permutation.forward b)


def PermutationStep (permutation : LabelIso V V) (a b : V) : Prop :=
  b = permutation.forward a ∨ a = permutation.forward b

def SamePermutationOrbit (permutation : LabelIso V V) (a b : V) : Prop :=
  Reach (PermutationStep permutation) a b

def RootedIsomorphic (root : V) (E F : V → V → Prop) : Prop :=
  ∃ iso : GraphIso E F, iso.forward root = root

def rootedFamilySetoid (root : V) (P : (V → V → Prop) → Prop) : Setoid {E // P E} where
  r := fun a b => RootedIsomorphic root a.val b.val
  iseqv := ⟨fun a => rooted_iso_refl root a.val, rooted_iso_symm, rooted_iso_trans⟩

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

abbrev OrbitVertexFiber (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) :=
  {v : V // permutationOrbitOf permutation v = orbit}

end

structure NumericCycleProfile where
  bound : Nat
  multiplicity : Nat → Nat
  zero : multiplicity 0 = 0
  outside : ∀ length, bound < length → multiplicity length = 0

def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n


def numericCycleCentralizerFactor (profile : NumericCycleProfile) : Nat :=
  ((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val))).prod *
  ((List.finRange (profile.bound + 1)).map
    (fun length => length.val ^ profile.multiplicity length.val)).prod

def sortedMassList (weights : List Nat) : List Nat :=
  weights.mergeSort (fun a b => decide (a ≤ b))

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

abbrev NumericCycleProfileIndex (profile : NumericCycleProfile) :=
  Sigma (fun length : Fin (profile.bound + 1) => Fin (profile.multiplicity length.val))

def numericCycleProfileIndexLength (profile : NumericCycleProfile) : NumericCycleProfileIndex profile → Nat :=
  fun index => index.fst.val

abbrev RationalSeries := Nat → Rat

inductive ElectionSPNetworkExpression where
  | unit
  | edge (state : Fin 3)
  | series (first second : ElectionSPNetworkExpression)
  | parallel (first second : ElectionSPNetworkExpression)
  | add (forward backward : Bool) (body : ElectionSPNetworkExpression)
  | exchange (body : ElectionSPNetworkExpression)

def ElectionSPNetworkInterior : ElectionSPNetworkExpression → Type
  | .unit | .edge _ => Fin 0
  | .parallel first second => Sum (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second)
  | .series first second => Sum (Fin 1) (Sum (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second))
  | .add _ _ body | .exchange body => ElectionSPNetworkInterior body

abbrev ElectionSPNetworkCarrier (expression : ElectionSPNetworkExpression) :=
  Sum (Fin 2) (ElectionSPNetworkInterior expression)

def electionSPSeedBoolRelation (state : Option (Fin 3)) : Sum (Fin 2) (Fin 0) → Sum (Fin 2) (Fin 0) → Bool
  | Sum.inl first,Sum.inl second => match state with
    | none => false
    | some mode => decide ((first.val=0 ∧ second.val=1 ∧ (mode.val=0 ∨ mode.val=2)) ∨
        (first.val=1 ∧ second.val=0 ∧ (mode.val=1 ∨ mode.val=2)))
  | Sum.inr absent,_ => Fin.elim0 absent
  | _,Sum.inr absent => Fin.elim0 absent

def electionMSOSeriesOuterPole (pole : Fin 2) : Fin 3 := if pole.val=0 then 0 else 2

def ElectionOriginalUniqueEntryEdge {V : Type} (E : V→V→Prop) : Prop :=
  Strong E ∧ ∀ root t,t≠root→∃ edge : V×V,
    (¬DeletedSCC E root t edge.fst ∧ DeletedSCC E root t edge.snd ∧ E edge.fst edge.snd) ∧
      ∀ other : V×V,(¬DeletedSCC E root t other.fst ∧ DeletedSCC E root t other.snd ∧ E other.fst other.snd)→other=edge


def orbitCycleSizes {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) : Fin (slots + 1) → Nat :=
  fun i => (length + 1) * (sizes i + 1)

inductive ElectionOriginalElevenResidual where
  | rap | ras0 | ras1 | ra1 | rbp | rbs0 | rbs1 | rb1 | c | d | e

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

theorem numeric_cycle_profile_index_positive (profile : NumericCycleProfile) (index : NumericCycleProfileIndex profile) :
    0 < numericCycleProfileIndexLength profile index := by sorry

def cyclicPermutation (size : Nat) (positive : 0 < size) : LabelIso (Fin size) (Fin size) := by
  letI : NeZero size := ⟨Nat.ne_of_gt positive⟩
  exact {
    forward := fun v => v + 1
    backward := fun v => v - 1
    left_inverse := fun v => by grind
    right_inverse := fun v => by grind }

inductive K4Label where
  | zero | one | two | three
  deriving DecidableEq


def electionOriginalNetworkClosureTag (signature : Bool × Bool × Bool) : Nat :=
  (if signature.1=true then 2 else 0)+(if signature.2.1=true then 4 else 0)+(if signature.2.2=true then 8 else 0)

abbrev ElectionRationalCycleTable := List (List Nat × Rat)

def electionRationalCycleObservation (table : ElectionRationalCycleTable)
    (observe : List Nat → Rat) : Rat :=
  (table.map (fun entry => entry.snd*observe entry.fst)).sum

theorem election_mso_series_ENTIRE_three_boundary_cases (pole : Fin 3) : pole=0 ∨ pole=1 ∨ pole=2 := by sorry

theorem election_mso_series_ENTIRE_two_pole_cases (pole : Fin 2) : pole=0 ∨ pole=1 := by sorry

theorem network_interior_unit : ElectionSPNetworkInterior .unit = Fin 0 := by sorry

theorem network_interior_edge (mode : Fin 3) : ElectionSPNetworkInterior (.edge mode) = Fin 0 := by sorry

theorem network_interior_series (left right : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.series left right) =
      Sum (Fin 1) (Sum (ElectionSPNetworkInterior left) (ElectionSPNetworkInterior right)) := by sorry

theorem network_interior_parallel (left right : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.parallel left right) =
      Sum (ElectionSPNetworkInterior left) (ElectionSPNetworkInterior right) := by sorry

theorem network_interior_add (forward backward : Bool) (body : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.add forward backward body) = ElectionSPNetworkInterior body := by sorry

theorem network_interior_exchange (body : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.exchange body) = ElectionSPNetworkInterior body := by sorry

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

noncomputable def subtypeListing (listing : FiniteListing A) (P : A → Prop) :
    FiniteListing {a // P a} :=
  listingFromCover (subtypeVertices P listing.elements)
    (subtypeVertices_complete listing.elements (fun a _ => listing.complete a))

end

section
variable {V : Type u}
noncomputable def permutationOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (PermutationOrbit permutation) := quotientListing vertices (permutationOrbitSetoid permutation)


structure K4MinorModel (H : V → V → Prop) where
  branch : K4Label → V → Prop
  nonempty : ∀ i, ∃ v, branch i v
  connected : ∀ i a b, branch i a → branch i b → Reach (inside H (branch i)) a b
  disjoint : ∀ i j, i ≠ j → ∀ v, branch i v → branch j v → False
  adjacent : ∀ i j, i ≠ j → ∃ a b, branch i a ∧ branch j b ∧ H a b

def NoK4Minor (H : V → V → Prop) : Prop := ¬ Nonempty (K4MinorModel H)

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

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

def numericCycleProfileWeight (profile : NumericCycleProfile) : Nat :=
  ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum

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
variable {V : Type u} {Q : Type v}
def StrongFibers (E : V → V → Prop) (f : V → Q) : Prop :=
  ∀ a b, f a = f b → Reach (inside E (fun w => f w = f a)) a b

def quotientRelation (E : V → V → Prop) (f : V → Q) (a b : Q) : Prop :=
  a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ E x y

end

section
variable {V : Type u}
def rootSkeleton (E : V → V → Prop) (h : V) :=
  quotientRelation E (componentOf (deleteVertex E h))

def blockRelation (E : V → V → Prop) (S : V → Prop) :=
  quotientRelation E (blockVertex S)

end

section
variable {V : Type u} {I : Type w}
def BlockCross (E : V → V → Prop) (label : V → I) (i j : I) : Prop :=
  i ≠ j ∧ ∃ a b, label a = i ∧ label b = j ∧ E a b

structure RegionAssembly (E : V → V → Prop) (root : V) (label : V → I)
    (header : I → V) : Prop where
  header_in : ∀ i, label (header i) = i
  root_header : header (label root) = root
  strong : ∀ a b, label a = label b →
    Reach (inside E (fun v => label v = label a)) a b
  reducible : ∀ i, T1T2Collapse (inducedRelation E (fun v => label v = i))
    ⟨header i, header_in i⟩
  entry : ∀ a b, E a b → label a ≠ label b → b = header (label b)
  acyclic : Acyclic (BlockCross E label)
  reachable : Flow (BlockCross E label) (label root)

end

section
variable {V C : Type}
def ElectionOriginalProperBlockCondition (edges : V → V → Prop) : Prop :=
  ((∀ vertex,¬edges vertex vertex) ∧ Strong edges ∧ RobustSupport edges (fun _ => True) ∧
    ∀ root,T1T2Collapse edges root) ∧ ∃ a b : V,a≠b

def electionOriginalPoleClosure (edges : V → V → Prop) (first second : V)
    (forward backward : Bool) (a b : V) : Prop :=
  edges a b ∨ (forward=true ∧ a=first ∧ b=second) ∨ (backward=true ∧ a=second ∧ b=first)

noncomputable def electionOriginalActualClosureSignature (edges : V → V → Prop) (first second : V) : Bool × Bool × Bool := by
  classical
  exact (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure edges first second true false)),
    decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure edges first second false true)),
    decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure edges first second true true)))


end

section
variable {L R L' R' : Type}
abbrev ElectionMSOSeriesCarrier (L R : Type) := Sum (Fin 3) (Sum L R)

def electionMSOSeriesLeftProjection : ElectionMSOSeriesCarrier L R → Sum (Fin 2) L
  | .inl pole => if pole.val=0 then .inl 0 else .inl 1
  | .inr (.inl vertex) => .inr vertex
  | .inr (.inr _) => .inl 1

def electionMSOSeriesLeftEmbedding : Sum (Fin 2) L → ElectionMSOSeriesCarrier L R
  | .inl pole => if pole.val=0 then .inl 0 else .inl 1
  | .inr vertex => .inr (.inl vertex)

def electionMSOSeriesRightEmbedding : Sum (Fin 2) R → ElectionMSOSeriesCarrier L R
  | .inl pole => if pole.val=0 then .inl 1 else .inl 2
  | .inr vertex => .inr (.inr vertex)

def electionMSOSeriesUnion
    (left : Sum (Fin 2) L → Sum (Fin 2) L → Prop)
    (right : Sum (Fin 2) R → Sum (Fin 2) R → Prop)
    (first second : ElectionMSOSeriesCarrier L R) : Prop :=
  (∃ a b,electionMSOSeriesLeftEmbedding a=first ∧ electionMSOSeriesLeftEmbedding b=second ∧ left a b) ∨
  (∃ a b,electionMSOSeriesRightEmbedding a=first ∧ electionMSOSeriesRightEmbedding b=second ∧ right a b)

end

section
variable {A B L R : Type}
def electionSPPoleSwapCoordinate : Sum (Fin 2) A → Sum (Fin 2) A
  | Sum.inl pole => if pole.val=0 then Sum.inl 1 else Sum.inl 0
  | Sum.inr value => Sum.inr value

theorem election_sp_states_ENTIRE_swap_coordinate_twice (vertex : Sum (Fin 2) A) :
    electionSPPoleSwapCoordinate (electionSPPoleSwapCoordinate vertex)=vertex := by sorry

def electionSPPoleSwapLabels (A : Type) : LabelIso (Sum (Fin 2) A) (Sum (Fin 2) A) :=
  ⟨electionSPPoleSwapCoordinate,electionSPPoleSwapCoordinate,
    election_sp_states_ENTIRE_swap_coordinate_twice,election_sp_states_ENTIRE_swap_coordinate_twice⟩


def electionSPSeriesNormalization (L R : Type) :
    LabelIso (ElectionMSOSeriesCarrier L R) (Sum (Fin 2) (Sum (Fin 1) (Sum L R))) where
  forward vertex := match vertex with
    | Sum.inl pole => if pole.val=0 then Sum.inl 0 else if pole.val=1 then Sum.inr (Sum.inl 0) else Sum.inl 1
    | Sum.inr (Sum.inl value) => Sum.inr (Sum.inr (Sum.inl value))
    | Sum.inr (Sum.inr value) => Sum.inr (Sum.inr (Sum.inr value))
  backward vertex := match vertex with
    | Sum.inl pole => if pole.val=0 then Sum.inl 0 else Sum.inl 2
    | Sum.inr (Sum.inl _) => Sum.inl 1
    | Sum.inr (Sum.inr (Sum.inl value)) => Sum.inr (Sum.inl value)
    | Sum.inr (Sum.inr (Sum.inr value)) => Sum.inr (Sum.inr value)
  left_inverse vertex := by
    rcases vertex with pole | (value | value)
    · rcases election_mso_series_ENTIRE_three_boundary_cases pole with rfl | rfl | rfl <;> rfl
    · rfl
    · rfl
  right_inverse vertex := by
    rcases vertex with pole | (joint | (value | value))
    · rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> rfl
    · have same : joint=(0 : Fin 1) := Fin.ext (by omega)
      subst joint
      rfl
    · rfl
    · rfl

end

section
variable {V W L R L' R' : Type}
abbrev ElectionMSOParallelCarrier (poles : Nat) (L R : Type) := Sum (Fin poles) (Sum L R)

def electionMSOParallelLeftEmbedding (poles : Nat) : Sum (Fin poles) L → ElectionMSOParallelCarrier poles L R
  | .inl pole => .inl pole
  | .inr vertex => .inr (.inl vertex)

def electionMSOParallelRightEmbedding (poles : Nat) : Sum (Fin poles) R → ElectionMSOParallelCarrier poles L R
  | .inl pole => .inl pole
  | .inr vertex => .inr (.inr vertex)

def electionMSOParallelUnion (poles : Nat)
    (left : Sum (Fin poles) L → Sum (Fin poles) L → Prop)
    (right : Sum (Fin poles) R → Sum (Fin poles) R → Prop)
    (first second : ElectionMSOParallelCarrier poles L R) : Prop :=
  (∃ a b,electionMSOParallelLeftEmbedding poles a=first ∧ electionMSOParallelLeftEmbedding poles b=second ∧ left a b) ∨
  (∃ a b,electionMSOParallelRightEmbedding poles a=first ∧ electionMSOParallelRightEmbedding poles b=second ∧ right a b)

end

noncomputable def electionSPNetworkGraph : (expression : ElectionSPNetworkExpression) →
    ElectionSPNetworkCarrier expression → ElectionSPNetworkCarrier expression → Prop
  | .unit => fun first second => electionSPSeedBoolRelation none first second=true
  | .edge state => fun first second => electionSPSeedBoolRelation (some state) first second=true
  | .parallel first second => electionMSOParallelUnion 2 (electionSPNetworkGraph first) (electionSPNetworkGraph second)
  | .series first second => transportedRelation
      (electionSPSeriesNormalization (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second))
      (electionMSOSeriesUnion (electionSPNetworkGraph first) (electionSPNetworkGraph second))
  | .add forward backward body => electionOriginalPoleClosure (electionSPNetworkGraph body) (Sum.inl 0) (Sum.inl 1) forward backward
  | .exchange body => transportedRelation (electionSPPoleSwapLabels (ElectionSPNetworkInterior body)) (electionSPNetworkGraph body)

theorem network_graph_unit : electionSPNetworkGraph .unit =
    (fun a b => electionSPSeedBoolRelation none a b = true) := by sorry

theorem network_graph_edge (mode : Fin 3) : electionSPNetworkGraph (.edge mode) =
    (fun a b => electionSPSeedBoolRelation (some mode) a b = true) := by sorry

theorem network_graph_series (left right : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.series left right) = transportedRelation
      (electionSPSeriesNormalization (ElectionSPNetworkInterior left) (ElectionSPNetworkInterior right))
      (electionMSOSeriesUnion (electionSPNetworkGraph left) (electionSPNetworkGraph right)) := by sorry

theorem network_graph_parallel (left right : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.parallel left right) =
      electionMSOParallelUnion 2 (electionSPNetworkGraph left) (electionSPNetworkGraph right) := by sorry

theorem network_graph_add (forward backward : Bool) (body : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.add forward backward body) =
      electionOriginalPoleClosure (electionSPNetworkGraph body) (.inl 0) (.inl 1) forward backward := by sorry

theorem network_graph_exchange (body : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.exchange body) = transportedRelation
      (electionSPPoleSwapLabels (ElectionSPNetworkInterior body)) (electionSPNetworkGraph body) := by sorry

theorem network_series_left_pole (L R : Type) (pole : Fin 2) :
    @electionMSOSeriesLeftEmbedding L R (.inl pole) = if pole.val=0 then .inl 0 else .inl 1 := by sorry

theorem network_series_left_value (L R : Type) (value : L) :
    @electionMSOSeriesLeftEmbedding L R (.inr value) = .inr (.inl value) := by sorry

theorem network_series_right_pole (L R : Type) (pole : Fin 2) :
    @electionMSOSeriesRightEmbedding L R (.inl pole) = if pole.val=0 then .inl 1 else .inl 2 := by sorry

theorem network_series_right_value (L R : Type) (value : R) :
    @electionMSOSeriesRightEmbedding L R (.inr value) = .inr (.inr value) := by sorry

theorem network_swap_pole (A : Type) (pole : Fin 2) :
    @electionSPPoleSwapCoordinate A (.inl pole) = if pole.val=0 then .inl 1 else .inl 0 := by sorry

theorem network_swap_value (A : Type) (value : A) :
    electionSPPoleSwapCoordinate (.inr value) = .inr value := by sorry

theorem network_normalize_zero (L R : Type) :
    (electionSPSeriesNormalization L R).forward (.inl 0) = .inl 0 := by sorry

theorem network_normalize_one (L R : Type) :
    (electionSPSeriesNormalization L R).forward (.inl 1) = .inr (.inl 0) := by sorry

theorem network_normalize_two (L R : Type) :
    (electionSPSeriesNormalization L R).forward (.inl 2) = .inl 1 := by sorry

theorem network_normalize_left (L R : Type) (value : L) :
    (electionSPSeriesNormalization L R).forward (.inr (.inl value)) = .inr (.inr (.inl value)) := by sorry

theorem network_normalize_right (L R : Type) (value : R) :
    (electionSPSeriesNormalization L R).forward (.inr (.inr value)) = .inr (.inr (.inr value)) := by sorry

section
variable {I : Type u}
abbrev CyclicAtlasVertex (sizes : I → Nat) := Sigma (fun i => Fin (sizes i))

def cyclicAtlasPermutation (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :
    LabelIso (CyclicAtlasVertex sizes) (CyclicAtlasVertex sizes) where
  forward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).forward v.snd⟩
  backward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).backward v.snd⟩
  left_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).left_inverse j)
  right_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).right_inverse j)

end

abbrev OrbitCycleVertex {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :=
  CyclicAtlasVertex (orbitCycleSizes length sizes)

abbrev ReturnCycleVertex {slots : Nat} (sizes : Fin (slots + 1) → Nat) :=
  CyclicAtlasVertex (fun i => sizes i + 1)

abbrev NumericCycleProfileVertex (profile : NumericCycleProfile) :=
  CyclicAtlasVertex (numericCycleProfileIndexLength profile)

def numericCycleProfilePermutation (profile : NumericCycleProfile) :
    LabelIso (NumericCycleProfileVertex profile) (NumericCycleProfileVertex profile) :=
  cyclicAtlasPermutation (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
def everywhere (n : Nat) : Nat := Nat.card (RootSubsetGraph (Fin n) (fun _ => True))

def cRootedPopulation {V : Type} (action : LabelIso V V) : Nat :=
  Nat.card {graph : RootSubsetGraph (Option V) (fun _ => True) //
    PermutationInvariant (protectedOptionLabels action) graph.val}


abbrev CycleFunctional := (List Nat → Rat) → Rat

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

def cTreeStep (bound : Nat) (tree : CycleFunctional) : CycleFunctional :=
  let forest := cSet bound tree
  let cone := cMul bound cX (cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne])
  let child := cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne, cScale bound (-1) tree]
  cMul bound cone child

def cIterate (step : CycleFunctional → CycleFunctional) (n : Nat) : CycleFunctional :=
  Nat.rec cZero (fun _ previous => step previous) n

def blocks (n : Nat) : Nat := Nat.card (SeseBlockStructure (Fin n))

def sShift (f : RationalSeries) : RationalSeries | 0 => 0 | n+1 => f n

def sExp (f : RationalSeries) : RationalSeries
  | 0 => 1
  | n+1 => mkRat 1 (n+1) * ((List.finRange (n+1)).map (fun i =>
      (i.val+1 : Nat)*f (i.val+1)*sExp f (n-i.val))).sum
termination_by n => n
decreasing_by omega

def sProduct (f g : RationalSeries) : RationalSeries :=
  fun n => ((List.finRange (n+1)).map (fun i => f i.val*g (n-i.val))).sum

def sOne : RationalSeries := fun n => if n=0 then 1 else 0

def numerator (tau : RationalSeries) : RationalSeries :=
  sProduct (sProduct tau (sExp tau)) (fun n => 2*sExp tau n-sOne n)


def flat (n : Nat) : Nat := Nat.card (ValidFlatGraph (Fin (n+1)) (0 : Fin (n+1)))

def flatCoefficients : RationalSeries := fun n => mkRat (flat n : Int) n.factorial

def denominator (tau : RationalSeries) : RationalSeries :=
  fun n => 2*sExp tau n-sOne n-2*sProduct tau (sExp tau) n

def returns (n : Nat) : Nat := Nat.card (ReturnLeafGraph (Fin (n+1)) (0 : Fin (n+1)))

structure GeometrySpecification : Prop where
  normalForm : ∀ n (E : Fin n → Fin n → Prop), Loopless E → Strong E →
    ∃ N, Reach (PartitionStep E) (discretePartition (Fin n)) N ∧ PartitionNormal E N ∧
      (∀ T, Reach (PartitionStep E) (discretePartition (Fin n)) T → PartitionNormal E T → T=N) ∧
      (PartitionOneCell N ↔ HasUnpointedHeader E)
  hierarchy : ∀ n (E : Fin n → Fin n → Prop) h, Flow E h →
    (T1T2Collapse E h ↔ EntryHierarchy E (fun _ => True) h)
  regions : ∀ n (E : Fin n → Fin n → Prop) h, Flow E h → T1T2Collapse E h →
    ∃ header, RegionAssembly E h (componentOf E) header
  assembly : ∀ n (E : Fin n → Fin n → Prop) h (I : Type) (label : Fin n → I) header,
    RegionAssembly E h label header → T1T2Collapse E h ∧ ∀ a b, SameSCC E a b ↔ label a=label b
  canonical : ∀ n (E : Fin n → Fin n → Prop) h (I J : Type) (label : Fin n → I) header
    (other : Fin n → J) otherHeader, RegionAssembly E h label header → RegionAssembly E h other otherHeader →
      (∀ a b, label a=label b ↔ other a=other b) ∧ ∀ v, header (label v)=otherHeader (other v)
  deletion : ∀ n (E F : Fin n → Fin n → Prop) h, (∀ u v, F u v → E u v) →
    Flow F h → T1T2Collapse E h → T1T2Collapse F h
  insertion : ∀ n (E : Fin n → Fin n → Prop) h a b, Flow E h → T1T2Collapse E h →
    Dominates E h b a → T1T2Collapse (insertEdge E a b) h
  returns : ∀ n (E : Fin n → Fin n → Prop) h, Strong E → T1T2Collapse E h →
    ((∀ root, T1T2Collapse E root) ↔ (∀ root, T1T2Collapse (rootSkeleton E h) root) ∧ RootReturnCertificates E h)
  sese : ∀ n (E : Fin n → Fin n → Prop) (S : Fin n → Prop) root e outside, Strong E →
    (∀ r, T1T2Collapse E r) → EntryHierarchy E (fun _ => True) root →
    HierarchyDescent E (fun _ => True) root S e → ¬S outside →
    ∃ a, ExitSource E S a ∧ ∀ w, ExitSource E S w → w=a
  peel : ∀ n (E : Fin n → Fin n → Prop) (S : Fin n → Prop) (b x : {q // S q}) h,
    (∀ a d, ¬S a → S d → E a d → d=b.val) → Strong E →
    (∀ a d, S a → S d → Reach (inside E S) a d) → ¬S h →
    (∀ u v, S u → ¬S v → E u v → ∀ xs, Path E v xs b.val → h ∈ xs++[b.val]) →
    (T1T2Collapse E x.val ↔ T1T2Collapse (blockRelation E S) none ∧ T1T2Collapse (returnRelation E S b) (some x))
  quotient : ∀ n (E : Fin n → Fin n → Prop) h (Q : Type) (f : Fin n → Q),
    (∀ q, ∃ v, f v=q) → StrongFibers E f → Flow E h → T1T2Collapse E h →
    T1T2Collapse (quotientRelation E f) (f h)
  unquotient : ∀ n (E : Fin n → Fin n → Prop) (S : Fin n → Prop) h b,
    (∀ a d, ¬S a → S d → E a d → d=b) → ¬S h → Flow E h → HUreducible (inside E S) b →
    T1T2Collapse (blockRelation E S) (blockVertex S h) → T1T2Collapse E h
  flat : ∀ n (E : Fin n → Fin n → Prop) h, Strong E → Acyclic (deleteVertex E h) →
    ((∀ root, T1T2Collapse E root) ↔ UniqueConeEscapeTargets E h)
  returnDeletion : ∀ n (E : Fin n → Fin n → Prop) r, (∀ root, T1T2Collapse E root) →
    Strong (inducedRelation E (fun v => v≠r)) → ∀ root, T1T2Collapse (inducedRelation E (fun v => v≠r)) root
  uniqueReturn : ∀ n (E : Fin n → Fin n → Prop) x u v, Strong E →
    (∀ a b, a≠x → b≠x → Reach (inside E (fun w => w≠x)) a b) →
    u≠x → v≠x → u≠v → E u x → E v x → ¬T1T2Collapse E u ∨ ¬T1T2Collapse E v
  someElection : ∀ n (E : Fin n → Fin n → Prop), SomeElectionReducible E ↔
    NonSourceElectionRegions E ∧ ∀ C : SourceComponent E, ∃ h, T1T2Collapse (componentRelation E C.val) h
  everyElection : ∀ n (E : Fin n → Fin n → Prop), EveryElectionReducible E ↔
    NonSourceElectionRegions E ∧ ∀ C : SourceComponent E, ∀ h, T1T2Collapse (componentRelation E C.val) h

def returnCoefficients : RationalSeries := fun n => mkRat (returns n : Int) n.factorial

def sPower (f : RationalSeries) : Nat → RationalSeries
  | 0 => sOne
  | k+1 => sProduct (sPower f k) f

def sCompose (f g : RationalSeries) : RationalSeries :=
  fun n => ((List.finRange (n+1)).map (fun k => f k.val*sPower g k.val n)).sum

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

structure NetworkRecognizer where
  State : Type
  states : FiniteListing State
  equality : DecidableEq State
  unit : State
  edge : Fin 3 → State
  series : State → State → State
  parallel : State → State → State
  add : Bool → Bool → State → State
  exchange : State → State
  accept : State → Bool


def NetworkRecognizer.evaluate (machine : NetworkRecognizer) :
    ElectionSPNetworkExpression → machine.State
  | .unit => machine.unit
  | .edge state => machine.edge state
  | .series first second => machine.series (machine.evaluate first) (machine.evaluate second)
  | .parallel first second => machine.parallel (machine.evaluate first) (machine.evaluate second)
  | .add forward backward body => machine.add forward backward (machine.evaluate body)
  | .exchange body => machine.exchange (machine.evaluate body)


def NetworkRecognition : Prop := ∃ machine : NetworkRecognizer,
  ∀ expression : ElectionSPNetworkExpression,
    machine.accept (machine.evaluate expression) = true ↔
      ElectionOriginalProperBlockCondition (electionSPNetworkGraph expression)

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


structure CycleFunctionalSpecification : Prop where
  equations : ∀ bound, CycleFunctionalEquations bound (cOperands bound)
  normalization : ∀ (V : Type) (vertices : FiniteListing V) (action : LabelIso V V)
    (profile : NumericCycleProfile), PermutationOrbitInventory vertices action = profile.multiplicity →
    ∀ bound, cRootedCoefficient bound profile =
      if numericCycleProfileWeight profile ≤ bound
      then mkRat (cRootedPopulation action : Int) (numericCycleCentralizerFactor profile) else 0
  compatible : ∀ first last profile, numericCycleProfileWeight profile ≤ first →
    numericCycleProfileWeight profile ≤ last →
    cRootedCoefficient first profile = cRootedCoefficient last profile

def sQuotient (den num : RationalSeries) : RationalSeries
  | 0 => num 0
  | n+1 => num (n+1)-((List.finRange (n+1)).map (fun i => den (i.val+1)*sQuotient den num (n-i.val))).sum
termination_by n => n
decreasing_by omega

def sLog (content : RationalSeries) : RationalSeries
  | 0 => 0
  | n+1 => content (n+1)-mkRat 1 (n+1)*((List.finRange n).map (fun i =>
      (i.val+1 : Nat)*sLog content (i.val+1)*content (n-i.val))).sum
termination_by n => n
decreasing_by omega

def adams (period : Nat) (content : RationalSeries) : RationalSeries :=
  fun degree => if period∣degree then content (degree/period) else 0

def unrootedUEEOperator (rooted : RationalSeries) : RationalSeries :=
  let child := sShift rooted
  fun degree => ((List.finRange degree).map (fun i => (phi (i.val+1) : Rat)*mkRat 1 (i.val+1)*
    sLog (sQuotient (fun mass => sOne mass-adams (i.val+1) child mass) sOne) degree)).sum-
      sProduct child (sProduct child (sQuotient (fun mass => sOne mass-child mass) sOne)) degree

def edges {n : Nat} (E : Fin n → Fin n → Prop) : Nat :=
  Nat.card {pair : Fin n × Fin n // E pair.1 pair.2}


structure EdgeSpecification : Prop where
  upper : ∀ n (E : Fin n → Fin n → Prop), Strong E → Loopless E →
    (∀ h, T1T2Collapse E h) → edges E ≤ 2*(n-1)
  doubledTree : ∀ n (h : Fin n) (tree : RootedParentTree (Fin n) h),
    Strong (doubledTree tree) ∧ Loopless (doubledTree tree) ∧
    (∀ root, T1T2Collapse (doubledTree tree) root) ∧ edges (doubledTree tree) = 2*(n-1)


abbrev RotationVertices {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :=
  OrbitCycleVertex ell gamma


def rotationZero (ell : Nat) : Fin (ell+1) := ⟨0,Nat.zero_lt_succ ell⟩

theorem rotation_origin_bound {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :
    0<(ell+1)*(gamma (rotationZero t)+1) := by sorry

def rotationOrigin {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) : RotationVertices ell gamma :=
  ⟨rotationZero t,⟨0,rotation_origin_bound ell gamma⟩⟩


def rotationOne (ell : Nat) : Fin (ell+1) :=
  ⟨1%(ell+1),rotation_mod_bound ell 1⟩

theorem rotation_vertex_bound {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationVertices ell gamma) :
    (v.2.val+1)%((ell+1)*(gamma v.1+1))<((ell+1)*(gamma v.1+1)) := by sorry

def rotationNext {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationVertices ell gamma) : RotationVertices ell gamma :=
  ⟨v.1,⟨(v.2.val+1)%((ell+1)*(gamma v.1+1)),
    rotation_vertex_bound v⟩⟩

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


def rotationIterate {V : Type} (f : V → V) (n : Nat) (v : V) : V :=
  Nat.rec v (fun _ w => f w) n

def rotationExactPeriod {V : Type} (f : V → V) (v : V) (period : Nat) : Prop :=
  0<period ∧ rotationIterate f period v=v ∧
    ∀ n, 0<n → n<period → rotationIterate f n v≠v


def rotationRegionReturn {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (v : RotationFiber a (rotationZero ell)) :
    RotationFiber a (rotationZero ell) :=
  ⟨rotationIterate rotationNext (ell+1) v.val,by
    have positions := rotation_position_iterate a (ell+1) v.val
    have zeroMod : (⟨(ell+1)%(ell+1),Nat.mod_lt _ (Nat.zero_lt_succ ell)⟩ : Fin (ell+1))=0 :=
      Fin.ext (Nat.mod_self _)
    exact positions.trans ((congrArg₂ (fun x y : Fin (ell+1) => x+y) v.property zeroMod).trans (Fin.add_zero 0))⟩

abbrev RotationReturnVertices {t : Nat} (gamma : Fin (t+1) → Nat) :=
  ReturnCycleVertex gamma

theorem rotation_return_bound {t : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationReturnVertices gamma) : (v.2.val+1)%(gamma v.1+1)<gamma v.1+1 := by sorry

def rotationReturnNext {t : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationReturnVertices gamma) : RotationReturnVertices gamma :=
  ⟨v.1,⟨(v.2.val+1)%(gamma v.1+1),rotation_return_bound v⟩⟩

def rotationRootedCount {t : Nat} (gamma : Fin (t+1) → Nat)
    (h : RotationReturnVertices gamma) : Nat :=
  Nat.card {E : RotationReturnVertices gamma → RotationReturnVertices gamma → Prop //
    Strong E ∧ Loopless E ∧ T1T2Collapse E h ∧
      ∀ u v, E u v ↔ E (rotationReturnNext u) (rotationReturnNext v)}


def rotationReturnCount {t : Nat} (gamma : Fin (t+1) → Nat) : Nat :=
  Nat.card {G : PointedRegion (RotationReturnVertices gamma) //
    rotationReturnNext G.1=G.1 ∧ ∀ u v, G.2.val u v ↔
      G.2.val (rotationReturnNext u) (rotationReturnNext v)}

structure RootedOrbitTransferSpecification : Prop where
  injective : ∀ {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a b : RotationAssignment ell gamma),
    (∀ u v, a.val u=a.val v ↔ b.val u=b.val v) → a=b
  count : ∀ {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat),
    Nat.card (RotationConfiguration ell gamma)=(ell+1)^t*rotationReturnCount gamma
  noHeader : ∀ {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat),
    (∀ i, gamma i≠0) → Nat.card (RotationConfiguration ell gamma)=0
  fixedHeader : ∀ {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat)
    (h : RotationReturnVertices gamma), rotationReturnNext h=h →
    Nat.card (RotationConfiguration ell gamma)=
      (ell+1)^t*Nat.card {i : Fin (t+1) // gamma i=0}*rotationRootedCount gamma h
  period : ∀ {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (v : RotationFiber a (rotationZero ell)) period,
    rotationExactPeriod (rotationRegionReturn a) v period →
      rotationExactPeriod rotationNext v.val ((ell+1)*period)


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

structure StructuralSpecification : Prop where
  hu : ∀ n (E : Fin n → Fin n → Prop) h, Flow E h →
    (T1T2Collapse E h ↔ HUreducible E h)
  singleEntry : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    ((∀ h, T1T2Collapse E h) ↔ SingleEntryAfterDeletion E)
  reversal : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    (∀ h, T1T2Collapse E h) → ∀ h, T1T2Collapse (fun a b => E b a) h


structure SupportSpecification : Prop where
  blocks : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    ((∀ r, T1T2Collapse E r) ↔ ∀ B, MaximalBiconnectedBlock E B →
      ∀ r, T1T2Collapse (inducedRelation E B) r)
  minor : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    (∀ r, T1T2Collapse E r) → NoK4Minor (UndirectedSupport E)
  induced : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    (∀ r, T1T2Collapse E r) → ∀ S,
      NoK4Minor (UndirectedSupport (inducedRelation E S))


def oneMinus (rooted : RationalSeries) : RationalSeries := fun n => sOne n-sShift rooted n

def eulerTrace (content : RationalSeries) : RationalSeries := fun n =>
  ((List.finRange n).map (fun i => if n%(i.val+1)=0 then mkRat 1 (i.val+1)*content (n/(i.val+1)) else 0)).sum

def rootedUEEOperator (rooted : RationalSeries) : RationalSeries :=
  sExp (eulerTrace (sProduct (sShift rooted) (sQuotient (oneMinus rooted) sOne)))

def ueeSetoid (V : Type) : Setoid {E : V → V → Prop // Loopless E ∧ ElectionOriginalUniqueEntryEdge E} where
  r := fun first second => Nonempty (GraphIso first.val second.val)
  iseqv := ⟨fun graph => ⟨GraphIso.refl graph.val⟩,
    fun ⟨iso⟩ => ⟨iso.symm⟩,fun ⟨first⟩ ⟨second⟩ => ⟨first.trans second⟩⟩

def ueeUnrooted (n : Nat) : Rat :=
  Nat.card {graph : Quotient (ueeSetoid (Fin n)) // Nonempty (Fin n)}

structure StructureEverywhereSpecification : Prop where
  geometry : GeometrySpecification
  singleEntryAndReversal : StructuralSpecification
  edgeBoundAndWitnesses : EdgeSpecification
  decoratedOrbitTransfer : RootedOrbitTransferSpecification
  ordinarySpecies : ∃ tau marked blockSeries,
    SeriesSpecification tau marked blockSeries ∧
    (∀ n, blockSeries n=mkRat (blocks n : Int) n.factorial) ∧
    (∀ n, mkRat (everywhere (n+1) : Int) n.factorial=
      sCompose flatCoefficients blockSeries n) ∧
    (∀ t p c, SeriesSpecification t p c → t=tau ∧ p=marked ∧ c=blockSeries)
  uniqueEntrySpecies : ueeRooted=rootedUEEOperator ueeRooted ∧
    ueeUnrooted=unrootedUEEOperator ueeRooted ∧
    ∀ a b : RationalSeries, a=rootedUEEOperator a →
      b=unrootedUEEOperator a → a=ueeRooted ∧ b=ueeUnrooted
  support : SupportSpecification
  finiteNetworkRecognition : NetworkRecognition
  rootedCycleIndex : CycleFunctionalSpecification
  closedUnpointedCycleIndex : BareUnpointedSpecification

theorem structure_everywhere_package : StructureEverywhereSpecification := by sorry

end ReducibleFlow.Statement
