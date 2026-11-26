module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
universe q u v w z

section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
section
variable {V : Type u}
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def PartitionOneCell (R : Setoid V) : Prop := ∃ a, ∀ b, R.r b a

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

def SameSCC (E : V → V → Prop) (a b : V) : Prop :=
  Reach E a b ∧ Reach E b a

def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


def DeletedSCC (E : V → V → Prop) (root t v : V) : Prop :=
  v ≠ root ∧ SameSCC (deleteVertex E root) t v

def inside (E : V → V → Prop) (S : V → Prop) (a b : V) : Prop :=
  S a ∧ S b ∧ E a b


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

def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

def StrongRootedGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ T1T2Collapse E h}

abbrev PartitionBlock (partition : Setoid V) (block : Quotient partition) :=
  {v : V // Quotient.mk partition v = block}

def StrongSimpleGraph (V : Type u) := {E : V → V → Prop // Strong E ∧ Loopless E}

def SomewhereStrongGraph (V : Type u) :=
  {graph : StrongSimpleGraph V // ∃ h, T1T2Collapse graph.val h}

def inducedRelation (E : V → V → Prop) (S : V → Prop)
    (a b : {v : V // S v}) : Prop := E a.val b.val

def HasUnpointedHeader (E : V → V → Prop) : Prop := ∃ root, T1T2Collapse E root

noncomputable def portalTargetTag (up targeted : V → Prop) (v : V) : Bool × Bool :=
  (decide (up v), decide (targeted v))

noncomputable def selectionSize (labels : List V) (selected : V → Prop) : Nat := by
  classical
  exact (labels.filter (fun v => decide (selected v))).length

noncomputable def subtypeVertices (S : V → Prop) (vertices : List V) :
    List {v : V // S v} := by
  classical
  exact vertices.filterMap (fun v => if h : S v then some ⟨v, h⟩ else none)

def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

def RootedFocusForest (V : Type u) :=
  {focus : V → Option V // Acyclic (fun a b => focus a = some b)}

def ForestArc (forest : RootedFocusForest V) (a b : V) : Prop :=
  forest.val a = some b

def FocusHasChild (forest : RootedFocusForest V) (v : V) : Prop :=
  ∃ c, ForestArc forest c v

def FocusIsUp (forest : RootedFocusForest V) (v : V) : Prop := forest.val v = none

noncomputable def focusChartTag (forest : RootedFocusForest V) (v : V) : Bool × Bool :=
  (decide (FocusIsUp forest v), decide (FocusHasChild forest v))

def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v


def ConeAvoidCoverage (E : V → V → Prop) (root : V) (cones : V → Prop) : Prop :=
  Flow E root ∧ ∀ i, cones i → ∀ v, v ≠ i → Reach (deleteVertex E i) root v

structure RootedParentTree (V : Type u) (h : V) where
  parent : V → V
  root : parent h = h
  acyclic : Acyclic (fun a b => b ≠ h ∧ a = parent b)
  flow : Flow (fun a b => b ≠ h ∧ a = parent b) h

def focusGraftParent (forest : RootedFocusForest V) : Sum Unit V → Sum Unit V
  | .inl _ => .inl ()
  | .inr v => match forest.val v with
    | none => .inl ()
    | some p => .inr p

def RootSubsetGraph (V : Type u) (selected : V → Prop) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ ∀ h, selected h → T1T2Collapse E h}

def Source (E : V → V → Prop) (root : V) : Prop := ∀ v, ¬ E v root

abbrev SimpleCoreFamily (Q : (V → V → Prop) → Prop) :=
  {E : V → V → Prop // Loopless E ∧ Q E}

structure LevelMarkedFlatSpec (E : V → V → Prop) (h : V) (seeds : V → Prop) (ret : Option V) : Prop where
  seedNonroot : ∀ s, seeds s → s ≠ h
  properReturn : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r
  strong : Strong E
  flat : Acyclic (deleteVertex E h)
  loopless : Loopless E
  marked : ∀ s, seeds s → T1T2Collapse E s
  physical : ∀ r, ret = some r → Strong (inducedRelation E (fun v => v ≠ r)) ∧
    (∀ v, E r v ↔ v = h)

def returnRelation (E : V → V → Prop) (S : V → Prop) (b : {w // S w}) :
    Option {w // S w} → Option {w // S w} → Prop
  | some a, some d => E a.val d.val
  | some a, none => ∃ w, ¬ S w ∧ E a.val w
  | none, some d => d = b
  | none, none => False

abbrev DAGraph (V : Type u) := {E : V → V → Prop // Acyclic E}

def Sink (E : V → V → Prop) (sink : V) : Prop := ∀ v, ¬ E sink v

abbrev RootComplement (a : V) := {v : V // v ≠ a}

def discretePartition (V : Type u) : Setoid V where
  r := Eq
  iseqv := ⟨Eq.refl, Eq.symm, Eq.trans⟩

abbrev FixedSingleSourceDAG (V : Type u) :=
  {graph : DAGraph (Sum Unit V) // ∀ v, Source graph.val v ↔ v = .inl ()}

def OnlyOutputNeighbor (E : V → V → Prop) (r a : V) : Prop :=
  E a r ∧ ∀ b, E a b → b = r

abbrev FixedSourceMarkedSinkDAG (V : Type u) (r : V) :=
  {graph : FixedSingleSourceDAG V // Sink graph.val.val (.inr r)}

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

def ExactlyTwoPredecessors (E : V → V → Prop) (v : V) : Prop :=
  ∃ p q, E p v ∧ E q v ∧ p ≠ q ∧ ∀ r, E r v → r = p ∨ r = q

def ExactlyOnePredecessor (E : V → V → Prop) (v : V) : Prop :=
  ∃ p, E p v ∧ ∀ q, E q v → q = p


abbrev OrdinaryTwoMark (a b : V) := {v : V // v ≠ a ∧ v ≠ b}

structure LevelSlotColorSpec (h : V) (marks children : V → Prop) (ret : Option V) : Prop where
  markNonroot : ∀ v, marks v → v ≠ h
  childNonroot : ∀ v, children v → v ≠ h
  disjoint : ∀ v, marks v → ¬ children v
  properReturn : ∀ r, ret = some r → r ≠ h ∧ ¬ marks r ∧ ¬ children r

abbrev LevelMarkedFlatGraph (V : Type u) (h : V) (seeds : V → Prop) (ret : Option V) :=
  {E : V → V → Prop // LevelMarkedFlatSpec E h seeds ret}

noncomputable def levelActualReturnShot (E : V → V → Prop) (ret : Option V) (a : V) : Bool :=
  decide (∃ r, ret = some r ∧ E a r)

inductive Path (E : V → V → Prop) : V → List V → V → Prop where
  | nil {a} : Path E a [] a
  | cons {a b c xs} : E a b → Path E b xs c →
      a ∉ xs ++ [c] → Path E a (a :: xs) c

def Dominates (E : V → V → Prop) (root x target : V) : Prop :=
  x = root ∨ x = target ∨ ¬ Reach (deleteVertex E x) root target


def HUreducible (E : V → V → Prop) (root : V) : Prop :=
  ∃ F : V → V → Prop,
    (∀ u v, F u v → E u v) ∧
    Acyclic F ∧
    (∀ u v, E u v → ¬ F u v → Dominates E root v u)


def PartitionCross (E : V → V → Prop) (R : Setoid V) (a b : V) : Prop :=
  ¬ R.r a b ∧ ∃ x y, R.r x a ∧ R.r y b ∧ E x y

def PartitionEligible (E : V → V → Prop) (R : Setoid V) (p v : V) : Prop :=
  PartitionCross E R p v ∧ ∀ x, PartitionCross E R x v → R.r x p

def PartitionNormal (E : V → V → Prop) (R : Setoid V) : Prop :=
  ∀ p v, ¬ PartitionEligible E R p v

def CoverPredicate (required : V → Prop) := {chosen : V → Prop // ∀ v, required v → chosen v}

abbrev FlatMarkedConeData (V : Type u) (portal : V) :=
  Sigma (fun dag : {dag : DAGraph V // ∀ a, Source dag.val a ↔ a = portal} =>
    CoverPredicate (Sink dag.val.val))

def FlatStrongGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Acyclic (deleteVertex E h) ∧ Loopless E}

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

def RootedReducible (root : V) (E : V → V → Prop) : Prop :=
  Flow E root ∧ T1T2Collapse E root

def RootedSource (root : V) (E : V → V → Prop) : Prop :=
  RootedReducible root E ∧ Source E root

def RootedSourceSink (root sink : V) (E : V → V → Prop) : Prop :=
  RootedReducible root E ∧ Source E root ∧ Sink E sink ∧ ∀ v, Reach E v sink

abbrev FreshSourceSinkGraph (V : Type u) (h : V) :=
  {edges : Option V → Option V → Prop // Loopless edges ∧ RootedSourceSink (some h) none edges}

def RootedExit (h exit : V) (E : V → V → Prop) : Prop :=
  RootedReducible h E ∧ ∀ v, Reach E v exit

def encodeEntryLoops (E : V → V → Prop) (root a b : V) : Prop :=
  b ≠ root ∧ ((a = b ∧ E a root) ∨ (a ≠ b ∧ E a b))

def decodeEntryLoops (F : V → V → Prop) (root a b : V) : Prop :=
  a ≠ b ∧ ((b = root ∧ F a a) ∨ (b ≠ root ∧ F a b))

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

def freshSinkRelation (edges : V → V → Prop) (marks : V → Prop) : Option V → Option V → Prop
  | none, _ => False
  | some a, none => marks a
  | some a, some b => edges a b

def TreeArc {h : V} (tree : RootedParentTree V h) (a b : V) : Prop :=
  b ≠ h ∧ a = tree.parent b

def doubledTree {h : V} (tree : RootedParentTree V h) (a b : V) : Prop :=
  TreeArc tree a b ∨ TreeArc tree b a

def PointedRegion (V : Type u) := Sigma (fun h : V => StrongRootedGraph V h)

def SingleEntryAfterDeletion (E : V → V → Prop) : Prop :=
  ∀ root t, t ≠ root →
    ∀ u v p q, ¬ DeletedSCC E root t u → DeletedSCC E root t v →
      ¬ DeletedSCC E root t p → DeletedSCC E root t q →
      E u v → E p q → v = q


def RootReturnCertificates (E : V → V → Prop) (h : V) : Prop :=
  ∀ t, t ≠ h → ∃ b : {q // DeletedSCC E h t q},
    (∀ a d, ¬ DeletedSCC E h t a → DeletedSCC E h t d → E a d → d = b.val) ∧
      ∀ root, T1T2Collapse (returnRelation E (DeletedSCC E h t) b) root

def DominatorCone (E : V → V → Prop) (h x v : V) : Prop := Dominates E h x v

def UniqueConeEscapeTargets (E : V → V → Prop) (h : V) : Prop :=
  ∀ x, x ≠ h → ∀ a d p q,
    DominatorCone E h x a → ¬ DominatorCone E h x d →
    DominatorCone E h x p → ¬ DominatorCone E h x q → E a d → E p q → d = q


def ExitSource (E : V → V → Prop) (S : V → Prop) (a : V) : Prop :=
  S a ∧ ∃ b, ¬ S b ∧ E a b

def MaximalBiconnectedBlock (E : V → V → Prop) (B : V → Prop) : Prop :=
  RobustSupport E B ∧ ∀ S, RobustSupport E S →
    (∀ v, B v → S v) → ∀ v, S v → B v

def insertEdge (E : V → V → Prop) (a b u v : V) : Prop :=
  E u v ∨ (u = a ∧ v = b)

noncomputable def blockVertex (S : V → Prop) (a : V) : Option {w // ¬ S w} := by
  classical
  exact if h : S a then none else some ⟨a, h⟩

def StrictDominates (E : V → V → Prop) (h a b : V) : Prop :=
  Dominates E h a b ∧ a ≠ b

structure DominatorParents (E : V → V → Prop) (h : V) where
  parent : V → V
  root : parent h = h
  strict : ∀ v, v ≠ h → StrictDominates E h (parent v) v
  nearest : ∀ v, v ≠ h → ∀ a, a ≠ v → Dominates E h a v → Dominates E h a (parent v)

theorem subtypeVertices_complete {S : V → Prop} (vertices : List V)
    (cover : ∀ v, S v → v ∈ vertices) :
    ∀ w : {v : V // S v}, w ∈ subtypeVertices S vertices := by sorry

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

def componentRelation (E : V → V → Prop) (C : Component E) := inducedRelation E (fun v => componentOf E v = C)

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

def ComponentEntryAt (E : V → V → Prop) (C : Component E) (h : {v : V // componentOf E v = C}) : Prop :=
  ∀ a b, E a b → componentOf E b = C → componentOf E a ≠ C → b = h.val

def NonSourceElectionRegions (E : V → V → Prop) : Prop :=
  ∀ C : Component E, ¬ Source (Condensation E) C →
    ∃ h : {v : V // componentOf E v = C}, ComponentEntryAt E C h ∧ T1T2Collapse (componentRelation E C) h

theorem top_block_escape {E : V → V → Prop} {h t b u v : V} {xs : List V}
    (entry : ∀ a d, ¬ DeletedSCC E h t a → DeletedSCC E h t d → E a d → d = b)
    (headerIn : DeletedSCC E h t b) (member : DeletedSCC E h t u)
    (outside : ¬ DeletedSCC E h t v) (edge : E u v)
    (path : Path E v xs b) :
    (∀ w, w ∈ xs → ¬ DeletedSCC E h t w) ∧ h ∈ xs ++ [b] := by sorry

theorem return_base_reducible {E : V → V → Prop} {S : V → Prop}
    {b : {v // S v}} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E)
    (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d)
    (outsideRoot : ¬ S h) (original : T1T2Collapse E h) :
    T1T2Collapse (returnRelation E S b) (some b) ∧
      T1T2Collapse (returnRelation E S b) none := by sorry

theorem dominator_cones_laminar {E : V → V → Prop} {h x z v : V}
    (flow : Flow E h) (left : DominatorCone E h x v)
    (right : DominatorCone E h z v) :
    (∀ w, DominatorCone E h x w → DominatorCone E h z w) ∨
      (∀ w, DominatorCone E h z w → DominatorCone E h x w) := by sorry

theorem flat_cone_no_shot_root {E : V → V → Prop} {h x a : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h)
    (member : DominatorCone E h x a) : ¬ E a x := by sorry

def ConeFocus (E : V → V → Prop) (h x e : V) : Prop :=
  x ≠ h ∧ ¬ DominatorCone E h x e ∧
    (∃ a, DominatorCone E h x a ∧ E a e) ∧
      ∀ a d, DominatorCone E h x a → ¬ DominatorCone E h x d → E a d → d = e

theorem nested_cone_focus_target {E : V → V → Prop} {h x z a d e : V}
    (nested : ∀ w, DominatorCone E h x w → DominatorCone E h z w)
    (focus : ConeFocus E h z e) (source : DominatorCone E h x a)
    (outside : ¬ DominatorCone E h z d) (edge : E a d) : d = e := by sorry

theorem return_vertex_not_focus {E : V → V → Prop} {h r x : V}
    (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r))) :
    ¬ ConeFocus E h x r := by sorry

theorem return_shot_in_valid_cone {E : V → V → Prop} {h r x a : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (different : x ≠ h) (valid : T1T2Collapse E x)
    (member : DominatorCone E h x a) (edge : E a r) :
    DominatorCone E h x r := by sorry

def DominatorChild {E : V → V → Prop} {h : V} (parents : DominatorParents E h) (p c : V) : Prop :=
  c ≠ h ∧ parents.parent c = p

theorem return_shooting_child_unique {E : V → V → Prop} {h r p c d a b : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (parents : DominatorParents E h)
    (first : DominatorChild parents p c) (second : DominatorChild parents p d)
    (firstValid : T1T2Collapse E c) (secondValid : T1T2Collapse E d)
    (firstMember : DominatorCone E h c a) (secondMember : DominatorCone E h d b)
    (firstShot : E a r) (secondShot : E b r) : c = d := by sorry

theorem return_shooting_cones_comparable {E : V → V → Prop} {h r c d a b : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (firstNe : c ≠ h) (secondNe : d ≠ h)
    (firstValid : T1T2Collapse E c) (secondValid : T1T2Collapse E d)
    (firstMember : DominatorCone E h c a) (secondMember : DominatorCone E h d b)
    (firstShot : E a r) (secondShot : E b r) :
    Dominates E h c d ∨ Dominates E h d c := by sorry

theorem flat_escape_target_scc {E : V → V → Prop} {h x a d : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h)
    (inside : DominatorCone E h x a) (outside : ¬ DominatorCone E h x d) (edge : E a d) :
    DeletedSCC E x h d := by sorry

theorem cone_focus_unique {E : V → V → Prop} {h x e f : V}
    (first : ConeFocus E h x e) (second : ConeFocus E h x f) : e = f := by sorry

theorem flat_focus_header_iff {E : V → V → Prop} {h x : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h) :
    T1T2Collapse E x ↔ ∃ e, ConeFocus E h x e ∧ (e = h ∨ T1T2Collapse E e) := by sorry

theorem flat_focus_orbit_iff {E : V → V → Prop} {h x : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) :
    T1T2Collapse E x ↔ Reach (ConeFocus E h) x h := by sorry

def NoConeSingletonPredecessor (E : V → V → Prop) (cones : V → Prop) : Prop :=
  ∀ i, cones i → ∀ v, ¬ (E i v ∧ ∀ u, E u v → u = i)

theorem dag_cone_coverage_iff {E : V → V → Prop} {root : V} {cones : V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (acyclic : Acyclic E) :
    ConeAvoidCoverage E root cones ↔ Flow E root ∧ NoConeSingletonPredecessor E cones := by sorry

end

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

def predicateCandidates : List A → List (A → Prop)
  | [] => [fun _ => False]
  | a :: xs =>
      (predicateCandidates xs).map (fun P v => v = a ∨ P v) ++
      (predicateCandidates xs).map (fun P v => v ≠ a ∧ P v)

def computableSubtypeListing (source : FiniteListing A) (allowed : A → Prop)
    [DecidablePred allowed] : FiniteListing {a : A // allowed a} where
  elements := (source.elements.filter (fun a => decide (allowed a))).attach.map (fun a =>
    (⟨a.val, by
      have hit : decide (allowed a.val) = true := (List.mem_filter.mp a.property).2
      exact of_decide_eq_true hit⟩ : {a : A // allowed a}))
  nodup := by
    have filtered := source.nodup.filter (fun a => decide (allowed a))
    have attached : (source.elements.filter (fun a => decide (allowed a))).attach.Nodup := by
      have mapped : ((source.elements.filter (fun a => decide (allowed a))).attach.map Subtype.val).Nodup := by
        rw [List.attach_map_subtype_val]
        exact filtered
      exact List.Pairwise.of_map Subtype.val (fun first second different same =>
        different (congrArg Subtype.val same)) mapped
    apply List.Pairwise.map _ _ attached
    intro first second different same
    apply different
    exact Subtype.ext (congrArg (fun a : {a : A // allowed a} => a.val) same)
  complete a := by
    have member : a.val ∈ source.elements.filter (fun a => decide (allowed a)) :=
      List.mem_filter.mpr ⟨source.complete a.val, decide_eq_true a.property⟩
    exact List.mem_map.mpr ⟨⟨a.val, member⟩, List.mem_attach _ _, Subtype.ext rfl⟩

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

noncomputable def optionListing (listing : FiniteListing A) : FiniteListing (Option A) :=
  listingFromCover (none :: listing.elements.map some) (by
    intro value
    cases value with
    | none => exact List.mem_cons_self
    | some a => exact List.mem_cons.mpr (Or.inr
        (List.mem_map.mpr ⟨a, listing.complete a, rfl⟩)))

noncomputable def predicateListing (vertices : List A) (complete : ∀ a, a ∈ vertices) :
    FiniteListing (A → Prop) :=
  listingFromCover (predicateCandidates vertices)
    (fun P => predicateCandidates_complete vertices P (fun a _ => complete a))

theorem sum_map_single_weight [DecidableEq A] {labels : List A} (nodup : labels.Nodup)
    (a : A) (member : a ∈ labels) (weight : Nat) :
    (labels.map (fun b => if b = a then weight else 0)).sum = weight := by sorry

end

structure MarkedStrongState where
  carrier : Type u
  vertices : FiniteListing carrier
  relation : carrier → carrier → Prop
  header : carrier
  marks : carrier → Prop
  strong : Strong relation
  headerValid : T1T2Collapse relation header

def MarkedCleanHierarchyRegion (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (entry : state.carrier) : Prop :=
  HierarchyDescent state.relation (fun _ => True) state.header S entry ∧
    ¬ S state.header ∧ ∀ v, S v → ¬ state.marks v

def MaximalMarkedCleanHierarchyRegion (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (entry : state.carrier) : Prop :=
  MarkedCleanHierarchyRegion state S entry ∧
    ∀ T b, MarkedCleanHierarchyRegion state T b → (∀ v, S v → T v) → S = T


def canonicalCleanSameFiber (state : MarkedStrongState.{u}) (a b : state.carrier) : Prop :=
  a = b ∨ ∃ S e, MaximalMarkedCleanHierarchyRegion state S e ∧ S a ∧ S b

def CanonicalInflatablePosition (core : MarkedStrongState.{u}) (q : core.carrier) : Prop :=
  q ≠ core.header ∧ ¬ core.marks q ∧
    HierarchyDescent core.relation (fun _ => True) core.header (fun r => r = q) q

def CoreSelfcoreShape (core : MarkedStrongState.{u}) : Prop :=
  ∀ T b, HierarchyDescent core.relation (fun _ => True) core.header T b →
    ¬ T core.header → (∀ q, T q → ¬ core.marks q) → ∃ q, T = fun r => r = q

structure CanonicalCoreInflationFrame (core : MarkedStrongState.{u}) (V : Type v) where
  vertices : FiniteListing V
  label : V → core.carrier
  entry : core.carrier → V
  entry_in : ∀ q, label (entry q) = q
  noninflatable_singleton : ∀ q, ¬ CanonicalInflatablePosition core q →
    ∀ a, label a = q → a = entry q
  core_loopless : ∀ q, ¬ core.relation q q
  core_shape : CoreSelfcoreShape core

noncomputable def canonicalInflationOriginalState
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (graph : StrongRootedGraph V (frame.entry core.header)) : MarkedStrongState.{v} where
  carrier := V
  vertices := frame.vertices
  relation := graph.val
  header := frame.entry core.header
  marks a := core.marks (frame.label a)
  strong := graph.property.1
  headerValid := graph.property.2.2


def CanonicalCleanRegion (state : MarkedStrongState.{u}) :=
  {candidate : (state.carrier → Prop) × state.carrier //
    MaximalMarkedCleanHierarchyRegion state candidate.1 candidate.2}

def CanonicalCoreVisible (state : MarkedStrongState.{u}) (v : state.carrier) : Prop :=
  ∀ region : CanonicalCleanRegion state, region.val.1 v → v = region.val.2

def MarkedStrongState.AllMarksValid (state : MarkedStrongState.{u}) : Prop :=
  ∀ x, state.marks x → T1T2Collapse state.relation x

inductive ElectionMode where
  | some
  | every

def TowerPhysicalJointCore {C : Type u} (E : C → C → Prop) (header : C) (marks : C → Prop) : Prop :=
  (∀ a,marks a → T1T2Collapse E a) ∧
  (∀ T b,HierarchyDescent E (fun _ => True) header T b →
    ¬ T header → (∀ a,T a → ¬ marks a) → ∃ a,T=fun b => b=a)

structure MarkedTowerPhysicalLevelFrame (C : Type u) where
  quotient : Type u
  vertices : FiniteListing quotient
  root : quotient
  owner : C → quotient
  entry : quotient → C
  entryIn : ∀ q,owner (entry q)=q
  outer : StrongRootedGraph quotient root
  flat : Acyclic (deleteVertex outer.val root)
  singletonRoot : ∀ a,owner a=root → a=entry root

def MarkedTowerPhysicalCellFat {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (q : frame.quotient) : Prop :=
  ∃ a b,frame.owner a=q ∧ frame.owner b=q ∧ a≠b

def AlternatingSign (n : Nat) : Int := (-1 : Int) ^ n

abbrev ElectionT2PhysicalRootRetainedChoice (N : Type) :=
  Sigma (fun root : N => RootComplement root→Prop)


def sortedMassList (weights : List Nat) : List Nat :=
  weights.mergeSort (fun a b => decide (a ≤ b))

def electionT2EqSourceBlockPayloadLoop (rootPeriod : Nat) : List (Nat×List Nat)→List Nat→List Nat
  | [],payload => payload
  | node::rest,payload => electionT2EqSourceBlockPayloadLoop rootPeriod rest
      (payload++node.snd.map (fun gamma => (node.fst/rootPeriod)*gamma))


def electionT2EqSourceBlockReturnedOrbit (root : Nat×List Nat) (retained : List (Nat×List Nat)) : Nat×List Nat :=
  (root.fst,sortedMassList (electionT2EqSourceBlockPayloadLoop root.fst retained root.snd))


def electionAVBlockPhi (n : Nat) : Nat :=
  ((List.range n).map (fun index=>if Nat.gcd (index+1) n=1 then 1 else 0)).sum

def uniqueMassValues : List Nat → List Nat
  | [] => []
  | w :: weights => if w ∈ uniqueMassValues weights then uniqueMassValues weights else w :: uniqueMassValues weights

def sortedMassValues (weights : List Nat) : List Nat := sortedMassList (uniqueMassValues weights)

abbrev MassValueClass (weights : List Nat) := {w : Nat // w ∈ weights}

theorem mem_sorted_mass_values {w : Nat} (weights : List Nat) :
    w ∈ sortedMassValues weights ↔ w ∈ weights := by sorry

abbrev TwoRootTerminalGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // TwoRootTerminal E a b}

abbrev LevelBoundedDegreeShot (k : Nat) := Fin (k + 1) × Bool

abbrev LevelFiniteRefinedKey (k childBudget : Nat) :=
  LevelBoundedDegreeShot k × ((LevelBoundedDegreeShot k → Fin (childBudget + 1)) × Fin (k + 1))

def levelFiniteRefinedReturn {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) : Nat := key.2.2.val

inductive LevelSlotRootColor where
  | mark
  | child
  | filler

def levelSlotRootMarkFlag : LevelSlotRootColor → Bool
  | .mark => true
  | .child => false
  | .filler => false

def levelSlotRootChildFlag : LevelSlotRootColor → Bool
  | .mark => false
  | .child => true
  | .filler => false

structure LevelSlotSignature where
  size : Nat
  markCount : Nat
  childCount : Nat
  absorbed : Bool
  rootColor : LevelSlotRootColor

def bitValue : Bool → Nat
  | false => 0
  | true => 1

def levelSlotRecursiveChildBudget (signature : LevelSlotSignature) : Nat :=
  signature.childCount - bitValue (levelSlotRootChildFlag signature.rootColor)

abbrev LevelSlotRecursiveKey (signature : LevelSlotSignature) :=
  LevelFiniteRefinedKey (signature.size - 1) (levelSlotRecursiveChildBudget signature)

def levelSlotRecursiveMarkBudget (signature : LevelSlotSignature) : Nat :=
  signature.markCount - bitValue (levelSlotRootMarkFlag signature.rootColor)

abbrev LevelBoundedSlotSignature (k : Nat) :=
  {signature : LevelSlotSignature // signature.size ≤ k ∧ signature.markCount ≤ k ∧ signature.childCount ≤ k}

abbrev LevelSlotSignatureWord (k c : Nat) :=
  {word : Fin c → LevelBoundedSlotSignature k //
    ∀ i, 0 < (word i).val.size ∧
      (word i).val.markCount + (word i).val.childCount + bitValue (word i).val.absorbed ≤ (word i).val.size}

def levelSlotSignatureWordList {k c : Nat} (word : LevelSlotSignatureWord k c) : List LevelSlotSignature :=
  List.ofFn (fun i => (word.val i).val)

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

def levelSlotSignatureFiller (signature : LevelSlotSignature) : Nat :=
  signature.size - signature.markCount - signature.childCount - bitValue signature.absorbed

def Binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => Binomial n k + Binomial n (k + 1)

def levelOrderedSlotBudgetGuard (mu chi : Nat) (present : Bool)
    (markCounts childCounts : List Nat) (absorbed : List Bool) : Bool :=
  decide (markCounts.sum = mu) && decide (childCounts.sum = chi) &&
    decide ((absorbed.map bitValue).sum ≤ bitValue present)

def levelSlotSignatureBudgetGuard (mu chi : Nat) (present : Bool) (signatures : List LevelSlotSignature) : Bool :=
  levelOrderedSlotBudgetGuard mu chi present (signatures.map LevelSlotSignature.markCount)
    (signatures.map LevelSlotSignature.childCount) (signatures.map LevelSlotSignature.absorbed)

abbrev LevelAssemblyFinitePlainKey (cones frees : Nat) := Fin (cones + frees + 1) × Fin (frees + 1) × Bool

def levelAssemblyFinitePlainKeyValue {cones frees : Nat} (key : LevelAssemblyFinitePlainKey cones frees) : Nat × Nat × Bool :=
  (key.1.val, key.2.1.val, key.2.2)

structure LayerPlainRegimeSummary where
  previousTargets : Nat
  olderTargets : Nat
  previousReturn : Bool
  olderReturn : Bool
  direct : Nat
  returnDirect : Nat
  deriving DecidableEq

def layerPlainProductionShiftLookup (offset key : Nat × Nat × Bool)
    (lookup : (Nat × Nat × Bool) → Int) : Int :=
  if offset.fst ≤ key.fst ∧ offset.snd.fst ≤ key.snd.fst then
    let direct := key.fst - offset.fst
    let indegree := key.snd.fst - offset.snd.fst
    if offset.snd.snd then
      if key.snd.snd then lookup (direct, indegree, false) + lookup (direct, indegree, true) else 0
    else lookup (direct, indegree, key.snd.snd)
  else 0

inductive LayerConePickerKind where
  | plain
  | single
  | late
  deriving DecidableEq

abbrev LayerConePickerKey := Nat × Nat × Nat

def layerConePickerKeyAdd (first second : LayerConePickerKey) : LayerConePickerKey :=
  (first.fst + second.fst, first.snd.fst + second.snd.fst, first.snd.snd + second.snd.snd)

abbrev LayerFreshPacketCounts := Bool × Bool → Nat

def layerReturnPacketOlder (key : LayerConePickerKey) : Bool := decide (0 < key.fst + key.snd.fst)

def layerFreshPacketPinned (counts : LayerFreshPacketCounts) : Nat :=
  counts (true, false) + counts (true, true)

def layerReturnPacketPrevious (key : LayerConePickerKey) : Bool := decide (0 < key.fst)

def layerFreshPacketDirect (counts : LayerFreshPacketCounts) : Nat :=
  counts (false, true) + counts (true, true)

def layerFreshPacketPrevious (counts : LayerFreshPacketCounts) : Nat :=
  counts (false, false) + counts (false, true)

def layerFreshPacketOlder (counts : LayerFreshPacketCounts) : Nat :=
  counts (false, false) + counts (false, true) + counts (true, false) + counts (true, true)

def layerPlainPacketSummary (cone : LayerConePickerKey) (fresh : LayerFreshPacketCounts)
    (previousReturn olderReturn : Bool) (returnDirect : Nat) : LayerPlainRegimeSummary where
  previousTargets := cone.fst + layerFreshPacketPrevious fresh
  olderTargets := cone.fst + cone.snd.fst + layerFreshPacketOlder fresh
  previousReturn := previousReturn
  olderReturn := olderReturn
  direct := cone.snd.snd + layerFreshPacketDirect fresh + returnDirect
  returnDirect := returnDirect

def layerConePickerKindCount (kind : LayerConePickerKind) (kinds : List LayerConePickerKind) : Nat :=
  kinds.countP (fun other => decide (other = kind))

def numericSequentialMultinomial : Nat → List Nat → Nat
  | _, [] => 1
  | total, first :: rest =>
      Binomial total first * numericSequentialMultinomial (total - first) rest

def layerNumericPlainCellCoefficient (targets : Nat) (oldClass eligible : Bool) (cell : Bool × Bool) : Nat :=
  if cell.snd = true → eligible = true then
    (if oldClass then (if cell.fst then 2 ^ targets else 0)
      else (if cell.fst then 2 ^ targets - 1 else 1))
  else 0

def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n


def levelRecursiveArithmeticEntry (assemblyKey : Nat × Nat × Bool) : Nat × Bool :=
  (assemblyKey.1, assemblyKey.2.2)

def levelRecursiveArithmeticRootKey (contentKey : Nat × Bool) (ownEscape : Bool) : Nat × Bool :=
  (contentKey.1 - bitValue contentKey.2 + bitValue ownEscape, contentKey.2)

def levelFiniteRefinedEntry {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) : Nat × Bool :=
  (key.1.1.val, key.1.2)

def levelFiniteRefinedHistogram {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) (tag : Nat × Bool) : Nat :=
  if inside : tag.1 ≤ k then (key.2.1 (⟨tag.1, Nat.lt_succ_of_le inside⟩, tag.2)).val else 0

abbrev LevelChildDegreeWord (parentSize chi : Nat) := Fin chi → LevelBoundedDegreeShot parentSize

def levelFiniteFullChildHistogram {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi)
    (tag : LevelBoundedDegreeShot parentSize) : Nat :=
  if feasible : bitValue tag.2 ≤ tag.1.val then
    (key.2.1 (⟨tag.1.val - bitValue tag.2, by have bound := tag.1.isLt; omega⟩, tag.2)).val
  else 0

abbrev LevelNumericInputColor := Sum Bool (Option Bool)

def levelNumericInputPopulation (dimension markBudget childBudget : Nat) (returned : Bool) : LevelNumericInputColor → Nat
  | .inl false => 1
  | .inl true => bitValue returned
  | .inr none => dimension - markBudget - childBudget - bitValue returned
  | .inr (some false) => markBudget
  | .inr (some true) => childBudget

abbrev LevelNumericInputVertex (dimension markBudget childBudget : Nat) (returned : Bool) :=
  Sigma (fun color => Fin (levelNumericInputPopulation dimension markBudget childBudget returned color))

def LevelNumericInputChild {dimension markBudget childBudget : Nat} {returned : Bool}
    (vertex : LevelNumericInputVertex dimension markBudget childBudget returned) : Prop := vertex.fst = .inr (some true)

def LevelNumericInputMark {dimension markBudget childBudget : Nat} {returned : Bool}
    (vertex : LevelNumericInputVertex dimension markBudget childBudget returned) : Prop := vertex.fst = .inr (some false)

def levelNumericInputEntry (dimension markBudget childBudget : Nat) (returned : Bool) :
    LevelNumericInputVertex dimension markBudget childBudget returned := ⟨.inl false, ⟨0, Nat.zero_lt_succ 0⟩⟩

def levelNumericChildVertex (parentSize mu chi : Nat) (parentReturn : Bool) (child : Fin chi) :
    LevelNumericInputVertex parentSize mu chi parentReturn := ⟨.inr (some true), child⟩

inductive LayerIncomingRegime where
  | first
  | unconstrained (direct : Bool)
  | pinned (direct : Bool)
  | singleton
  deriving DecidableEq

def layerIncomingRegimeSign : LayerIncomingRegime → Int
  | .first => 1
  | .unconstrained _ => 1
  | .pinned _ => -1
  | .singleton => -1

abbrev MarkedTowerNumericChildRow := Nat × Nat × Bool

structure MarkedTowerNumericReturnedProfileLoop (plain marks : Nat) where
  sing : Nat
  sigma : Nat
  children : List MarkedTowerNumericChildRow
  plainTotal : sing+1+(children.map (fun row => row.1-row.2.1)).sum=plain
  markTotal : sigma+(children.map (fun row => row.2.1)).sum=marks
  guards : ∀ row ∈ children,2≤row.1 ∧ bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1

abbrev MarkedTowerNumericRootProfileLoop (plain marks : Nat) :=
  MarkedTowerNumericReturnedProfileLoop (plain+1) marks

def markedTowerNumericRootOrderedAllocationFactor {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) : Nat :=
  Binomial plain loop.sing *
    numericSequentialMultinomial (plain-loop.sing) (loop.children.map (fun row => row.1-row.2.1)) *
    (Binomial marks loop.sigma *
      numericSequentialMultinomial (marks-loop.sigma) (loop.children.map (fun row => row.2.1)))

def MarkedTowerReturnedArithmeticLoopCandidateValid (plain marks : Nat)
    (candidate : Nat×Nat×List MarkedTowerNumericChildRow) : Prop :=
  candidate.1+1+(candidate.2.2.map (fun row => row.1-row.2.1)).sum=plain ∧
  candidate.2.1+(candidate.2.2.map (fun row => row.2.1)).sum=marks ∧
  ∀ row ∈ candidate.2.2,2≤row.1 ∧ bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1

def markedTowerReturnedArithmeticLoopFromRaw {plain marks : Nat}
    (code : {candidate : Nat×Nat×List MarkedTowerNumericChildRow //
      MarkedTowerReturnedArithmeticLoopCandidateValid plain marks candidate}) :
    MarkedTowerNumericReturnedProfileLoop plain marks :=
  ⟨code.val.1,code.val.2.1,code.val.2.2,code.property.1,code.property.2.1,code.property.2.2⟩

abbrev MarkedTowerNumericWTable := ∀ _size _marks : Nat,Bool → (depth : Nat) → (Fin depth → Nat) → Nat

def markedTowerNumericWParentLabelFactor (size marks : Nat) (entryMarked : Bool) (sigma sing : Nat) : Nat :=
  Binomial (size-marks) (sing+bitValue (!entryMarked))*
    Binomial (marks-bitValue entryMarked) sigma*(if entryMarked then 1 else sing+1)

def markedTowerOrderedNumericParentSize {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) : Nat :=
  loop.sing+loop.sigma+loop.children.length+1

abbrev MarkedTowerOrderedNumericFullKey {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :=
  LevelChildDegreeWord (markedTowerOrderedNumericParentSize loop) loop.children.length ×
    Fin (markedTowerOrderedNumericParentSize loop+1)

def markedTowerOrderedNumericFullKeySourceInputs {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (key : MarkedTowerOrderedNumericFullKey loop)
    (i : Fin loop.children.length) : Nat×Bool :=
  ((key.1 i).1.val-bitValue (key.1 i).2,(key.1 i).2)


def levelChildDegreeWordShots {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi) : Nat :=
  ((finListing chi).elements.map (fun child => bitValue (word child).2)).sum

def markedTowerNumericReturnedProfileRow {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (i : Fin loop.children.length) :
    MarkedTowerNumericChildRow := loop.children[i.val]'i.isLt

abbrev MarkedTowerOrderedNumericChildFullSignatures {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat) :=
  ∀ i : Fin loop.children.length,Fin (depth+1) → Fin ((markedTowerNumericReturnedProfileRow loop i).1+2)

def markedTowerNumericChildRemainingPoolProduct {I : Type}
    (rows : List I) (free marks : Nat) (profile : I → MarkedTowerNumericChildRow) (weight : I → Int) : Int :=
  match rows with
  | [] => 1
  | i::rest =>
    ((Binomial free ((profile i).1-(profile i).2.1)*Binomial marks (profile i).2.1 : Nat) : Int)*weight i*
      markedTowerNumericChildRemainingPoolProduct rest
        (free-((profile i).1-(profile i).2.1)) (marks-(profile i).2.1) profile weight

def IntPrefixSum (n : Nat) (weight : Nat → Int) : Int :=
  ((finListing n).elements.map (fun i => weight i.val)).sum

def standaloneSelfcoreLift (t a b : Nat) : Int :=
  IntPrefixSum (t + 1) (fun v =>
    AlternatingSign (t - v) * (Binomial t v : Int) * ((2 ^ (v * a) : Nat) : Int) *
      (((2 ^ v - 1) ^ b : Nat) : Int))

def markedTowerFullExitSignaturePrefix (depth : Nat) (signature : Fin (depth+1) → Nat) : Nat :=
  ((finListing depth).elements.map (fun i => signature i.castSucc)).sum

def markedTowerReturnedPointedCellMarks {C : Type} (entry : C) (marks : C → Prop) : Option C → Prop
  | none => False
  | some a => marks a ∧ a≠entry

structure NumericCycleProfile where
  bound : Nat
  multiplicity : Nat → Nat
  zero : multiplicity 0 = 0
  outside : ∀ length, bound < length → multiplicity length = 0

abbrev NumericCycleProfileIndex (profile : NumericCycleProfile) :=
  Sigma (fun length : Fin (profile.bound + 1) => Fin (profile.multiplicity length.val))

def numericCycleProfileIndexLength (profile : NumericCycleProfile) : NumericCycleProfileIndex profile → Nat :=
  fun index => index.fst.val

def standaloneUnlabeledWordProfile (word : List Nat)
    (positive : ∀ length, length ∈ word → 0 < length) : NumericCycleProfile where
  bound := word.sum
  multiplicity := word.count
  zero := List.count_eq_zero_of_not_mem (fun present => Nat.lt_irrefl 0 (positive 0 present))
  outside _length beyond := List.count_eq_zero_of_not_mem
    (fun present => Nat.not_le_of_gt beyond (nat_member_le_list_sum present))

theorem numeric_cycle_profile_index_positive (profile : NumericCycleProfile) (index : NumericCycleProfileIndex profile) :
    0 < numericCycleProfileIndexLength profile index := by sorry

def numericCycleCentralizerFactor (profile : NumericCycleProfile) : Nat :=
  ((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val))).prod *
  ((List.finRange (profile.bound + 1)).map
    (fun length => length.val ^ profile.multiplicity length.val)).prod

def numericCycleProfileWeight (profile : NumericCycleProfile) : Nat :=
  ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum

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

def removeOrbitInventory (inventory : Nat → Nat) (length : Nat) : Nat → Nat :=
  fun i => if length = i then inventory i - 1 else inventory i

def numericCycleProfileRemoveUnit (profile : NumericCycleProfile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := removeOrbitInventory profile.multiplicity 1
  zero := by simp [removeOrbitInventory, profile.zero]
  outside length above := by
    have zero := profile.outside length above
    simp [removeOrbitInventory, zero]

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

def NatPrefixSum (n : Nat) (weight : Nat → Nat) : Nat :=
  ((finListing n).elements.map (fun i => weight i.val)).sum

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

def singletonOrbitInventory (length : Nat) : Nat → Nat := fun i => if length = i then 1 else 0

def nonemptySourceSign (k : Nat) : Int := if k = 0 then 0 else AlternatingSign (k + 1)

def standaloneUnlabeledDivisibleWord (period : Nat) (word : List Nat) : List Nat :=
  word.filter (fun length => decide (length % period = 0))

def standaloneUnlabeledCounterSubsets : List (Nat × Nat) → List (List Nat)
  | [] => [[]]
  | (length, available) :: rows =>
      (standaloneUnlabeledCounterSubsets rows).flatMap (fun rest =>
        (List.finRange (available + 1)).map (fun selected =>
          List.replicate selected.val length ++ rest))

def massCounterRows (weights : List Nat) : List (Nat × Nat) :=
  (sortedMassValues weights).map (fun w => (w, weights.count w))

def standaloneUnlabeledMsSubs (word : List Nat) : List (List Nat) :=
  (standaloneUnlabeledCounterSubsets (massCounterRows word)).map sortedMassList

def standaloneUnlabeledGamma (period largest : Nat) (selected : List Nat) : List Nat :=
  sortedMassList (largest / period :: selected.map (fun length => length / period))

def unrestrictedCycleCross (left right : List Nat) : Nat :=
  (left.map (fun a => (right.map (fun b => Nat.gcd a b)).sum)).sum

def arithmeticCycleClassWeight (profile : NumericCycleProfile) : Nat :=
  Factorial (numericCycleProfileWeight profile) / numericCycleCentralizerFactor profile

structure MarkedPeelBlock (state : MarkedStrongState.{u}) where
  region : state.carrier → Prop
  entry : {v // region v}
  outsideHeader : ¬ region state.header
  commonEntry : ∀ a d, ¬ region a → region d → state.relation a d → d = entry.val
  strong : ∀ a d, region a → region d → Reach (inside state.relation region) a d
  escape : ∀ a d, region a → ¬ region d → state.relation a d →
    ∀ xs, Path state.relation d xs entry.val → state.header ∈ xs ++ [entry.val]

def MarkedLevelVertex (state : MarkedStrongState.{u}) := Component (deleteVertex state.relation state.header)

def markedLevelLabel (state : MarkedStrongState.{u}) : state.carrier → MarkedLevelVertex state :=
  componentOf (deleteVertex state.relation state.header)

theorem marked_level_entry_exists (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) :
    ∃ b, markedLevelLabel state b = q ∧
      (∀ a d, ¬ (markedLevelLabel state a = q) → markedLevelLabel state d = q →
        state.relation a d → d = b) ∧
      HUreducible (inside state.relation (fun a => markedLevelLabel state a = q)) b := by sorry

noncomputable def markedLevelEntry (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : state.carrier :=
  Classical.choose (marked_level_entry_exists state q)

theorem marked_level_child_region (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) :
    (fun a => markedLevelLabel state a = q) =
      DeletedSCC state.relation state.header (markedLevelEntry state q) := by sorry

theorem marked_peel_return_strong (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state) :
    Strong (returnRelation state.relation block.region block.entry) := by sorry

noncomputable def MarkedPeelBlock.returnState (state : MarkedStrongState.{u})
    (block : MarkedPeelBlock state) : MarkedStrongState.{u} where
  carrier := Option {v // block.region v}
  vertices := optionListing (subtypeListing state.vertices block.region)
  relation := returnRelation state.relation block.region block.entry
  header := some block.entry
  marks := fun q => match q with
    | none => False
    | some x => state.marks x.val ∧ x ≠ block.entry
  strong := marked_peel_return_strong state block
  headerValid := (return_base_reducible state.vertices.elements state.vertices.complete
    block.commonEntry state.strong block.strong block.outsideHeader state.headerValid).1

def MarkedLevelFatChild (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : Prop :=
  (∃ a b, markedLevelLabel state a = q ∧ markedLevelLabel state b = q ∧ a ≠ b) ∧
    ∃ x, state.marks x ∧ markedLevelLabel state x = q

def MarkedLevelRoots (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : Prop :=
  ∃ x, state.marks x ∧ markedLevelLabel state x = q

structure MarkedReturnContext (state : MarkedStrongState.{u}) where
  fresh : state.carrier
  different : fresh ≠ state.header
  unmarked : ¬ state.marks fresh
  deletedSink : ∀ q, ¬ deleteVertex state.relation state.header fresh q

def electionT2PermutationWordSign {V : Type} [DecidableEq V] : List V→List V→Int
  | _,[] => 1
  | columns,column::rest => (-1)^(columns.idxOf column)*electionT2PermutationWordSign (columns.erase column) rest

abbrev ElectionT2EqOrbitWord := List (Nat × List Nat)

def electionT2EqInitial (word : List Nat) : ElectionT2EqOrbitWord :=
  (sortedMassList word).map (fun length => (length,[1]))

abbrev LayerRefinedProductionClasses := List ((Nat × Bool) × Nat)

def layerRefinedProductionPreviousClasses (previous : Nat) : LayerRefinedProductionClasses :=
  if previous = 0 then [] else [((0, false), previous)]

def layerRefinedProductionClassHistogram (classes : LayerRefinedProductionClasses)
    (output : Nat × Bool) : Nat :=
  (classes.map (fun entry => if entry.fst = output then entry.snd else 0)).sum

def layerRefinedProductionEscapeSplit (degree total : Nat) (shot : Bool) (picked : Nat) :
    LayerRefinedProductionClasses :=
  [((degree, shot), total - picked), ((degree + 1, shot), picked)]

def layerRefinedProductionEscapeForced (total : Nat) (shot : Bool) :
    LayerRefinedProductionClasses := [((1, shot), total)]


def layerRefinedProductionClassWeightedTotal (classes : LayerRefinedProductionClasses)
    (weight : Nat × Bool → Nat) : Nat :=
  (classes.map (fun entry => entry.snd * weight entry.fst)).sum


def layerRefinedProductionPlainCounts (classes : LayerRefinedProductionClasses)
    (positive : Bool) : Nat :=
  layerRefinedProductionClassWeightedTotal classes
    (fun tag => if (tag.fst != 0) = positive then 1 else 0)

abbrev LayerRefinedProductionClassKey := List ((Nat × Bool) × Nat) × Nat


def layerRefinedProductionDropZeroClasses (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClasses :=
  classes.filter (fun entry => entry.snd != 0)

def boolListing : FiniteListing Bool where
  elements := [false, true]
  nodup := by simp
  complete := by intro b; cases b <;> simp

abbrev LayerEscapeClass (cap : Nat) := Fin (cap + 1) × Bool

def layerEscapeTagBefore {cap : Nat} (tag : LayerEscapeClass cap) : Nat × Bool := (tag.fst.val, tag.snd)

abbrev LayerRefinedProductionDegreeCell (targets : Nat) (oldShot eligible : Bool) :=
  {cell : Fin (targets + 1) × Bool //
    cell.snd = true → oldShot = false ∧ eligible = true}


def layerRefinedProductionDegreeCellWeight {targets : Nat} {oldShot eligible : Bool}
    (cell : LayerRefinedProductionDegreeCell targets oldShot eligible) : Nat :=
  Binomial targets cell.val.fst.val

def layerRefinedProductionDegreeCellClass (oldDegree : Nat) (oldShot : Bool)
    {targets : Nat} {eligible : Bool}
    (cell : LayerRefinedProductionDegreeCell targets oldShot eligible) : Nat × Bool :=
  (oldDegree + cell.val.fst.val, oldShot || cell.val.snd)

def layerRefinedProductionJoinClassKeys
    (first second : LayerRefinedProductionClassKey) : LayerRefinedProductionClassKey :=
  (first.fst ++ second.fst, first.snd + second.snd)

def LayerRefinedProductionClassesBounded (classes : LayerRefinedProductionClasses) (cap : Nat) : Prop :=
  ∀ entry, entry ∈ classes → entry.fst.fst ≤ cap

def LayerRefinedProductionClassesPositive (classes : LayerRefinedProductionClasses) : Prop :=
  ∀ entry, entry ∈ classes → 0 < entry.snd

def LayerRefinedProductionClassesUnique (classes : LayerRefinedProductionClasses) : Prop :=
  classes.Pairwise (fun first second => first.fst ≠ second.fst)

def LayerRefinedProductionClassReturnSupport (classes : LayerRefinedProductionClasses)
    (returnStatus : Nat) : Prop :=
  ∀ entry, entry ∈ classes → 0 < entry.snd → entry.fst.snd = true → returnStatus = 2

inductive LabeledTableAddress where
  | binomial : Nat → Nat → LabeledTableAddress
  | dyadic : Nat → LabeledTableAddress
  | strong : Nat → LabeledTableAddress
  | blocks : Nat → Nat → LabeledTableAddress
  | acyclic : Nat → Nat → LabeledTableAddress
  | reachable : Nat → Nat → Nat → LabeledTableAddress
  | marked : Nat → Nat → Nat → LabeledTableAddress
  | markedReachable : Nat → Nat → Nat → Nat → LabeledTableAddress
  | source : Nat → LabeledTableAddress
  | rooted : Nat → LabeledTableAddress
  deriving DecidableEq

inductive CachedIntExpr (Address : Type u) where
  | literal : Int → CachedIntExpr Address
  | read : Address → CachedIntExpr Address
  | add : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address
  | sub : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address
  | mul : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address

def CachedIntExpr.eval {Address : Type u} (values : Address → Int) : CachedIntExpr Address → Int
  | .literal value => value
  | .read address => values address
  | .add first second => first.eval values + second.eval values
  | .sub first second => first.eval values - second.eval values
  | .mul first second => first.eval values * second.eval values

def CachedIntExpr.operations {Address : Type u} : CachedIntExpr Address → Nat
  | .literal _ => 0
  | .read _ => 0
  | .add first second => first.operations + second.operations + 1
  | .sub first second => first.operations + second.operations + 1
  | .mul first second => first.operations + second.operations + 1

abbrev RationalSeries := Nat → Rat

inductive K4Label where
  | zero | one | two | three
  deriving DecidableEq


def electionOriginalNetworkClosureTag (signature : Bool × Bool × Bool) : Nat :=
  (if signature.1=true then 2 else 0)+(if signature.2.1=true then 4 else 0)+(if signature.2.2=true then 8 else 0)

abbrev ElectionRationalCycleTable := List (List Nat × Rat)

def electionRationalCycleObservation (table : ElectionRationalCycleTable)
    (observe : List Nat → Rat) : Rat :=
  (table.map (fun entry => entry.snd*observe entry.fst)).sum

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

theorem election_mso_series_ENTIRE_three_boundary_cases (pole : Fin 3) : pole=0 ∨ pole=1 ∨ pole=2 := by sorry

theorem election_mso_series_ENTIRE_two_pole_cases (pole : Fin 2) : pole=0 ∨ pole=1 := by sorry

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

theorem sorted_mass_values_nodup (weights : List Nat) : (sortedMassValues weights).Nodup := by sorry

theorem marked_maximal_clean_regions_eq_or_disjoint (state : MarkedStrongState.{u})
    (S T : state.carrier → Prop) (e f : state.carrier)
    (first : MaximalMarkedCleanHierarchyRegion state S e)
    (second : MaximalMarkedCleanHierarchyRegion state T f) :
    S = T ∨ ∀ v, S v → T v → False := by sorry

def canonicalCleanSetoid (state : MarkedStrongState.{u}) : Setoid state.carrier where
  r := canonicalCleanSameFiber state
  iseqv := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · intro a b same
      rcases same with eq | ⟨S, e, maximal, ha, hb⟩
      · exact Or.inl eq.symm
      · exact Or.inr ⟨S, e, maximal, hb, ha⟩
    · intro a b c first second
      rcases first with eq | ⟨S, e, maximal, ha, hb⟩
      · exact eq ▸ second
      · rcases second with eq | ⟨T, f, other, htb, hc⟩
        · exact eq ▸ Or.inr ⟨S, e, maximal, ha, hb⟩
        · have same : S = T := by
            rcases marked_maximal_clean_regions_eq_or_disjoint state S T e f maximal other
              with eq | disjoint
            · exact eq
            · exact False.elim (disjoint b hb htb)
          exact Or.inr ⟨S, e, maximal, ha, same ▸ hc⟩

def CanonicalMarkedCoreVertex (state : MarkedStrongState.{u}) :=
  Quotient (canonicalCleanSetoid state)

def canonicalMarkedCoreVertex (state : MarkedStrongState.{u}) (v : state.carrier) :
    CanonicalMarkedCoreVertex state := Quotient.mk (canonicalCleanSetoid state) v

theorem marked_level_entry_spec (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) :
    markedLevelLabel state (markedLevelEntry state q) = q ∧
      (∀ a d, ¬ (markedLevelLabel state a = q) → markedLevelLabel state d = q →
        state.relation a d → d = markedLevelEntry state q) ∧
      HUreducible (inside state.relation (fun a => markedLevelLabel state a = q)) (markedLevelEntry state q) := by sorry

theorem marked_level_child_entry_different (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) : markedLevelEntry state q ≠ state.header := by sorry

theorem unitPoolNumericProfile._proof_2 (length : Nat) (beyond : 1 < length) :
    singletonOrbitInventory 1 length = 0 := by sorry

theorem unitPoolNumericProfile._proof_3 :
    singletonOrbitInventory 1 0 = singletonOrbitInventory 1 0 := by sorry

def unitPoolNumericProfile : NumericCycleProfile where
  bound := 1
  multiplicity := singletonOrbitInventory 1
  zero := unitPoolNumericProfile._proof_3
  outside := unitPoolNumericProfile._proof_2

abbrev numericFixedRootProfile := unitPoolNumericProfile

def numericRootPoolProfile (selected : NumericCycleProfile) : NumericCycleProfile :=
  numericCycleProfileSum numericFixedRootProfile selected

section
variable {V : Type u} {Q : Type v}
def quotientRelation (E : V → V → Prop) (f : V → Q) (a b : Q) : Prop :=
  a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ E x y

abbrev SelfcoreTowerCell (label : V → Q) (q : Q) := {a : V // label a=q}

def StrongFibers (E : V → V → Prop) (f : V → Q) : Prop :=
  ∀ a b, f a = f b → Reach (inside E (fun w => f w = f a)) a b

structure StrongEntryPartition (E : V → V → Prop) (label : V → Q) (entry : Q → V) : Prop where
  entryIn : ∀ q, label (entry q) = q
  fibers : StrongFibers E label
  localHU : ∀ q, HUreducible (inside E (fun a => label a = q)) (entry q)
  commonEntry : ∀ a b, E a b → label a ≠ label b → b = entry (label b)

end

def CanonicalInflationFiber
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) :=
  {graph : StrongRootedGraph V (frame.entry core.header) //
    (∀ a b, canonicalCleanSameFiber (canonicalInflationOriginalState frame graph) a b ↔
      frame.label a = frame.label b) ∧
    quotientRelation graph.val frame.label = core.relation ∧
    ∀ q, CanonicalCoreVisible (canonicalInflationOriginalState frame graph) (frame.entry q)}

def canonicalMarkedCoreRelation (state : MarkedStrongState.{u}) :=
  quotientRelation state.relation (canonicalMarkedCoreVertex state)

theorem canonical_marked_core_header_valid (state : MarkedStrongState.{u}) :
    T1T2Collapse (canonicalMarkedCoreRelation state)
      (canonicalMarkedCoreVertex state state.header) := by sorry

theorem canonical_marked_core_strong (state : MarkedStrongState.{u}) :
    Strong (canonicalMarkedCoreRelation state) := by sorry

noncomputable def canonicalMarkedCleanCore (state : MarkedStrongState.{u}) :
    MarkedStrongState.{u} where
  carrier := CanonicalMarkedCoreVertex state
  vertices := quotientListing state.vertices (canonicalCleanSetoid state)
  relation := canonicalMarkedCoreRelation state
  header := canonicalMarkedCoreVertex state state.header
  marks := fun q => ∃ v, state.marks v ∧ canonicalMarkedCoreVertex state v = q
  strong := canonical_marked_core_strong state
  headerValid := canonical_marked_core_header_valid state

def markedLevelRelation (state : MarkedStrongState.{u}) := quotientRelation state.relation (markedLevelLabel state)

theorem marked_level_partition (state : MarkedStrongState.{u}) :
    StrongEntryPartition state.relation (markedLevelLabel state) (markedLevelEntry state) := by sorry

noncomputable def markedLevelChildBlock (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) : MarkedPeelBlock state := by
  have region := marked_level_child_region state q different
  have entry := (marked_level_entry_spec state q).2.1
  have sccEntry : ∀ a d, ¬ DeletedSCC state.relation state.header (markedLevelEntry state q) a →
      DeletedSCC state.relation state.header (markedLevelEntry state q) d → state.relation a d →
      d = markedLevelEntry state q := by rw [← region]; exact entry
  refine ⟨(fun a => markedLevelLabel state a = q),
    ⟨markedLevelEntry state q, (marked_level_entry_spec state q).1⟩,
    (fun member => different member.symm), entry, ?_, ?_⟩
  · intro a b ha hb
    have path := (marked_level_partition state).fibers a b (ha.trans hb.symm)
    rw [ha] at path
    exact path
  · intro a d ha hd edge xs path
    have aIn := (Iff.of_eq (congrFun region a)).mp ha
    have dOut : ¬ DeletedSCC state.relation state.header (markedLevelEntry state q) d :=
      fun member => hd ((Iff.of_eq (congrFun region d)).mpr member)
    exact (top_block_escape sccEntry
      ⟨marked_level_child_entry_different state q different, sameSCC_refl _ _⟩ aIn dOut edge path).2

inductive MarkedLevelTreeConditions : MarkedStrongState.{u} → Prop where
  | node (state : MarkedStrongState.{u})
      (level : ∀ q, MarkedLevelRoots state q → T1T2Collapse (markedLevelRelation state) q)
      (children : ∀ q, ∀ different : q ≠ markedLevelLabel state state.header,
        MarkedLevelFatChild state q →
          MarkedLevelTreeConditions ((markedLevelChildBlock state q different).returnState state)) :
      MarkedLevelTreeConditions state

section
variable {V : Type u}
def PortalTargetSet (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) :=
  {targeted : V → Prop // (∀ v, portals v → targeted v) ∧
    selectionSize (subtypeListing vertices up).elements (fun v => targeted v.val) = inside ∧
    selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements (fun v => targeted v.val) = outside}

def ElectionModeValid (mode : ElectionMode) (E : V → V → Prop) : Prop :=
  match mode with
  | .some => SomeElectionReducible E
  | .every => EveryElectionReducible E

noncomputable def partitionBlockListing (vertices : FiniteListing V) (partition : Setoid V)
    (block : Quotient partition) : FiniteListing (PartitionBlock partition block) :=
  subtypeListing vertices _

noncomputable def ordinaryTwoMarkListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (OrdinaryTwoMark a b) := subtypeListing vertices _

noncomputable def levelActualNonReturnDegree (listing : FiniteListing V) (E : V → V → Prop)
    (ret : Option V) (a : V) : Nat :=
  selectionSize listing.elements (fun b => ret ≠ some b ∧ E a b)

noncomputable def levelActualChildKeyHistogram (listing : FiniteListing V) (E : V → V → Prop)
    (ret : Option V) (children : V → Prop) (tag : Nat × Bool) : Nat :=
  selectionSize listing.elements (fun v => children v ∧
    (levelActualNonReturnDegree listing E ret v, levelActualReturnShot E ret v) = tag)

noncomputable def graphInDegree (vertices : FiniteListing V) (E : V → V → Prop) (r : V) : Nat :=
  selectionSize vertices.elements (fun a => E a r)

noncomputable def levelActualReturnInDegree (listing : FiniteListing V) (E : V → V → Prop) (ret : Option V) : Nat :=
  match ret with
  | none => 0
  | some r => graphInDegree listing E r

def ElectionGraph (mode : ElectionMode) (V : Type u) :=
  {E : V → V → Prop // Loopless E ∧ ElectionModeValid mode E}

structure K4MinorModel (H : V → V → Prop) where
  branch : K4Label → V → Prop
  nonempty : ∀ i, ∃ v, branch i v
  connected : ∀ i a b, branch i a → branch i b → Reach (inside H (branch i)) a b
  disjoint : ∀ i j, i ≠ j → ∀ v, branch i v → branch j v → False
  adjacent : ∀ i j, i ≠ j → ∃ a b, branch i a ∧ branch j b ∧ H a b

def NoK4Minor (H : V → V → Prop) : Prop := ¬ Nonempty (K4MinorModel H)

def rootSkeleton (E : V → V → Prop) (h : V) :=
  quotientRelation E (componentOf (deleteVertex E h))

def blockRelation (E : V → V → Prop) (S : V → Prop) :=
  quotientRelation E (blockVertex S)

end

section
variable {V : Type u} {W : Type w}
structure LabelIso (V : Type u) (W : Type w) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w

def transportedFocus (iso : LabelIso V W) (forest : RootedFocusForest V) (w : W) : Option W :=
  Option.map iso.forward (forest.val (iso.backward w))

def LabelIso.product (first : LabelIso V V) (second : LabelIso W W) : LabelIso (V × W) (V × W) where
  forward := fun v => (first.forward v.fst, second.forward v.snd)
  backward := fun v => (first.backward v.fst, second.backward v.snd)
  left_inverse := fun v => Prod.ext (first.left_inverse v.fst) (second.left_inverse v.snd)
  right_inverse := fun v => Prod.ext (first.right_inverse v.fst) (second.right_inverse v.snd)

structure GraphIso (E : V → V → Prop) (F : W → W → Prop) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w
  edge_iff : ∀ a b, E a b ↔ F (forward a) (forward b)

def transportedRelation (iso : LabelIso V W) (E : V → V → Prop) (a b : W) : Prop :=
  E (iso.backward a) (iso.backward b)

def protectedOptionLabels (iso : LabelIso V W) : LabelIso (Option V) (Option W) where
  forward := Option.map iso.forward
  backward := Option.map iso.backward
  left_inverse v := by cases v with
    | none => rfl
    | some v => exact congrArg some (iso.left_inverse v)
  right_inverse v := by cases v with
    | none => rfl
    | some v => exact congrArg some (iso.right_inverse v)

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

theorem transported_focus_some_iff (iso : LabelIso V W) (forest : RootedFocusForest V) (a b : W) :
    transportedFocus iso forest a = some b ↔ ForestArc forest (iso.backward a) (iso.backward b) := by sorry

theorem reach_map {E : V → V → Prop} {F : W → W → Prop}
    (f : V → W) (edgeMap : ∀ a b, E a b → F (f a) (f b))
    {a b : V} (path : Reach E a b) : Reach F (f a) (f b) := by sorry

def transportForest (iso : LabelIso V W) (forest : RootedFocusForest V) : RootedFocusForest W :=
  ⟨transportedFocus iso forest, by
    intro a b edge back
    exact forest.property _ _ ((transported_focus_some_iff iso forest a b).mp edge)
      (reach_map iso.backward (fun x y e => (transported_focus_some_iff iso forest x y).mp e) back)⟩

def FocusShapeWithTags (shape : RootedFocusForest V) (targetTag : W → Bool × Bool)
    (forest : RootedFocusForest W) : Prop :=
  (∃ labels : LabelIso V W, transportForest labels shape = forest) ∧
    ∀ w, focusChartTag forest w = targetTag w

abbrev FocusMarkedShapeFamily (shape : RootedFocusForest V) (targetTag : W → Bool × Bool) :=
  {forest : RootedFocusForest W // FocusShapeWithTags shape targetTag forest}

def LabelIso.symm (iso : LabelIso V W) : LabelIso W V where
  forward := iso.backward
  backward := iso.forward
  left_inverse := iso.right_inverse
  right_inverse := iso.left_inverse

end

section
variable {C : Type u}
structure LevelAssemblyOrbitKey (C : Type u) where
  up : C → Prop
  directSize : Nat
  returnIndegree : Nat
  returnDirect : Bool

def MarkedTowerFiniteEntryOwner (C : Type u) :=
  {owner : C → C // ∀ a,owner (owner a)=owner a}

abbrev MarkedTowerFiniteEntrySlot (owner : MarkedTowerFiniteEntryOwner C) :=
  {a : C // owner.val a=a}

abbrev MarkedTowerFiniteEntryLevel (C : Type u) :=
  Sigma (fun owner : MarkedTowerFiniteEntryOwner C =>
    Sigma (fun root : MarkedTowerFiniteEntrySlot owner =>
      {outer : StrongRootedGraph (MarkedTowerFiniteEntrySlot owner) root //
        Acyclic (deleteVertex outer.val root) ∧ ∀ a,owner.val a=root.val → a=root.val}))

noncomputable def markedTowerFiniteEntryLevelFrame (vertices : FiniteListing C)
    (level : MarkedTowerFiniteEntryLevel C) : MarkedTowerPhysicalLevelFrame C where
  quotient := MarkedTowerFiniteEntrySlot level.fst
  vertices := subtypeListing vertices (fun a => level.fst.val a=a)
  root := level.snd.fst
  owner a := ⟨level.fst.val a,level.fst.property a⟩
  entry a := a.val
  entryIn a := Subtype.ext a.property
  outer := level.snd.snd.val
  flat := level.snd.snd.property.1
  singletonRoot a same := level.snd.snd.property.2 a (congrArg Subtype.val same)

structure LayerPlainProductionCacheData (C : Type u) where
  previousCones : C → Bool
  olderCones : C → Bool
  previousPhysical : Nat
  olderPhysical : Bool → Nat
  unplacedPhysical : Nat
  returnStatus : Nat

def layerPlainProductionRootCache (C : Type u) (physical : Nat) (returnPresent : Bool) :
    LayerPlainProductionCacheData C where
  previousCones := fun _ => false
  olderCones := fun _ => false
  previousPhysical := 0
  olderPhysical := fun _ => 0
  unplacedPhysical := physical
  returnStatus := if returnPresent then 1 else 0

abbrev LayerPlainProductionRawRecord (cache : LayerPlainProductionCacheData C) :=
  ((C → Bool) × Bool) × Fin (cache.unplacedPhysical + 1)


def layerPlainProductionSelectionCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : Bool :=
  (cones.elements.all (fun c => decide (chosen c = true →
    cache.previousCones c = false ∧ cache.olderCones c = false))) &&
  ((cones.elements.all (fun a => cones.elements.all (fun c =>
    decide (focus a = some c → chosen c = true →
      cache.previousCones a = true ∨ cache.olderCones a = true)))) &&
  (decide (pickedReturn = true → cache.returnStatus = 1) &&
  (decide (fresh ≤ cache.unplacedPhysical) &&
    (cones.elements.any chosen || (pickedReturn || decide (0 < fresh))))))

def layerPlainProductionRecordCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) : Bool :=
  layerPlainProductionSelectionCheck cones focus cache record.fst.fst record.snd.val record.fst.snd

abbrev LayerPlainProductionRecord [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :=
  {record : LayerPlainProductionRawRecord cache // layerPlainProductionRecordCheck cones focus cache record = true}


def layerPlainProductionCacheFirstCheck (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Bool :=
  cones.elements.all (fun c => decide (cache.previousCones c = false ∧ cache.olderCones c = false)) &&
    decide (cache.previousPhysical = 0 ∧ cache.olderPhysical false = 0 ∧
      cache.olderPhysical true = 0 ∧ cache.returnStatus ≠ 2)

def layerPlainProductionForcedPreviousCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (target : C) : Bool :=
  cones.elements.any (fun a => decide (focus a = some target) && cache.previousCones a)


def layerPlainProductionUnfedRecordCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) : Bool :=
  decide (record.snd.val = 0) && !record.fst.snd &&
    cones.elements.all (fun c => !record.fst.fst c ||
      layerPlainProductionForcedPreviousCheck cones focus cache c)


def layerPlainProductionFedRecordCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) : Bool :=
  layerPlainProductionCacheFirstCheck cones cache ||
    decide (0 < cache.previousPhysical) ||
    layerPlainProductionUnfedRecordCheck cones focus cache record

def layerPlainProductionCacheNext (old : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (merged : Bool → Nat) (returnChosen : Bool) :
    LayerPlainProductionCacheData C where
  previousCones := chosen
  olderCones c := old.previousCones c || old.olderCones c
  previousPhysical := fresh
  olderPhysical := merged
  unplacedPhysical := old.unplacedPhysical - fresh
  returnStatus := if returnChosen then 2 else old.returnStatus

def layerPlainProductionSelectedSize (cones : FiniteListing C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : Nat :=
  (cones.elements.filter chosen).length + fresh + (if pickedReturn then 1 else 0)


def layerPlainProductionInitialTransition (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) :
    LayerPlainProductionCacheData C × (Nat × Nat × Bool) :=
  (layerPlainProductionCacheNext cache chosen fresh (fun _ => 0) pickedReturn,
    (layerPlainProductionSelectedSize cones chosen fresh pickedReturn, 0, pickedReturn))

def layerPlainProductionSingletonForcedCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (target : C) : Bool :=
  cones.elements.any (fun c => decide (focus c = some target) &&
    cones.elements.all (fun a => decide (focus a = some target → a = c)))

def layerPlainProductionCacheConeKind [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (target : C) :
    LayerConePickerKind :=
  if layerPlainProductionForcedPreviousCheck cones focus cache target then
    if layerPlainProductionSingletonForcedCheck cones focus target then .single else .plain
  else .late

def layerPlainProductionCacheConeKinds [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) :
    List LayerConePickerKind :=
  (cones.elements.filter chosen).map (layerPlainProductionCacheConeKind cones focus cache)


def layerPlainProductionCacheTerminalCheck (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Bool :=
  cones.elements.all (fun c => cache.previousCones c || cache.olderCones c) &&
    decide (cache.unplacedPhysical = 0 ∧ cache.returnStatus ≠ 1)

def layerPlainProductionCacheTerminalWeight (cache : LayerPlainProductionCacheData C) : Nat :=
  2 ^ cache.olderPhysical true

def layerPlainProductionCacheRemaining (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Nat :=
  (cones.elements.filter (fun c => !(cache.previousCones c || cache.olderCones c))).length +
    cache.unplacedPhysical + (if cache.returnStatus = 1 then 1 else 0)

def LayerPlainProductionCacheFirst (cache : LayerPlainProductionCacheData C) : Prop :=
  (∀ c, cache.previousCones c = false ∧ cache.olderCones c = false) ∧
    cache.previousPhysical = 0 ∧ cache.olderPhysical false = 0 ∧
      cache.olderPhysical true = 0 ∧ cache.returnStatus ≠ 2

structure LayerPlainProductionCacheValid (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) : Prop where
  disjoint : ∀ c, cache.previousCones c = true → cache.olderCones c = false
  focusOlder : ∀ a c, focus a = some c →
    (cache.previousCones c = true ∨ cache.olderCones c = true) → cache.olderCones a = true
  returnBound : cache.returnStatus ≤ 2
  occupied : LayerPlainProductionCacheFirst cache ∨ (∃ c, cache.previousCones c = true) ∨
    0 < cache.previousPhysical ∨ cache.returnStatus = 2

abbrev LayerPlainProductionLookup (focus : C → Option C) :=
  ∀ cache : LayerPlainProductionCacheData C, LayerPlainProductionCacheValid focus cache →
    (Nat × Nat × Bool) → Int


structure LayerRefinedProductionCacheData (C : Type u) where
  previousCones : C → Bool
  olderCones : C → Bool
  previousPhysical : Nat
  olderPhysical : LayerRefinedProductionClasses
  unplacedPhysical : Nat
  returnStatus : Nat

def layerRefinedProductionCacheClasses (cache : LayerRefinedProductionCacheData C) :
    LayerRefinedProductionClasses :=
  layerRefinedProductionPreviousClasses cache.previousPhysical ++ cache.olderPhysical

def layerRefinedProductionCachePlain (cache : LayerRefinedProductionCacheData C) :
    LayerPlainProductionCacheData C where
  previousCones := cache.previousCones
  olderCones := cache.olderCones
  previousPhysical := cache.previousPhysical
  olderPhysical := layerRefinedProductionPlainCounts cache.olderPhysical
  unplacedPhysical := cache.unplacedPhysical
  returnStatus := cache.returnStatus

def layerRefinedProductionCacheNext (old : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (merged : LayerRefinedProductionClasses)
    (pickedReturn : Bool) : LayerRefinedProductionCacheData C where
  previousCones := chosen
  olderCones c := old.previousCones c || old.olderCones c
  previousPhysical := fresh
  olderPhysical := merged
  unplacedPhysical := old.unplacedPhysical - fresh
  returnStatus := if pickedReturn then 2 else old.returnStatus

def layerRefinedProductionInitialTransition (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool)
    (fresh : Nat) (pickedReturn : Bool) :
    LayerRefinedProductionCacheData C × (Nat × Nat × Bool) :=
  (layerRefinedProductionCacheNext cache chosen fresh [] pickedReturn,
    (layerPlainProductionSelectedSize cones chosen fresh pickedReturn, 0, pickedReturn))

def layerRefinedProductionClassTransition (cache : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (outcome : LayerRefinedProductionClassKey) :
    LayerRefinedProductionCacheData C × (Nat × Nat × Bool) :=
  (layerRefinedProductionCacheNext cache chosen fresh outcome.fst pickedReturn,
    (summary.direct, outcome.snd, summary.returnDirect != 0))


def layerRefinedProductionCacheRemaining (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) : Nat :=
  layerPlainProductionCacheRemaining cones (layerRefinedProductionCachePlain cache)

def layerRefinedProductionFixedChildCap (cones : FiniteListing C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool) (fresh : Nat)
    (pickedReturn : Bool) : Nat :=
  ownerWidth - layerRefinedProductionCacheRemaining cones
    (layerRefinedProductionCacheNext cache chosen fresh [] pickedReturn)

def layerRefinedProductionRootCache (C : Type u) (physical : Nat) (returnPresent : Bool) :
    LayerRefinedProductionCacheData C where
  previousCones := fun _ => false
  olderCones := fun _ => false
  previousPhysical := 0
  olderPhysical := []
  unplacedPhysical := physical
  returnStatus := if returnPresent then 1 else 0

structure LayerRefinedProductionCacheValid (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C) : Prop where
  plain : LayerPlainProductionCacheValid focus (layerRefinedProductionCachePlain cache)
  positive : LayerRefinedProductionClassesPositive cache.olderPhysical
  unique : LayerRefinedProductionClassesUnique cache.olderPhysical
  returnSupport : LayerRefinedProductionClassReturnSupport cache.olderPhysical cache.returnStatus
  remainingBound : layerRefinedProductionCacheRemaining cones cache ≤ ownerWidth
  degreeBound : LayerRefinedProductionClassesBounded cache.olderPhysical
    (ownerWidth - layerRefinedProductionCacheRemaining cones cache)

theorem focus_transport_reverse (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) : transportForest labels.symm second = first := by sorry

end

section
variable {C : Type u} {F : Type w}
structure LevelAssemblyData (C : Type u) (F : Type w) where
  focus : C → Option C
  freeEdges : F → Sum C F → Prop
  direct : Sum C F → Prop

def LevelConeNode : Option (Sum C F) → Prop
  | some (.inl _) => True
  | _ => False


def levelFreeRelation (data : LevelAssemblyData C F) (a b : F) : Prop :=
  data.freeEdges a (.inr b)

def levelFocusRelation (data : LevelAssemblyData C F) (a b : C) : Prop :=
  data.focus a = some b

def levelInternalRelation (data : LevelAssemblyData C F) :
    Sum C F → Sum C F → Prop
  | .inl a, .inl b => levelFocusRelation data a b
  | .inl _, .inr _ => False
  | .inr a, b => data.freeEdges a b

def levelFedRelation (data : LevelAssemblyData C F) :
    Option (Sum C F) → Option (Sum C F) → Prop
  | none, some b => data.direct b
  | some a, some b => levelInternalRelation data a b
  | _, none => False

def LevelAssemblySpec (data : LevelAssemblyData C F) (allowed : C → Prop)
    (ret : Option F) : Prop :=
  Acyclic (levelFocusRelation data) ∧
  Acyclic (levelFreeRelation data) ∧
  (∀ r, ret = some r → ∀ v, ¬ data.freeEdges r v) ∧
  (∀ c, ¬ allowed c → ∃ a, data.focus a = some c) ∧
  ConeAvoidCoverage (levelFedRelation data) none LevelConeNode

abbrev LevelAssembly (C : Type u) (F : Type w) (allowed : C → Prop) (ret : Option F) :=
  {data : LevelAssemblyData C F // LevelAssemblySpec data allowed ret}

abbrev FixedFocusLevelAssembly (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :=
  {assembly : LevelAssembly C F allowed ret // assembly.val.focus = forest.val}

def LevelPhysicalNode (ret : Option F) : Sum C F → Prop
  | .inl _ => True
  | .inr f => ret ≠ some f

def levelFreePhysicalEdges (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) :
    F → Option {v : Sum C F // LevelPhysicalNode ret v} → Prop
  | f, none => escape f = true
  | f, some v => data.freeEdges f v.val

structure LayerPrefixPlan (C : Type u) (F : Type w) where
  focus : C → Option C
  acyclic : Acyclic (fun a b => focus a = some b)
  position : Sum C F → Nat
  depth : Nat
  bounded : ∀ v, position v ≤ depth
  ret : Option F
  focusEarlier : ∀ a c, focus a = some c → 0 < position (.inl c) →
    0 < position (.inl a) ∧ position (.inl a) < position (.inl c)

structure LayerIncomingProfile (C : Type u) (F : Type w) where
  forced : C → Prop
  previousCones : C → Prop
  previousFrees : F → Prop
  eligibleFrees : F → Prop
  first : Bool

def LayerForcedPrevious (profile : LayerIncomingProfile C F) : Prop :=
  ∃ c, profile.forced c ∧ profile.previousCones c

def LayerSingletonForced (profile : LayerIncomingProfile C F) : Prop :=
  ∃ c, profile.forced c ∧ ∀ a, profile.forced a → a = c

def LayerIncomingRegimeEnabled (profile : LayerIncomingProfile C F) : LayerIncomingRegime → Prop
  | .first => profile.first = true
  | .unconstrained _ => profile.first = false
  | .pinned _ => profile.first = false ∧ ¬ LayerForcedPrevious profile
  | .singleton => profile.first = false ∧ LayerForcedPrevious profile ∧ LayerSingletonForced profile

abbrev LayerPlacedNode (plan : LayerPrefixPlan C F) := {v : Sum C F // 0 < plan.position v}

def layerPrefixForced (plan : LayerPrefixPlan C F) (target : LayerPlacedNode plan) (c : C) : Prop :=
  match target.val with
  | .inl t => plan.focus c = some t
  | .inr _ => False

noncomputable def layerPrefixProfile (plan : LayerPrefixPlan C F) (target : LayerPlacedNode plan) :
    LayerIncomingProfile C F where
  forced := layerPrefixForced plan target
  previousCones := fun c => 0 < plan.position (.inl c) ∧
    plan.position (.inl c) + 1 = plan.position target.val
  previousFrees := fun f => 0 < plan.position (.inr f) ∧
    plan.position (.inr f) + 1 = plan.position target.val
  eligibleFrees := fun f => 0 < plan.position (.inr f) ∧
    plan.position (.inr f) < plan.position target.val ∧ plan.ret ≠ some f
  first := decide (plan.position target.val = 1)

def LayerPrefixGraphSpec (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) : Prop :=
  (∀ source, ¬ E source none) ∧
    ∀ source target : LayerPlacedNode plan, match source.val with
    | .inl c => E (some source) (some target) ↔ layerPrefixForced plan target c
    | .inr f => E (some source) (some target) → (layerPrefixProfile plan target).eligibleFrees f

abbrev LayerPrefixGraphFamily (plan : LayerPrefixPlan C F) :=
  {E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop // LayerPrefixGraphSpec plan E}

def LayerPrefixOnlyRoot (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop)
    (target : LayerPlacedNode plan) : Prop :=
  ∀ source, E source (some target) ↔ source = none

def LayerPrefixHasPrevious (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop)
    (target : LayerPlacedNode plan) : Prop :=
  ∃ source : LayerPlacedNode plan,
    plan.position source.val + 1 = plan.position target.val ∧ E (some source) (some target)

def LayerPrefixOnlyCone (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop)
    (target : LayerPlacedNode plan) : Prop :=
  ∃ c, ∃ active : 0 < plan.position (.inl c),
    E (some ⟨.inl c, active⟩) (some target) ∧
      ∀ source, E source (some target) → source = some ⟨.inl c, active⟩


def LayerPrefixGraphGood (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) : Prop :=
  ∀ target, if plan.position target.val = 1 then LayerPrefixOnlyRoot plan E target else
    LayerPrefixHasPrevious plan E target ∧ ¬ LayerPrefixOnlyCone plan E target

noncomputable def levelFreePlainClass (data : LevelAssemblyData C F) (ret : Option F) (f : F) : Bool :=
  decide (∃ v, LevelPhysicalNode ret v ∧ data.freeEdges f v)

noncomputable def levelPlainTerminalWeight (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : Nat :=
  2 ^ selectionSize frees.elements (fun f => levelFreePlainClass data ret f = true)


end

section
variable {R : Type u} {T : Type w}
noncomputable def bipartiteOutDegree (targets : FiniteListing T) (edges : R → T → Prop) (r : R) : Nat :=
  selectionSize targets.elements (edges r)

noncomputable def targetColumnChoiceDegree (rows : FiniteListing R) (t : T) (chosen : R → Prop) : T → Nat :=
  fun other => if other = t then selectionSize rows.elements chosen else 0

def RequiredColumns (R : Type u) (T : Type w) (required : T → Prop) :=
  {edges : R → T → Prop // ∀ t, required t → ∃ r, edges r t}

end

section
variable {V : Type u}
def FocusForestAutomorphism (forest : RootedFocusForest V) (labels : LabelIso V V) : Prop :=
  ∀ v, Option.map labels.forward (forest.val v) = forest.val (labels.forward v)

def PermutationStep (permutation : LabelIso V V) (a b : V) : Prop :=
  b = permutation.forward a ∨ a = permutation.forward b

def SamePermutationOrbit (permutation : LabelIso V V) (a b : V) : Prop :=
  Reach (PermutationStep permutation) a b

def PermutationInvariant (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b, E a b ↔ E (permutation.forward a) (permutation.forward b)


def levelActualRefinedKeySelection (listing : FiniteListing V) (h : V) (children : V → Prop) (ret : Option V)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) (E : V → V → Prop) : Prop :=
  (bipartiteOutDegree listing E h, levelActualReturnShot E ret h) = entryKey ∧
    (∀ tag, levelActualChildKeyHistogram listing E ret children tag = childHistogram tag) ∧
    levelActualReturnInDegree listing E ret = returnIn

def electionRelationFixed (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b,E a b ↔ E (permutation.forward a) (permutation.forward b)


abbrev FixedElectionGraph (mode : ElectionMode) (permutation : LabelIso V V) :=
  {graph : ElectionGraph mode V // electionRelationFixed permutation graph.val}

def PermutationFixedPoint (permutation : LabelIso V V) := {v : V // permutation.forward v = v}

def EquivariantStrongRootedGraph (permutation : LabelIso V V) (h : V) :=
  {graph : StrongRootedGraph V h // PermutationInvariant permutation graph.val}

def PointedEquivariantRegion (permutation : LabelIso V V) :=
  Sigma (fun h : PermutationFixedPoint permutation => EquivariantStrongRootedGraph permutation h.val)

def RootedIsomorphic (root : V) (E F : V → V → Prop) : Prop :=
  ∃ iso : GraphIso E F, iso.forward root = root

def RootExitIsomorphic (root exit : V) (edges target : V → V → Prop) : Prop :=
  ∃ labels : GraphIso edges target, labels.forward root = root ∧ labels.forward exit = exit

theorem rooted_iso_refl (root : V) (E : V → V → Prop) : RootedIsomorphic root E E := by sorry

theorem rooted_iso_symm {root : V} {E F : V → V → Prop}
    (isomorphic : RootedIsomorphic root E F) : RootedIsomorphic root F E := by sorry

theorem rooted_iso_trans {root : V} {E F G : V → V → Prop}
    (first : RootedIsomorphic root E F) (second : RootedIsomorphic root F G) :
    RootedIsomorphic root E G := by sorry

def rootedFamilySetoid (root : V) (P : (V → V → Prop) → Prop) : Setoid {E // P E} where
  r := fun a b => RootedIsomorphic root a.val b.val
  iseqv := ⟨fun a => rooted_iso_refl root a.val, rooted_iso_symm, rooted_iso_trans⟩

def SimpleReducibleOrbits (root : V) := Quotient (rootedFamilySetoid root
  (fun E => Loopless E ∧ Flow E root ∧ T1T2Collapse E root))

def LoopySourceOrbits (root : V) := Quotient (rootedFamilySetoid root
  (fun F => Source F root ∧ Flow F root ∧ T1T2Collapse F root))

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

theorem permutation_orbit_representative_exists (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) :
    ∃ v, permutationOrbitOf permutation v = orbit := by sorry

noncomputable def permutationOrbitRepresentative (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) : V :=
  Classical.choose (permutation_orbit_representative_exists permutation orbit)

abbrev OrbitVertexFiber (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) :=
  {v : V // permutationOrbitOf permutation v = orbit}

def GraphIso.refl (E : V → V → Prop) : GraphIso E E where
  forward := id
  backward := id
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl
  edge_iff := fun _ _ => Iff.rfl

def graphFamilyPlainSetoid (family : (V → V → Prop) → Prop) : Setoid {edges // family edges} where
  r := fun first second => Nonempty (GraphIso first.val second.val)
  iseqv := ⟨fun graph => ⟨GraphIso.refl graph.val⟩,
    fun ⟨labels⟩ => ⟨labels.symm⟩,
    fun ⟨first⟩ ⟨second⟩ => ⟨first.trans second⟩⟩

def LabelIso.identity (V : Type u) : LabelIso V V where
  forward := id
  backward := id
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem transport_forest_identity (forest : RootedFocusForest V) :
    transportForest (LabelIso.identity V) forest = forest := by sorry

end

section
variable {X : Type u} {A : Type v}
abbrev FiniteTagImage (tag : X → A) := {a : A // ∃ x, tag x = a}

end

section
variable {X : Type u} {A : Type w}
noncomputable def finiteTagImageRepresentative (tag : X → A) (image : FiniteTagImage tag) : X :=
  Classical.choose image.property

end

section
variable {Q : Type v}
abbrev SelfcoreTowerArc (outer : Q → Q → Prop) := {pair : Q × Q // outer pair.1 pair.2}

end

inductive MarkedTowerPhysicalTreeCode : Type u → Type (u+1) where
  | node {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
      (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
      (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
        MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) :
      MarkedTowerPhysicalTreeCode C

noncomputable def markedTowerPhysicalTreeRelation {C : Type u} :
    MarkedTowerPhysicalTreeCode C → C → C → Prop
  | .node frame sources children => fun a b =>
    (∃ q,∃ ha : frame.owner a=q,∃ hb : frame.owner b=q,∃ fat : MarkedTowerPhysicalCellFat frame q,
      markedTowerPhysicalTreeRelation (children q fat) (some ⟨a,ha⟩) (some ⟨b,hb⟩)) ∨
    (frame.owner a≠frame.owner b ∧ b=frame.entry (frame.owner b) ∧
      ∃ arc : SelfcoreTowerArc frame.outer.val,∃ ha : frame.owner a=arc.val.1,
        arc.val.2=frame.owner b ∧ (sources arc).val ⟨a,ha⟩)

def markedTowerPhysicalTreePins {C : Type u} :
    MarkedTowerPhysicalTreeCode C → C → (C → Prop) → Prop
  | .node frame _ children => fun header marks => frame.entry frame.root=header ∧
    ∀ q fat,markedTowerPhysicalTreePins (children q fat)
      (some ⟨frame.entry q,frame.entryIn q⟩)
      (fun v => match v with
        | none => False
        | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)

def MarkedTowerPhysicalTreeBodyAdmissible {C : Type u} : MarkedTowerPhysicalTreeCode C → Prop
  | .node frame sources children => ∀ q fat,
    (Strong (fun a b : SelfcoreTowerCell frame.owner q =>
      markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧
    Loopless (fun a b : SelfcoreTowerCell frame.owner q =>
      markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧
    T1T2Collapse (fun a b : SelfcoreTowerCell frame.owner q =>
      markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ⟨frame.entry q,frame.entryIn q⟩) ∧
    MarkedTowerPhysicalTreeBodyAdmissible (children q fat)

def MarkedTowerPhysicalTreeNativeLevels {C : Type u} :
    MarkedTowerPhysicalTreeCode C → (C → Prop) → Option C → Prop
  | .node frame sources children => fun marks ret =>
    LevelMarkedFlatSpec frame.outer.val frame.root
      (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q))
      (ret.map frame.owner) ∧
    ∀ q fat,MarkedTowerPhysicalTreeNativeLevels (children q fat)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)
      (some none)

def MarkedTowerPhysicalTreeFaithfulReturns {C : Type u} : MarkedTowerPhysicalTreeCode C → Prop
  | .node frame sources children =>
    ∀ q fat,
      markedTowerPhysicalTreeRelation (children q fat)=
        returnRelation (markedTowerPhysicalTreeRelation (.node frame sources children))
          (fun a => frame.owner a=q) ⟨frame.entry q,frame.entryIn q⟩ ∧
      MarkedTowerPhysicalTreeFaithfulReturns (children q fat)

noncomputable def markedTowerPhysicalTreeInternal {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C)
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) (a b : C) : Prop :=
  ∃ q,∃ ha : frame.owner a=q,∃ hb : frame.owner b=q,∃ fat : MarkedTowerPhysicalCellFat frame q,
    markedTowerPhysicalTreeRelation (children q fat) (some ⟨a,ha⟩) (some ⟨b,hb⟩)

def MarkedTowerPhysicalTreeIndependentCoreCells {C : Type u} :
    MarkedTowerPhysicalTreeCode C → (C → Prop) → Prop
  | .node frame _ children => fun marks =>
    (∀ q,q≠frame.root → ∀ S e,
      HierarchyDescent (markedTowerPhysicalTreeInternal frame children) (fun a => frame.owner a=q) (frame.entry q) S e →
      (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a) ∧
    ∀ q fat,MarkedTowerPhysicalTreeIndependentCoreCells (children q fat)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)

def cyclicPermutation (size : Nat) (positive : 0 < size) : LabelIso (Fin size) (Fin size) := by
  letI : NeZero size := ⟨Nat.ne_of_gt positive⟩
  exact {
    forward := fun v => v + 1
    backward := fun v => v - 1
    left_inverse := fun v => by grind
    right_inverse := fun v => by grind }

abbrev ElectionModeOriginalUnlabeledLoopedGraphs (mode : ElectionMode) (V : Type) :=
  Quotient (graphFamilyPlainSetoid ((ElectionModeValid mode) : (V→V→Prop)→Prop))

abbrev ElectionModeOriginalUnlabeledGraphs (mode : ElectionMode) (V : Type) :=
  Quotient (graphFamilyPlainSetoid (fun E : V→V→Prop => Loopless E ∧ ElectionModeValid mode E))

section
variable {C : Type u}
noncomputable def MarkedTowerFinitePhysicalCodes : Nat → {C : Type u} → FiniteListing C → Type u
  | 0,_,_ => PEmpty
  | fuel+1,D,vertices => Sigma (fun level : MarkedTowerFiniteEntryLevel D =>
      let frame := markedTowerFiniteEntryLevelFrame vertices level
      (∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a}) ×
      (∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
        MarkedTowerFinitePhysicalCodes fuel (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))))

noncomputable def markedTowerFinitePhysicalCodesDecode : (fuel : Nat) → {C : Type u} →
    (vertices : FiniteListing C) → MarkedTowerFinitePhysicalCodes fuel vertices → MarkedTowerPhysicalTreeCode C
  | 0,_,_,code => PEmpty.elim code
  | fuel+1,_,vertices,code =>
      let frame := markedTowerFiniteEntryLevelFrame vertices code.fst
      .node frame code.snd.1 (fun q fat => markedTowerFinitePhysicalCodesDecode fuel
        (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) (code.snd.2 ⟨q,fat⟩))

noncomputable def MarkedTowerFiniteIndependentNativePopulation (fuel : Nat)
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) :=
  {code : MarkedTowerFinitePhysicalCodes fuel vertices //
    let physical := markedTowerFinitePhysicalCodesDecode fuel vertices code
    MarkedTowerPhysicalTreeNativeLevels physical marks ret ∧
      MarkedTowerPhysicalTreeBodyAdmissible physical ∧ MarkedTowerPhysicalTreeFaithfulReturns physical ∧
        markedTowerPhysicalTreePins physical header marks ∧ MarkedTowerPhysicalTreeIndependentCoreCells physical marks}

end

section
variable {R : Type u}
abbrev DegreePolynomial (R : Type u) := List ((R → Nat) × Int)

def degreePolynomialSum (polynomials : List (DegreePolynomial R)) : DegreePolynomial R :=
  polynomials.flatMap id

def degreeMonomialProduct (first second : (R → Nat) × Int) : (R → Nat) × Int :=
  (fun r => first.fst r + second.fst r, first.snd * second.snd)


def degreePolynomialMultiply (first second : DegreePolynomial R) : DegreePolynomial R :=
  second.flatMap (fun term => first.map (fun other => degreeMonomialProduct other term))

def degreePolynomialOne (R : Type u) : DegreePolynomial R := [(fun _ => 0, 1)]

def degreePolynomialProduct : List (DegreePolynomial R) → DegreePolynomial R
  | [] => degreePolynomialOne R
  | polynomial :: polynomials => degreePolynomialMultiply polynomial (degreePolynomialProduct polynomials)

noncomputable def degreeSourceLinearFactor (r : R) : DegreePolynomial R :=
  [(fun _ => 0, 1), (fun other => if other = r then 1 else 0, 1)]

noncomputable def sourceLinearDegreePolynomial (rows : FiniteListing R) : DegreePolynomial R :=
  degreePolynomialProduct (rows.elements.map degreeSourceLinearFactor)

noncomputable def allowedSourceDegreeExtend (selected : R → Prop)
    (profile : {r // selected r} → Nat) : R → Nat :=
  fun r => if member : selected r then profile ⟨r, member⟩ else 0

def degreePolynomialScale (scalar : Int) (polynomial : DegreePolynomial R) : DegreePolynomial R :=
  polynomial.map (fun term => (term.fst, scalar * term.snd))

def degreePolynomialSubtractOne (polynomial : DegreePolynomial R) : DegreePolynomial R :=
  polynomial ++ degreePolynomialScale (-1) (degreePolynomialOne R)

def degreePolynomialPower (polynomial : DegreePolynomial R) : Nat → DegreePolynomial R
  | 0 => degreePolynomialOne R
  | n + 1 => degreePolynomialMultiply polynomial (degreePolynomialPower polynomial n)

noncomputable def degreePolynomialCoefficient (polynomial : DegreePolynomial R)
    (degree : R → Nat) : Int :=
  (polynomial.map (fun term => if term.fst = degree then term.snd else 0)).sum

abbrev RequiredColumnChoice (R : Type u) (needed : Prop) :=
  {chosen : R → Prop // needed → ∃ r, chosen r}

noncomputable def requiredColumnChoiceListing (rows : FiniteListing R) (needed : Prop) :
    FiniteListing (RequiredColumnChoice R needed) :=
  subtypeListing (predicateListing rows.elements rows.complete) _

def levelRecursiveArithmeticReturn (roots : List R) (assemblyKey : Nat × Nat × Bool) (contentReturn : R → Nat) : Nat :=
  bitValue assemblyKey.2.2 + (roots.map contentReturn).sum + assemblyKey.2.1

def levelRecursiveArithmeticChildren (roots : List R) (isChild : R → Bool)
    (contentKey : R → Nat × Bool) (interior : R → (Nat × Bool) → Nat)
    (ownEscape : R → Bool) (tag : Nat × Bool) : Nat :=
  (roots.map (fun root => interior root tag + bitValue (decide
    (isChild root = true ∧ levelRecursiveArithmeticRootKey (contentKey root) (ownEscape root) = tag)))).sum

end

section
variable {R : Type u} {S : Type w}
def degreePolynomialMapProfile (transform : (R → Nat) → S → Nat)
    (polynomial : DegreePolynomial R) : DegreePolynomial S :=
  polynomial.map (fun term => (transform term.fst, term.snd))

end

section
variable {R : Type u} {F : Type w} {M : Type q}
noncomputable def displayedRefinedLiftPolynomial (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) : DegreePolynomial R :=
  degreePolynomialSum ((predicateCandidates rows.elements).map (fun selected =>
    degreePolynomialScale (AlternatingSign (rows.elements.length - selectionSize rows.elements selected))
      (degreePolynomialMapProfile (allowedSourceDegreeExtend selected) (degreePolynomialMultiply
        (degreePolynomialPower (sourceLinearDegreePolynomial (subtypeListing rows selected)) free.elements.length)
        (degreePolynomialPower (degreePolynomialSubtractOne
          (sourceLinearDegreePolynomial (subtypeListing rows selected))) mandatory.elements.length)))))

end

section
variable {T : Type w}
def exitLiftAddBase (base : T → Nat) (increments : T → Nat) : T → Nat :=
  fun t => base t + increments t

end

section
variable {R : Type u} {A : Type w}
def degreeFamilyPolynomial (labels : List A) (degree : A → R → Nat) : DegreePolynomial R :=
  labels.map (fun a => (degree a, 1))

end

section
variable {R : Type u} {T : Type w}
noncomputable def requiredTargetColumnPolynomial (rows : FiniteListing R) (t : T) (needed : Prop) :
    DegreePolynomial T :=
  degreeFamilyPolynomial (requiredColumnChoiceListing rows needed).elements
    (fun chosen => targetColumnChoiceDegree rows t chosen.val)

noncomputable def refinedExitLiftPolynomial (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) : DegreePolynomial T :=
  degreePolynomialSum ((predicateCandidates rows.elements).map (fun selected =>
    degreePolynomialScale (AlternatingSign (rows.elements.length - selectionSize rows.elements selected))
      (degreePolynomialProduct (targets.elements.map
        (fun t => requiredTargetColumnPolynomial (subtypeListing rows selected) t (required t))))))

end

section
variable {I : Type u}
noncomputable def remainingCycleListing (cycles : FiniteListing I) (anchor : I) :
    FiniteListing (RootComplement anchor) := subtypeListing cycles (fun i => i ≠ anchor)

abbrev CyclicAtlasVertex (sizes : I → Nat) := Sigma (fun i => Fin (sizes i))

def cyclicAtlasPermutation (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :
    LabelIso (CyclicAtlasVertex sizes) (CyclicAtlasVertex sizes) where
  forward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).forward v.snd⟩
  backward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).backward v.snd⟩
  left_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).left_inverse j)
  right_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).right_inverse j)

def cyclicAtlasOrigin (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (i : I) : CyclicAtlasVertex sizes :=
  ⟨i, ⟨0, positive i⟩⟩

theorem cyclic_atlas_orbit_iff_index (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (a b : CyclicAtlasVertex sizes) :
    SamePermutationOrbit (cyclicAtlasPermutation sizes positive) a b ↔ a.fst = b.fst := by sorry

abbrev NumericPopulationVector (total : Nat) (I : Type u) := I → Fin (total + 1)

abbrev NumericPopulationRow (total : Nat) (classes : FiniteListing I) :=
  {counts : NumericPopulationVector total I //
    (classes.elements.map (fun i => (counts i).val)).sum = total}

end

noncomputable def electionT2PhysicalChoiceRetainedWord {N : Type} (vertices : FiniteListing N)
    (nodes : N→Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) : List (Nat×List Nat) :=
  ((subtypeListing (remainingCycleListing vertices data.fst) data.snd).elements.map (fun v => nodes v.val.val))

noncomputable def electionT2PhysicalChoiceReturnedKey {N : Type} (vertices : FiniteListing N)
    (nodes : N→Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) : Nat×List Nat :=
  electionT2EqSourceBlockReturnedOrbit (nodes data.fst) (electionT2PhysicalChoiceRetainedWord vertices nodes data)

abbrev NumericCycleProfileVertex (profile : NumericCycleProfile) :=
  CyclicAtlasVertex (numericCycleProfileIndexLength profile)

def numericCycleProfilePermutation (profile : NumericCycleProfile) :
    LabelIso (NumericCycleProfileVertex profile) (NumericCycleProfileVertex profile) :=
  cyclicAtlasPermutation (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)

abbrev OrbitCycleVertex {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :=
  CyclicAtlasVertex (orbitCycleSizes length sizes)

abbrev ReturnCycleVertex {slots : Nat} (sizes : Fin (slots + 1) → Nat) :=
  CyclicAtlasVertex (fun i => sizes i + 1)

section
variable {I : Type z}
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
variable {C : Type w}
def expandMassHistogram (labels : List C) (mass : C → Nat) (counts : C → Nat) : List Nat :=
  labels.flatMap (fun c => List.replicate (counts c) (mass c))

end

def compactMassRemainder (weights selected : List Nat) : List Nat :=
  sortedMassList (expandMassHistogram (sortedMassValues weights) id
    (fun w => weights.count w - selected.count w))

def standaloneUnlabeledMsSub (word selected : List Nat) : List Nat :=
  compactMassRemainder word selected

section
variable {c : Nat}
def levelSlotRecursiveFreeCount (parentSize : Nat) (signatures : Fin c → LevelSlotSignature) : Nat :=
  parentSize - ((finListing c).elements.map (fun i => (signatures i).size - 1)).sum - c

def levelSlotRecursiveAbsorbedCount (signatures : Fin c → LevelSlotSignature) : Nat :=
  ((finListing c).elements.map (fun i => bitValue (signatures i).absorbed)).sum

def levelSlotRecursiveResidualReturn (parentReturn : Bool) (signatures : Fin c → LevelSlotSignature) : Bool :=
  decide (bitValue parentReturn - levelSlotRecursiveAbsorbedCount signatures = 1)

end

section
variable {I : Type w}
def numericColorPopulationCoefficient (total : Nat) (classes : List I) (counts : I → Nat) : Nat :=
  if (classes.map counts).sum = total then
    Factorial total / (classes.map (fun i => Factorial (counts i))).prod else 0

end

section
variable {V : Type q}
def layerRegimeAssignmentSign (vertices : FiniteListing V) (regimes : V → LayerIncomingRegime) : Int :=
  (vertices.elements.map (fun v => layerIncomingRegimeSign (regimes v))).prod

end

section
variable {C : Type u} {F : Type w} {V : Type q}
def LayerRegimeAssignmentEnabled (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) : Prop :=
  ∀ v, LayerIncomingRegimeEnabled (profiles v) (regimes v)

end

section
variable {F : Type w}
structure LayerIncomingBits (F : Type w) where
  direct : Bool
  freeSources : F → Prop


end

section
variable {C : Type u} {F : Type w}
def LayerColumnEligible (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  ∀ f, bits.freeSources f → profile.eligibleFrees f

def LayerOnlyRootIncoming (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  bits.direct = true ∧ (∀ c, ¬ profile.forced c) ∧ ∀ f, ¬ bits.freeSources f

def LayerIncomingRegimeMatches (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) :
    LayerIncomingRegime → Prop
  | .first => LayerOnlyRootIncoming profile bits
  | .unconstrained direct => bits.direct = direct
  | .pinned direct => bits.direct = direct ∧ ∀ f, profile.previousFrees f → ¬ bits.freeSources f
  | .singleton => bits.direct = false ∧ ∀ f, ¬ bits.freeSources f

abbrev LayerEligibleColumn (profile : LayerIncomingProfile C F) :=
  {bits : LayerIncomingBits F // LayerColumnEligible profile bits}

noncomputable def layerIncomingRegimeWeight (profile : LayerIncomingProfile C F)
    (bits : LayerIncomingBits F) (regime : LayerIncomingRegime) : Int :=
  if LayerIncomingRegimeEnabled profile regime ∧ LayerIncomingRegimeMatches profile bits regime
  then layerIncomingRegimeSign regime else 0

def LayerChosenPrevious (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  ∃ f, bits.freeSources f ∧ profile.previousFrees f

def layerIncomingNeighborhood (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) :
    Option (Sum C F) → Prop
  | none => bits.direct = true
  | some (.inl c) => profile.forced c
  | some (.inr f) => bits.freeSources f

def LayerOnlyConeIncoming (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  ∃ c, layerIncomingNeighborhood profile bits (some (.inl c)) ∧
    ∀ source, layerIncomingNeighborhood profile bits source → source = some (.inl c)

def LayerColumnGood (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  if profile.first then LayerOnlyRootIncoming profile bits else
    (LayerForcedPrevious profile ∨ LayerChosenPrevious profile bits) ∧ ¬ LayerOnlyConeIncoming profile bits

end

section
variable {C : Type u} {F : Type w} {V : Type q}
abbrev LayerIncomingConfiguration (profiles : V → LayerIncomingProfile C F) :=
  ∀ v, LayerEligibleColumn (profiles v)

def LayerRegimeConfigurationCompatible (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) (config : LayerIncomingConfiguration profiles) : Prop :=
  ∀ v, LayerIncomingRegimeEnabled (profiles v) (regimes v) ∧
    LayerIncomingRegimeMatches (profiles v) (config v).val (regimes v)

def LayerConfigurationGood (profiles : V → LayerIncomingProfile C F)
    (config : LayerIncomingConfiguration profiles) : Prop := ∀ v, LayerColumnGood (profiles v) (config v).val

end

section
variable {F : Type w} {V : Type q}
structure LayerOptionalEdges (F : Type w) (V : Type q) where
  freeEdges : F → V → Prop
  direct : V → Bool

end

section
variable {C : Type u} {F : Type w} {V : Type q}
def LayerOptionalEdgesEligible (profiles : V → LayerIncomingProfile C F)
    (data : LayerOptionalEdges F V) : Prop :=
  ∀ f v, data.freeEdges f v → (profiles v).eligibleFrees f

abbrev LayerEligibleOptionalEdges (profiles : V → LayerIncomingProfile C F) :=
  {data : LayerOptionalEdges F V // LayerOptionalEdgesEligible profiles data}

def layerIncomingOptionalEdgeLabels (profiles : V → LayerIncomingProfile C F) :
    LabelIso (LayerIncomingConfiguration profiles) (LayerEligibleOptionalEdges profiles) where
  forward := fun config => ⟨⟨fun f v => (config v).val.freeSources f, fun v => (config v).val.direct⟩,
    fun f v edge => (config v).property f edge⟩
  backward := fun data v => ⟨⟨data.val.direct v, fun f => data.val.freeEdges f v⟩,
    fun f edge => data.property f v edge⟩
  left_inverse := fun _ => funext (fun _ => Subtype.ext rfl)
  right_inverse := fun _ => Subtype.ext rfl

end

section
variable {C : Type u} {F : Type w}
def layerPrefixGraphFromOptional (plan : LayerPrefixPlan C F)
    (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) :
    Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop
  | _, none => False
  | none, some target => data.val.direct target = true
  | some source, some target => match source.val with
    | .inl c => layerPrefixForced plan target c
    | .inr f => data.val.freeEdges f target


end

noncomputable def markedTowerOrderedNumericSignatureHardResidual {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat) (hist : Fin depth → Nat)
    (hard : Nat) (signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth) : Nat :=
  let prefixCount := fun j : Fin depth => ((finListing loop.children.length).elements.map
    (fun i => (signatures i j.castSucc).val)).sum
  if ∀ j,prefixCount j≤hist j then
    numericColorPopulationCoefficient hard (finListing depth).elements (fun j => hist j-prefixCount j)
  else 0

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
variable {K : Type u}
def uniqueTermKeys [DecidableEq K] : List K → List K
  | [] => []
  | key :: keys => if key ∈ uniqueTermKeys keys then uniqueTermKeys keys else key :: uniqueTermKeys keys

end

def standaloneUnlabeledMsChoice (word selected : List Nat) : Nat :=
  ((uniqueTermKeys selected).map (fun length =>
    Binomial (word.count length) (selected.count length))).prod

section
variable {V : Type u} {P : Type w}
abbrev FlatMarkedLimboData (V : Type u) (P : Type w) :=
  Sigma (fun dag : DAGraph V => CoverPredicate (Sink dag.val) × RequiredColumns P V (Source dag.val))

end

section
variable {I : Type z}
noncomputable def cyclicAtlasVertexListing (cycles : FiniteListing I) (sizes : I → Nat) :
    FiniteListing (CyclicAtlasVertex sizes) := sigmaListing cycles (fun i => finListing (sizes i))

end

section
variable {A : Type u} {B : Type w}
def listProduct (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap (fun a => ys.map (fun b => (a, b)))

theorem nodup_map_on {xs : List A} {f : A → B} (nodup : xs.Nodup)
    (injective : ∀ a, a ∈ xs → ∀ b, b ∈ xs → f a = f b → a = b) :
    (xs.map f).Nodup := by sorry

def sumListing (first : FiniteListing A) (second : FiniteListing B) : FiniteListing (Sum A B) where
  elements := first.elements.map Sum.inl ++ second.elements.map Sum.inr
  nodup := by
    apply List.nodup_append.mpr
    refine ⟨nodup_map_on first.nodup (fun _ _ _ _ same => Sum.inl.inj same),
      nodup_map_on second.nodup (fun _ _ _ _ same => Sum.inr.inj same), ?_⟩
    intro x left y right same
    obtain ⟨a, _, aEq⟩ := List.mem_map.mp left
    obtain ⟨b, _, bEq⟩ := List.mem_map.mp right
    have impossible := aEq.trans (same.trans bEq.symm)
    cases impossible
  complete := by
    intro value
    cases value with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a, first.complete a, rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.mpr ⟨b, second.complete b, rfl⟩)

theorem listProduct_nodup {xs : List A} {ys : List B} (xNodup : xs.Nodup)
    (yNodup : ys.Nodup) : (listProduct xs ys).Nodup := by sorry

theorem mem_listProduct {xs : List A} {ys : List B} {a : A} {b : B} :
    (a, b) ∈ listProduct xs ys ↔ a ∈ xs ∧ b ∈ ys := by sorry

def productListing (first : FiniteListing A) (second : FiniteListing B) : FiniteListing (A × B) :=
  ⟨listProduct first.elements second.elements, listProduct_nodup first.nodup second.nodup,
    fun pair => mem_listProduct.mpr ⟨first.complete pair.1, second.complete pair.2⟩⟩

end

noncomputable def canonicalInflationLabelFrame
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core)
    (tag : A → {q // CanonicalInflatablePosition core q}) :
    CanonicalCoreInflationFrame core (Sum core.carrier A) where
  vertices := sumListing core.vertices extras
  label a := match a with
    | .inl q => q
    | .inr a => (tag a).val
  entry := Sum.inl
  entry_in _ := rfl
  noninflatable_singleton := by
    intro q absent a member
    cases a with
    | inl r => exact congrArg Sum.inl member
    | inr a => exact False.elim (absent (member ▸ (tag a).property))
  core_loopless := loopless
  core_shape := shape

noncomputable def canonicalInflationLabeledFamily
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core) :=
  Sigma (fun tag : A → {q // CanonicalInflatablePosition core q} =>
    CanonicalInflationFiber (canonicalInflationLabelFrame core extras loopless shape tag))

def canonicalInflationLabeledGraph
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core)
    (graph : canonicalInflationLabeledFamily core extras loopless shape) :
    StrongRootedGraph (Sum core.carrier A) (Sum.inl core.header) := graph.snd.val

def CanonicalInflationUnframedGraphs
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core) :=
  {graph : StrongRootedGraph (Sum core.carrier A) (Sum.inl core.header) //
    ∃ framed : canonicalInflationLabeledFamily core extras loopless shape,
      canonicalInflationLabeledGraph core extras loopless shape framed = graph}

noncomputable def canonicalInflationLabeledState
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (graph : StrongRootedGraph (Sum core.carrier A) (Sum.inl core.header)) : MarkedStrongState where
  carrier := Sum core.carrier A
  vertices := sumListing core.vertices extras
  relation := graph.val
  header := Sum.inl core.header
  marks := Sum.elim core.marks (fun _ => False)
  strong := graph.property.1
  headerValid := graph.property.2.2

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

def layerEscapeClassListing (cap : Nat) : FiniteListing (LayerEscapeClass cap) :=
  productListing (finListing (cap + 1)) boolListing

def layerRefinedProductionRawCanonicalClasses (cap : Nat) (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClasses :=
  (layerEscapeClassListing cap).elements.map (fun tag =>
    (layerEscapeTagBefore tag, layerRefinedProductionClassHistogram classes (layerEscapeTagBefore tag)))

def layerRefinedProductionCanonicalClasses (cap : Nat)
    (classes : LayerRefinedProductionClasses) : LayerRefinedProductionClasses :=
  layerRefinedProductionDropZeroClasses (layerRefinedProductionRawCanonicalClasses cap classes)

def layerRefinedProductionCanonicalClassKey (cap : Nat) (key : LayerRefinedProductionClassKey) :
    LayerRefinedProductionClassKey := (layerRefinedProductionCanonicalClasses cap key.fst, key.snd)

def layerRefinedProductionDegreeCellListing (targets : Nat) (oldShot eligible : Bool) :
    FiniteListing (LayerRefinedProductionDegreeCell targets oldShot eligible) :=
  computableSubtypeListing (productListing (finListing (targets + 1)) boolListing) _

abbrev LayerRefinedProductionDegreeRow (total targets : Nat) (oldShot eligible : Bool) :=
  NumericPopulationRow total (layerRefinedProductionDegreeCellListing targets oldShot eligible)

def layerRefinedProductionDegreeRowClasses (oldDegree : Nat) (total targets : Nat)
    (oldShot eligible : Bool) (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) :
    List ((Nat × Bool) × Nat) :=
  (layerRefinedProductionDegreeCellListing targets oldShot eligible).elements.map
    (fun cell => (layerRefinedProductionDegreeCellClass oldDegree oldShot cell, (row.val cell).val))

def layerRefinedProductionDegreeRowShots (total targets : Nat) (oldShot eligible : Bool)
    (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) : Nat :=
  ((layerRefinedProductionDegreeCellListing targets oldShot eligible).elements.map
    (fun cell => bitValue cell.val.snd * (row.val cell).val)).sum

def layerOutgoingCellClasses : FiniteListing (Bool × Bool) :=
  productListing boolListing boolListing

section
variable {C : Type u} {F : Type w}
noncomputable def levelPhysicalNodeListing (cones : FiniteListing C) (frees : FiniteListing F)
    (ret : Option F) : FiniteListing {v : Sum C F // LevelPhysicalNode ret v} :=
  subtypeListing (sumListing cones frees) (LevelPhysicalNode ret)

noncomputable def levelNonReturnDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (f : F) : Nat :=
  selectionSize (levelPhysicalNodeListing cones frees ret).elements (fun v => data.freeEdges f v.val)

def LevelFreeEscapeRule (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (escape : F → Bool) : Prop :=
  ∀ f, levelNonReturnDegree cones frees data ret f = 0 → escape f = true

abbrev FixedFocusEscapeAssembly (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :=
  {pair : FixedFocusLevelAssembly forest allowed ret × (F → Bool) //
    LevelFreeEscapeRule cones frees pair.1.val.val ret pair.2}

noncomputable def levelFreeBaseDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) (f : F) : Nat :=
  bipartiteOutDegree (optionListing (levelPhysicalNodeListing cones frees ret))
    (levelFreePhysicalEdges data escape ret) f

noncomputable def fullLayerDepth (cones : FiniteListing C) (frees : FiniteListing F) : Nat :=
  (optionListing (sumListing cones frees)).elements.length

def FullLayerPositionSpec (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C)
    (position : Sum C F → Fin (fullLayerDepth cones frees + 1)) : Prop :=
  (∀ v, 0 < (position v).val) ∧
    (∀ a c, forest.val a = some c → (position (.inl a)).val < (position (.inl c)).val)

abbrev FullLayerPosition (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) :=
  {position : Sum C F → Fin (fullLayerDepth cones frees + 1) //
    FullLayerPositionSpec cones frees forest position}


noncomputable def layerPlacedNodeListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : FiniteListing (LayerPlacedNode plan) :=
  subtypeListing (sumListing cones frees) (fun v => 0 < plan.position v)

noncomputable def fullLayerPositionPlan (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F)
    (position : FullLayerPosition cones frees forest) : LayerPrefixPlan C F where
  focus := forest.val
  acyclic := forest.property
  position := fun v => (position.val v).val
  depth := fullLayerDepth cones frees
  bounded := fun v => by have bound := (position.val v).isLt; omega
  ret := ret
  focusEarlier := fun a c edge _ => ⟨position.property.1 (.inl a), position.property.2 a c edge⟩

def fullLayerRawAssemblyData (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F)
    (position : FullLayerPosition cones frees forest)
    (E : Option (LayerPlacedNode (fullLayerPositionPlan cones frees forest ret position)) →
      Option (LayerPlacedNode (fullLayerPositionPlan cones frees forest ret position)) → Prop) :
    LevelAssemblyData C F where
  focus := forest.val
  freeEdges := fun f v => E (some ⟨.inr f, position.property.1 (.inr f)⟩)
    (some ⟨v, position.property.1 v⟩)
  direct := fun v => E none (some ⟨v, position.property.1 v⟩)


abbrev LevelFreeEscapeBits (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) :=
  {escape : F → Bool // LevelFreeEscapeRule cones frees data ret escape}

end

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
variable {V : Type u} {W : Type w} {U : Type z}
def LabelIso.trans (first : LabelIso V W) (second : LabelIso W U) : LabelIso V U where
  forward := fun v => second.forward (first.forward v)
  backward := fun v => first.backward (second.backward v)
  left_inverse := by
    intro v
    rw [second.left_inverse, first.left_inverse]
  right_inverse := by
    intro v
    rw [first.right_inverse, second.right_inverse]

theorem transport_forest_composition (first : LabelIso V W) (second : LabelIso W U)
    (forest : RootedFocusForest V) :
    transportForest (first.trans second) forest = transportForest second (transportForest first forest) := by sorry

end

section
variable {C : Type u}
def focusShapeSetoid (C : Type u) : Setoid (RootedFocusForest C) where
  r first second := ∃ labels : LabelIso C C, transportForest labels first = second
  iseqv := {
    refl := fun forest => ⟨LabelIso.identity C, transport_forest_identity forest⟩
    symm := by
      rintro first second ⟨labels, carried⟩
      exact ⟨labels.symm, focus_transport_reverse labels first second carried⟩
    trans := by
      rintro first second third ⟨left, firstImage⟩ ⟨right, secondImage⟩
      exact ⟨left.trans right, (transport_forest_composition left right first).trans
        ((congrArg (transportForest right) firstImage).trans secondImage)⟩
  }

abbrev UnlabeledFocusShape (C : Type u) := Quotient (focusShapeSetoid C)

def focusShapeClass (forest : RootedFocusForest C) : UnlabeledFocusShape C := Quotient.mk _ forest

noncomputable def focusOrbitTag (forest : RootedFocusForest C) : UnlabeledFocusShape C × (C → Bool × Bool) :=
  (focusShapeClass forest, focusChartTag forest)

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
def CoreMarkedFrameFiber {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) :=
  {graph : CanonicalInflationFiber frame //
    ∀ a, core.marks (frame.label a) → T1T2Collapse graph.val.val a}


def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

abbrev CorePopulations (core : MarkedStrongState.{u}) (added : Nat) :=
  {q // CanonicalInflatablePosition core q} → Fin (added+1)


theorem core_positions_finite (core : MarkedStrongState.{u}) :
    Finite {q // CanonicalInflatablePosition core q} := by sorry

def populationProduct {A : Type u} [Finite A] {R : Type v} [CommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∏ a, weight a

def coreMultinomial (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (counts : CorePopulations core extras.elements.length) : Nat :=
  letI := core_positions_finite core
  if ∃ tag : A → {q // CanonicalInflatablePosition core q},
      ∀ q, Nat.card {a : A // tag a = q} = (counts q).val then
    extras.elements.length.factorial / populationProduct (fun q => (counts q).val.factorial)
  else 0


def coreExtraCount (core : MarkedStrongState.{u}) {added : Nat} (counts : CorePopulations core added)
    (q : core.carrier) : Nat :=
  if position : CanonicalInflatablePosition core q then (counts ⟨q, position⟩).val else 0


def corePointedCount (size : Nat) : Nat :=
  Nat.casesOn size 0 (fun n => Nat.card (StrongRootedGraph (Fin (n+1)) ⟨0, Nat.zero_lt_succ n⟩))


def coreCellFactor (size degree : Nat) : Nat := corePointedCount size * (2^size-1)^degree


def CoreMarkedUnframedFiber (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : Loopless core.relation) (shape : CoreSelfcoreShape core) :=
  {graph : CanonicalInflationUnframedGraphs core extras loopless shape //
    (canonicalInflationLabeledState core extras graph.val).AllMarksValid}


def somewhere (n : Nat) : Nat := Nat.card (SomewhereStrongGraph (Fin n))

theorem focus_shape_finite {C : Type u} (cones : FiniteListing C)
    (shape : RootedFocusForest C) (tag : C → Bool × Bool) : Finite (FocusMarkedShapeFamily shape tag) := by sorry

def focusFreeProfile {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) : List (Nat × Bool) :=
  frees.elements.map (fun f => (levelFreeBaseDegree cones frees data escape ret f,
    ret.elim false (fun r => decide (data.freeEdges f (.inr r)))))


theorem focus_assemblies_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :
    Finite (FixedFocusEscapeAssembly cones frees forest allowed ret) := by sorry

def focusAssemblyKey {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : LevelAssemblyOrbitKey C where
  up := fun c => data.focus c = none
  directSize := selectionSize (sumListing cones frees).elements data.direct
  returnIndegree := ret.elim 0 (fun r => selectionSize frees.elements (fun f => data.freeEdges f (.inr r)))
  returnDirect := ret.elim false (fun r => decide (data.direct (.inr r)))


def focusAssemblyMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  letI := focus_assemblies_finite cones frees forest allowed ret
  populationSum (fun assembly : FixedFocusEscapeAssembly cones frees forest allowed ret =>
    weight (focusAssemblyKey cones frees assembly.val.1.val.val ret,
      focusFreeProfile cones frees assembly.val.1.val.val assembly.val.2 ret))


def focusShapeMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (shape : RootedFocusForest C) (tag : C → Bool × Bool) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  letI := focus_shape_finite cones shape tag
  populationSum (fun forest : FocusMarkedShapeFamily shape tag =>
    focusAssemblyMass cones frees forest.val allowed ret weight)


abbrev FocusAutomorphisms {C : Type u} (shape : RootedFocusForest C) :=
  {labels : LabelIso C C // FocusForestAutomorphism shape labels}


def focusMultiplicity {C : Type u} (shape : RootedFocusForest C) : Nat :=
  populationProduct (fun color : Bool × Bool =>
    (Nat.card {c // focusChartTag shape c = color}).factorial) / Nat.card (FocusAutomorphisms shape)

theorem focus_images_finite {C : Type u} (cones : FiniteListing C) :
    Finite (FiniteTagImage (@focusOrbitTag C)) := by sorry

def focusCompressedMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  letI := focus_images_finite cones
  populationSum (fun image : FiniteTagImage (@focusOrbitTag C) =>
    let forest := finiteTagImageRepresentative (@focusOrbitTag C) image
    focusMultiplicity forest * focusAssemblyMass cones frees forest allowed ret weight)


theorem focus_forests_finite {C : Type u} (cones : FiniteListing C) : Finite (RootedFocusForest C) := by sorry

def focusWholeMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  letI := focus_forests_finite cones
  populationSum (fun forest : RootedFocusForest C => focusAssemblyMass cones frees forest allowed ret weight)


def focusPortalFactor {C : Type u} (up portals : C → Prop) (inside outside : Nat) : Nat :=
  let upCount := Nat.card {c // up c}
  let otherCount := Nat.card {c // ¬ up c}
  let upForced := Nat.card {c : {c // up c} // portals c.val}
  let otherForced := Nat.card {c : {c // ¬ up c} // portals c.val}
  (if upForced ≤ inside then (upCount-upForced).choose (inside-upForced) else 0) *
    (if otherForced ≤ outside then (otherCount-otherForced).choose (outside-otherForced) else 0)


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


abbrev TowerGraphs (C : Type u) (header : C) (marks : C → Prop) :=
  {graph : StrongRootedGraph C header // TowerPhysicalJointCore graph.val header marks}


theorem tower_graphs_finite {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    Finite (TowerGraphs C header marks) := by sorry

def towerGraphMass {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (weight : (C → C → Prop) → Int) : Int :=
  letI := tower_graphs_finite vertices header marks
  populationSum (fun graph : TowerGraphs C header marks => weight graph.val.val)


abbrev TowerTrees {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :=
  MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks none


theorem tower_trees_finite {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    Finite (TowerTrees vertices header marks) := by sorry

def towerGraph {C : Type u} (vertices : FiniteListing C) {header : C} {marks : C → Prop}
    (tree : TowerTrees vertices header marks) : C → C → Prop :=
  markedTowerPhysicalTreeRelation
    (markedTowerFinitePhysicalCodesDecode (2*vertices.elements.length+1) vertices tree.val)

def towerTreeMass {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (weight : (C → C → Prop) → Int) : Int :=
  letI := tower_trees_finite vertices header marks
  populationSum (fun tree : TowerTrees vertices header marks => weight (towerGraph vertices tree))


inductive TowerDepth : {C : Type u} → MarkedTowerPhysicalTreeCode C → Nat → Prop where
  | node {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
      (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
      (children : ∀ q, MarkedTowerPhysicalCellFat frame q →
        MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
      {fuel : Nat} (nested : ∀ q fat, TowerDepth (children q fat) fuel) :
      TowerDepth (.node frame sources children) (fuel+1)


structure TowerPopulationSpecification : Prop where
  localGrammar : ∀ {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop),
    MarkedTowerPhysicalTreeBodyAdmissible code → MarkedTowerPhysicalTreeFaithfulReturns code →
    markedTowerPhysicalTreePins code header marks →
    (TowerPhysicalJointCore (markedTowerPhysicalTreeRelation code) header marks ↔
      MarkedTowerPhysicalTreeNativeLevels code marks none ∧ MarkedTowerPhysicalTreeIndependentCoreCells code marks)
  decode : ∀ {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop),
    ∃ decoder : TowerTrees vertices header marks → TowerGraphs C header marks,
      (∀ tree, (decoder tree).val.val=towerGraph vertices tree) ∧ Function.Bijective decoder
  arbitrary : ∀ {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop),
    MarkedTowerPhysicalTreeBodyAdmissible code → MarkedTowerPhysicalTreeFaithfulReturns code →
    markedTowerPhysicalTreePins code header marks → MarkedTowerPhysicalTreeNativeLevels code marks none →
    MarkedTowerPhysicalTreeIndependentCoreCells code marks →
      TowerDepth code (2*vertices.elements.length+1) ∧
      ∃ tree : TowerTrees vertices header marks, towerGraph vertices tree=markedTowerPhysicalTreeRelation code
  weighted : ∀ {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (weight : (C → C → Prop) → Int),
    towerTreeMass vertices header marks weight=towerGraphMass vertices header marks weight
  count : ∀ {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop),
    Nat.card (TowerTrees vertices header marks)=Nat.card (TowerGraphs C header marks)

def LiftEscapeChoices (F : Type v) (internal : F → Nat) (chosen : Nat) :=
  {escape : F → Bool // (∀ f, internal f = 0 → escape f = true) ∧
    Nat.card {f // escape f = true} = chosen}


def coverageRows (rows free mandatory : Nat) : Int :=
  ∑ z ∈ Finset.range (rows+1), (-1 : Int)^(rows-z) * (rows.choose z : Int) *
    (2^(z*free) : Nat) * ((2^z-1)^mandatory : Nat)


def flatStrongCount (n : Nat) : Nat :=
  Nat.card {E : Option (Fin n) → Option (Fin n) → Prop //
    Strong E ∧ Acyclic (deleteVertex E none) ∧ Loopless E}


def dagPopulation (n sources sinks : Nat) :=
  {graph : DAGraph (Fin n) // Nat.card {v // Source graph.val v} = sources ∧
    Nat.card {v // Sink graph.val v} = sinks}


def coverageCount (rows free mandatory : Nat) : Nat :=
  Nat.card {E : Fin rows → Sum (Fin free) (Fin mandatory) → Prop //
    (∀ row, ∃ column, E row column) ∧ ∀ column, ∃ row, E row (.inr column)}


def coverageTargets (rows mandatory free : Nat) : Int :=
  ∑ v ∈ Finset.range (mandatory+1), (-1 : Int)^(mandatory-v) *
    (mandatory.choose v : Int) * ((2^(v+free)-1)^rows : Nat)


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


abbrev GammaNode := Nat × List Nat


def gammaPeriod {V : Type} (action : LabelIso V V) (orbit : PermutationOrbit action) : Nat :=
  Nat.card {v : V // permutationOrbitOf action v = orbit}


abbrev GammaChoice (V : Type) := (root : V) × ({v : V // v ≠ root} → Prop)

def gammaExcluded {V : Type} (choice : GammaChoice V) (v : V) : Prop :=
  ∃ w : {v : V // v ≠ choice.fst}, w.val = v ∧ ¬ choice.snd w


def gammaParentWeight (parent : GammaNode) (childPeriod : Nat) : Nat :=
  if childPeriod % parent.fst = 0 then
    parent.fst * (2 ^ (parent.snd.map (fun d => Nat.gcd d (childPeriod / parent.fst))).sum - 1)
  else 0


def gammaTreeWeight {V : Type} [Finite V] (nodes : V → GammaNode)
    (root : V) (parent : V → V) : Nat :=
  populationProduct (fun child : {v : V // v ≠ root} =>
    gammaParentWeight (nodes (parent child.val)) (nodes child.val).fst)


abbrev GammaTree (V : Type) (root : V) (allowed : V → Prop) :=
  {parent : V → V // parent root = root ∧
    Acyclic (fun a b => b ≠ root ∧ a = parent b) ∧
    Flow (fun a b => b ≠ root ∧ a = parent b) root ∧
    ∀ child, child ≠ root → allowed (parent child)}


def gammaTreeSum {V : Type} [Finite V] (nodes : V → GammaNode)
    (root : V) (allowed : V → Prop) : Nat :=
  populationSum (fun tree : GammaTree V root allowed => gammaTreeWeight nodes root tree.val)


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


abbrev GammaFixedGraph {V : Type} (action : LabelIso V V) :=
  {graph : SomewhereStrongGraph V // PermutationInvariant action graph.val.val}


def gammaCrossingFactor {V : Type} (action : LabelIso V V)
    (gamma : PermutationOrbit action → List Nat) (graph : GammaFixedGraph action)
    (orbit : PermutationOrbit (action.product action)) : Nat :=
  let pair := permutationOrbitRepresentative (action.product action) orbit
  let first := permutationOrbitOf action pair.fst
  if pair.fst = pair.snd then 1 else if graph.val.val.val pair.fst pair.snd then
    2 ^ ((gamma first).map (fun d => Nat.gcd d
      (gammaPeriod (action.product action) orbit / gammaPeriod action first))).sum - 1
  else 1


def gammaPartitionWord {I : Type} (cycles : FiniteListing I) (nodes : I → GammaNode)
    (partition : Setoid I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) :
    List GammaNode :=
  (quotientListing cycles partition).elements.map (fun block =>
    electionT2PhysicalChoiceReturnedKey (partitionBlockListing cycles partition block)
      (fun v => nodes v.val) (choices block))


def markedShot (rows mandatory free hits only : Nat) : Int :=
  (rows.choose hits : Int) * (hits.choose only : Int) * coverageTargets (rows-only) mandatory free

def markedDagTable : Nat → Nat → Nat → Nat → Nat → Int
  | 0, _, _, _, _ => 0
  | n+1, sources, sinks, degree, only =>
      if sources=0 ∨ sinks=0 ∨ n+1<sources ∨ n+1<sinks ∨ n+1<degree ∨ n+1<only ∨ degree<only then 0 else
      if degree=0 then dagTable n (sources-1) (sinks-1) else
      if n+1≤sources then 0 else ((n.choose sources : Nat) : Int) *
        ∑ lowerSources ∈ Finset.range (n+1-sources+1),
        ∑ lowerSinks ∈ Finset.range (n+1-sources+1),
        ∑ lowerDegree ∈ Finset.range (n+1-sources+1),
        ∑ lowerOnly ∈ Finset.range (n+1-sources+1),
          markedDagTable (n+1-sources) lowerSources lowerSinks lowerDegree lowerOnly *
          ∑ isolated ∈ Finset.range (sources+1), (sources.choose isolated : Int) *
          ∑ hits ∈ Finset.range (sources+1), ∑ monopolies ∈ Finset.range (sources+1),
            (if lowerDegree=0 → 0<hits then markedShot (sources-isolated)
              (lowerSources-(if lowerDegree=0 then 1 else 0))
              ((n+1-sources-1)-(lowerSources-(if lowerDegree=0 then 1 else 0))) hits monopolies else 0) *
            (if isolated+lowerSinks=sinks ∧ hits+lowerDegree=degree ∧ monopolies+lowerOnly=only then 1 else 0)
termination_by n => n
decreasing_by all_goals omega


def markedSourceChoice (n sources indegree degree : Nat) (hit only : Bool) : Nat :=
  if only = (hit && decide (degree=1)) ∧ (indegree=0 → hit=true) ∧
      hit.toNat + (sources-(if indegree=0 then 1 else 0)) ≤ degree then
    ((n-1)-(sources-(if indegree=0 then 1 else 0))).choose
      ((degree-hit.toNat)-(sources-(if indegree=0 then 1 else 0))) else 0


def markedSourceTable (n degree sinks indegree : Nat) (hit : Bool) (only : Nat) (sole : Bool) : Int :=
  Nat.casesOn n 0 (fun prior => Nat.casesOn prior 0 (fun m =>
    ∑ sources ∈ Finset.range (m+2), markedDagTable (m+1) sources sinks indegree only *
      (markedSourceChoice (m+1) sources indegree degree hit sole : Int)))


def sinkCard {V : Type} (E : V → V → Prop) : Nat := Nat.card {v // Sink E v}

def singleSourcePopulation (n degree sinks : Nat) :=
  {graph : FixedSingleSourceDAG (Fin n) //
    Nat.card {v // graph.val.val (.inl ()) v} = degree ∧ sinkCard graph.val.val = sinks}

def monopolyCard {V : Type} (E : V → V → Prop) (r : V) : Nat := Nat.card {v // OnlyOutputNeighbor E r v}


def sourceCard {V : Type} (E : V → V → Prop) : Nat := Nat.card {v // Source E v}

def incomingCard {V : Type} (E : V → V → Prop) (r : V) : Nat := Nat.card {v // E v r}

def markedDagPopulation (n sources sinks degree only : Nat) :=
  {graph : {graph : DAGraph (Option (Fin n)) // Sink graph.val none} //
    sourceCard graph.val.val = sources ∧ sinkCard graph.val.val = sinks ∧
    incomingCard graph.val.val none = degree ∧ monopolyCard graph.val.val none = only}

def sourceDegreeChoice (n sources degree : Nat) : Nat :=
  if sources ≤ degree then (n-sources).choose (degree-sources) else 0

def singleSourceTable (n degree sinks : Nat) : Int :=
  Nat.casesOn n 0 (fun prior => Nat.casesOn prior
    (if degree=0 ∧ sinks=1 then 1 else 0) (fun m =>
      ∑ sources ∈ Finset.range (m+2), dagTable (m+1) sources sinks *
        (sourceDegreeChoice (m+1) sources degree : Int)))


def markedSourcePopulation (n degree sinks indegree : Nat) (hit : Bool) (only : Nat) (sole : Bool) :=
  {graph : FixedSourceMarkedSinkDAG (Option (Fin n)) none //
    Nat.card {v // graph.val.val.val (.inl ()) v} = degree ∧ sinkCard graph.val.val.val = sinks ∧
    incomingCard (fun a b => graph.val.val.val (.inr a) (.inr b)) none = indegree ∧
    decide (graph.val.val.val (.inl ()) (.inr none)) = hit ∧
    monopolyCard (fun a b => graph.val.val.val (.inr a) (.inr b)) none = only ∧
    decide (OnlyOutputNeighbor graph.val.val.val (.inr none) (.inl ())) = sole}


structure RefinedDagSpecification : Prop where
  single : ∀ n degree sinks, singleSourceTable (n+1) degree sinks =
    (Nat.card (singleSourcePopulation n degree sinks) : Int)
  marked : ∀ n sources sinks degree only, markedDagTable (n+1) sources sinks degree only =
    (Nat.card (markedDagPopulation n sources sinks degree only) : Int)
  combined : ∀ n degree sinks indegree hit only sole,
    markedSourceTable (n+2) degree sinks indegree hit only sole =
      (Nat.card (markedSourcePopulation n degree sinks indegree hit only sole) : Int)
  empty : ∀ degree sinks indegree hit only sole,
    singleSourceTable 0 degree sinks = 0 ∧ markedSourceTable 0 degree sinks indegree hit only sole = 0 ∧
      markedSourceTable 1 degree sinks indegree hit only sole = 0
  nonnegative : ∀ n sources sinks degree indegree hit only sole,
    0 ≤ singleSourceTable n degree sinks ∧ 0 ≤ markedDagTable n sources sinks degree only ∧
      0 ≤ markedSourceTable n degree sinks indegree hit only sole

def moment (n s : Nat) : Nat :=
  Nat.card (RootSubsetGraph (Fin n) (fun h => h.val < s))

abbrev GroupedMassChoice (weights : List Nat) :=
  ∀ w : MassValueClass weights, Fin (weights.count w.val+1)

def groupedMassExpansion (weights : List Nat) (counts : GroupedMassChoice weights) : List Nat :=
  expandMassHistogram (massValueClassListing weights).elements Subtype.val (fun w => (counts w).val)

instance grouped_mass_choices_finite (weights : List Nat) : Finite (GroupedMassChoice weights) := by sorry

instance grouped_mass_classes_finite (weights : List Nat) : Finite (MassValueClass weights) := by sorry

def groupedMassMultiplicity (weights : List Nat) (counts : GroupedMassChoice weights) : Int :=
  populationProduct (fun w : MassValueClass weights => ((weights.count w.val).choose (counts w).val : Int))


def groupedMassPairEvaluation (weights : List Nat) (value : List Nat → List Nat → Int) : Int :=
  populationSum (fun counts : GroupedMassChoice weights =>
    let selected := sortedMassList (groupedMassExpansion weights counts)
    groupedMassMultiplicity weights counts*value selected (compactMassRemainder weights selected))

def groupedMassMoment (weights : List Nat) (counts : GroupedMassChoice weights) (weight : Nat → Nat) : Nat :=
  populationSum (fun w : MassValueClass weights => (counts w).val*weight w.val)


def groupedProtectedMassFactor (root : Nat) (weights : List Nat) (counts : GroupedMassChoice weights) : Int :=
  (-1 : Int)^(weights.length-groupedMassMoment weights counts (fun _ => 1)) *
    ((if weights.length=0 then 1 else (2^root-1) *
      ((2^root-1)+groupedMassMoment weights counts (fun w => 2^w-1))^(weights.length-1) *
        2^(groupedMassMoment weights counts id) : Nat) : Int)


def groupedProtectedMassKernel (root : Nat) (weights : List Nat) (total : Nat) : Int :=
  populationSum (fun counts : GroupedMassChoice weights => groupedMassMultiplicity weights counts *
    (if root+groupedMassMoment weights counts id=total then groupedProtectedMassFactor root weights counts else 0))

def groupedMassFactor (weights : List Nat) (counts : GroupedMassChoice weights) : Int :=
  (-1 : Int)^(weights.length-groupedMassMoment weights counts (fun _ => 1)) *
    ((if weights.length=1 then groupedMassMoment weights counts (fun _ => 1) else
      groupedMassMoment weights counts (fun w => 2^w-1)^(weights.length-2) *
        groupedMassMoment weights counts (fun w => (2^w-1)*2^(groupedMassMoment weights counts id-w)) : Nat) : Int)


def groupedMassKernel (weights : List Nat) (total : Nat) : Int :=
  populationSum (fun counts : GroupedMassChoice weights => groupedMassMultiplicity weights counts *
    (if groupedMassMoment weights counts id=total then groupedMassFactor weights counts else 0))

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

abbrev ClosedFanLookup := ∀ (V : Type) [Finite V], (V → Nat) → V → V → V → Nat


structure TerminalSpecification : Prop where
  structureTheorem : ∀ n (E : Fin n → Fin n → Prop) a b, TwoRootTerminal E a b →
    ExactlyOnePredecessor E a ∧ ExactlyOnePredecessor E b ∧
    (∀ v, v ≠ a → v ≠ b → ExactlyTwoPredecessors E v) ∧ (∀ root, T1T2Collapse E root)
  count : ∀ n (a b : Fin n), b ≠ a →
    Nat.card {E : Fin n → Fin n → Prop // TwoRootTerminal E a b} =
      (n-2).factorial * 3^(n-2)


abbrev RecursiveLevelLookup := ∀ parentSize marks children : Nat, ∀ returned : Bool,
  LevelFiniteRefinedKey parentSize children → Nat


theorem recursive_signatures_finite (bound cones : Nat) : Finite (LevelSlotSignatureWord bound cones) := by sorry

def recursiveSlotLabelWeight (marks children fillers : Nat) (present : Bool) (signature : LevelSlotSignature) : Nat :=
  let m := signature.markCount
  let x := signature.childCount
  let z := levelSlotSignatureFiller signature
  if m+x+bitValue signature.absorbed≤signature.size ∧ (!signature.absorbed || present)=true then
    Binomial marks m * Binomial children x * Binomial fillers z *
      LevelSlotRootColor.casesOn signature.rootColor m x z else 0

def recursiveSequentialLabels (marks children fillers : Nat) (present : Bool) (signatures : List LevelSlotSignature) : Nat :=
  List.rec (fun _ _ _ => 1)
    (fun signature _ prior a b c => recursiveSlotLabelWeight a b c present signature *
      prior (a-signature.markCount) (b-signature.childCount) (c-levelSlotSignatureFiller signature))
    signatures marks children fillers

def recursiveCompleteLabels (marks children fillers : Nat) (present : Bool) (signatures : List LevelSlotSignature) : Nat :=
  if levelSlotSignatureBudgetGuard marks children present signatures=true then
    recursiveSequentialLabels marks children fillers present signatures else 0

abbrev ScalarPlainLookup (C : Type u) := LayerPlainProductionCacheData C → (Nat×Nat×Bool) → Int

def scalarCells : FiniteListing (Bool×Bool) :=
  ⟨[(false,false),(false,true),(true,false),(true,true)],by decide,by
    rintro ⟨first,second⟩
    cases first <;> cases second <;> simp⟩

theorem scalar_four_rows_finite (total : Nat) : Finite (NumericPopulationRow total scalarCells) := by sorry

def scalarPickerCell (kind : LayerConePickerKind) (base : Nat×Nat×Nat)
    (observe : (Nat×Nat×Nat) → Int) : Int :=
  let unrestricted := observe (layerConePickerKeyAdd base (1,0,0)) +
    observe (layerConePickerKeyAdd base (1,0,1))
  LayerConePickerKind.casesOn kind unrestricted (unrestricted-observe base)
    (unrestricted-observe (layerConePickerKeyAdd base (0,1,0))-
      observe (layerConePickerKeyAdd base (0,1,1)))


def scalarPickerFold (kinds : List LayerConePickerKind) (observe : (Nat×Nat×Nat) → Int) : Int :=
  List.rec (fun value => value (0,0,0))
    (fun kind _ prior value => prior (fun base => scalarPickerCell kind base value)) kinds observe

def scalarPacketTransition (plain single late : Nat) (returnPresent : Bool)
    (fresh : LayerFreshPacketCounts) (observe : LayerPlainRegimeSummary → Int) : Int :=
  scalarPickerFold (List.replicate plain .plain ++ List.replicate single .single ++ List.replicate late .late)
    (fun cone =>
      let continuation := fun ret => AlternatingSign (layerFreshPacketPinned fresh) *
        observe (layerPlainPacketSummary cone fresh (layerReturnPacketPrevious ret)
          (layerReturnPacketOlder ret) ret.snd.snd)
      if returnPresent then scalarPickerCell .late (0,0,0) continuation else continuation (0,0,0))

def scalarIncomingMass {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (observe : LayerPlainRegimeSummary → Int) : Int :=
  let kinds := layerPlainProductionCacheConeKinds cones focus cache chosen
  letI := scalar_four_rows_finite fresh
  populationSum (fun row : NumericPopulationRow fresh scalarCells =>
    (numericSequentialMultinomial fresh (scalarCells.elements.map (fun code => (row.val code).val)) : Int) *
      scalarPacketTransition (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds)
        (layerConePickerKindCount .late kinds) pickedReturn (fun code => (row.val code).val) observe)

def scalarPairCounts {zeroTotal oneTotal : Nat} (first : NumericPopulationVector zeroTotal (Bool×Bool))
    (second : NumericPopulationVector oneTotal (Bool×Bool)) (old : Bool) (cell : Bool×Bool) : Nat :=
  Bool.rec (first cell).val (second cell).val old


def scalarFourRowCoefficient (total targets : Nat) (oldClass eligible : Bool)
    (row : NumericPopulationRow total scalarCells) : Nat :=
  numericColorPopulationCoefficient total scalarCells.elements (fun cell => (row.val cell).val) *
    (scalarCells.elements.map (fun cell => layerNumericPlainCellCoefficient targets oldClass eligible cell ^
      (row.val cell).val)).prod

def scalarClassVectorMass (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (observe : (Bool → Nat) → Nat → Int) : Int :=
  letI := scalar_four_rows_finite (populations false)
  letI := scalar_four_rows_finite (populations true)
  populationSum (fun first : NumericPopulationRow (populations false) scalarCells =>
    populationSum (fun second : NumericPopulationRow (populations true) scalarCells =>
      ((scalarFourRowCoefficient (populations false) targets false eligible first *
        scalarFourRowCoefficient (populations true) targets true eligible second : Nat) : Int) *
      let counts := scalarPairCounts first.val second.val
      observe (fun positive => counts false (positive,false)+counts false (positive,true)+
        counts true (positive,false)+counts true (positive,true))
        (counts false (false,true)+counts false (true,true)+counts true (false,true)+counts true (true,true))))

def scalarVectorClassStep {C : Type u} (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  scalarClassVectorMass (fun positive => if positive then 0 else cache.previousPhysical)
    summary.previousTargets summary.previousReturn (fun previous previousShot =>
      scalarClassVectorMass cache.olderPhysical summary.olderTargets summary.olderReturn (fun older olderShot =>
        layerPlainProductionShiftLookup (summary.direct,previousShot+olderShot,summary.returnDirect != 0) key
          (lookup (layerPlainProductionCacheNext cache chosen fresh (fun flag => previous flag+older flag) pickedReturn))))

def towerScalarRecord {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (record : LayerPlainProductionRecord cones focus cache)
    (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  if layerPlainProductionCacheFirstCheck cones cache=true then
    let transition := layerPlainProductionInitialTransition cones cache chosen fresh pickedReturn
    layerPlainProductionShiftLookup transition.snd key (lookup transition.fst)
  else scalarIncomingMass cones focus cache chosen fresh pickedReturn (fun summary =>
    scalarVectorClassStep cache chosen fresh pickedReturn summary lookup key)

theorem scalar_records_finite {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) : Finite (LayerPlainProductionRecord cones focus cache) := by sorry

def towerScalarStep {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  letI := scalar_records_finite cones focus cache
  populationSum (fun record : LayerPlainProductionRecord cones focus cache =>
    if layerPlainProductionFedRecordCheck cones focus cache record.val=true then
      (Binomial cache.unplacedPhysical record.val.snd.val : Int)*
        towerScalarRecord cones focus cache record lookup key else 0)

def scalarTerminalValue {C : Type u} (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C)
    (key : Nat×Nat×Bool) : Int :=
  if layerPlainProductionCacheTerminalCheck cones cache=true ∧ key=(0,0,false)
    then (layerPlainProductionCacheTerminalWeight cache : Int) else 0

def towerScalarFuel {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (fuel : Nat) : ScalarPlainLookup C :=
  Nat.rec (fun cache key => scalarTerminalValue cones cache key)
    (fun _ prior cache key => scalarTerminalValue cones cache key+towerScalarStep cones focus cache prior key) fuel

def towerScalarValue {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (key : Nat×Nat×Bool) : Int :=
  towerScalarFuel cones focus (layerPlainProductionCacheRemaining cones cache) cache key

def towerMaskedFocus {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (forest : RootedFocusForest C) (allowed up : C → Bool) (physical : Nat)
    (returned : Bool) (key : Nat×Nat×Bool) : Int :=
  if ∀ c, ¬ allowed c=true → ∃ a,forest.val a=some c then
    if (fun c => forest.val c=none)=(fun c => up c=true) then
      towerScalarValue cones forest.val (layerPlainProductionRootCache C physical returned) key else 0 else 0

def towerAllFocus {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (allowed up : C → Bool) (physical : Nat) (returned : Bool) (key : Nat×Nat×Bool) : Int :=
  letI := focus_forests_finite cones
  populationSum (fun forest : RootedFocusForest C => towerMaskedFocus cones forest allowed up physical returned key)

def towerForcedAssembly (cones : Nat) (allowed forced : Fin cones → Bool)
    (physical : Nat) (returned : Bool) (key : Nat×Nat×Bool) : Nat :=
  (populationSum (fun up : Fin cones → Bool => if ∀ c,forced c=true → up c=true then
    towerAllFocus (finListing cones) allowed up physical returned key else 0)).toNat

def towerSlotAssembly {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returned : Bool) (key : Nat×Nat×Bool) : Nat :=
  towerForcedAssembly c
    (fun i => levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)
    (fun i => (signatures i).absorbed) (freeCount-bitValue returned) returned key

def RecursiveOwnSelection {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (assemblyKey : Nat×Nat×Bool) (word : ∀ i, LevelSlotRecursiveKey (signatures i))
    {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) (own : Fin c → Bool) : Prop :=
  (∀ i, (levelFiniteRefinedEntry (word i)).1-bitValue (levelFiniteRefinedEntry (word i)).2=0 → own i=true) ∧
  ((levelRecursiveArithmeticEntry assemblyKey=levelFiniteRefinedEntry target ∧
    ∀ tag : LevelBoundedDegreeShot bound,
      levelRecursiveArithmeticChildren (finListing c).elements (fun i => levelSlotRootChildFlag (signatures i).rootColor)
        (fun i => levelFiniteRefinedEntry (word i)) (fun i => levelFiniteRefinedHistogram (word i)) own
        (tag.1.val,tag.2)=levelFiniteRefinedHistogram target (tag.1.val,tag.2)) ∧
    levelRecursiveArithmeticReturn (finListing c).elements assemblyKey
      (fun i => levelFiniteRefinedReturn (word i))=levelFiniteRefinedReturn target)


def recursiveOwnMass {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (assemblyKey : Nat×Nat×Bool) (word : ∀ i, LevelSlotRecursiveKey (signatures i))
    {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) : Nat :=
  Nat.card {own : Fin c → Bool // RecursiveOwnSelection signatures assemblyKey word target own}

def towerLevelConvolution {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returned : Bool) {bound childBudget : Nat}
    (target : LevelFiniteRefinedKey bound childBudget)
    (coefficients : ∀ i,LevelSlotRecursiveKey (signatures i) → Nat) : Nat :=
  populationSum (fun key : LevelAssemblyFinitePlainKey c freeCount =>
    towerSlotAssembly signatures freeCount returned (levelAssemblyFinitePlainKeyValue key)*
      populationSum (fun word : ∀ i,LevelSlotRecursiveKey (signatures i) =>
        populationProduct (fun i : Fin c => coefficients i (word i))*
          recursiveOwnMass signatures (levelAssemblyFinitePlainKeyValue key) word target))

def towerLevelStratum (parentSize marks children : Nat) (returned : Bool) (cones : Nat)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ word : LevelSlotSignatureWord parentSize cones,
      ∀ i,LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  letI := recursive_signatures_finite parentSize cones
  populationSum (fun word : LevelSlotSignatureWord parentSize cones =>
    recursiveCompleteLabels marks children (parentSize-marks-children-bitValue returned)
      returned (levelSlotSignatureWordList word)*
    towerLevelConvolution (fun i => (word.val i).val)
      (levelSlotRecursiveFreeCount parentSize (fun i => (word.val i).val))
      (levelSlotRecursiveResidualReturn returned (fun i => (word.val i).val)) target (coefficients word))/cones.factorial

def towerLevelOuter (parentSize marks children : Nat) (returned : Bool)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ cones : Fin (parentSize+1),∀ word : LevelSlotSignatureWord parentSize cones.val,
      ∀ i,LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  populationSum (fun cones : Fin (parentSize+1) =>
    towerLevelStratum parentSize marks children returned cones.val target (coefficients cones))

def towerLevelStep (prior : RecursiveLevelLookup) : RecursiveLevelLookup :=
  fun parentSize marks children returned target => if marks+children+bitValue returned≤parentSize then
    towerLevelOuter parentSize marks children returned target (fun _ word i key =>
      prior ((word.val i).val.size-1) (levelSlotRecursiveMarkBudget (word.val i).val)
        (levelSlotRecursiveChildBudget (word.val i).val) (word.val i).val.absorbed key) else 0

def towerLevelFuel (fuel : Nat) : RecursiveLevelLookup :=
  Nat.rec (fun _ _ _ _ _ => 0) (fun _ prior => towerLevelStep prior) fuel

def towerLevelMarginal (dimension marks children : Nat) (returned : Bool)
    (selected : LevelFiniteRefinedKey dimension children → Bool) : Nat :=
  populationSum (fun key : LevelFiniteRefinedKey dimension children =>
    if selected key then towerLevelFuel (dimension+1) dimension marks children returned key else 0)


def recursiveChildHistogram {dimension children : Nat} (word : LevelChildDegreeWord dimension children)
    (tag : LevelBoundedDegreeShot dimension) : Nat := Nat.card {child : Fin children // word child=tag}

def recursiveChildReturnCheck {dimension children : Nat} (word : LevelChildDegreeWord dimension children)
    (returnIn : Nat) (key : LevelFiniteRefinedKey dimension children) : Bool :=
  decide ((∀ tag, levelFiniteFullChildHistogram key tag=recursiveChildHistogram word tag) ∧ key.2.2.val=returnIn)

def recursiveWordMultiplicity {dimension children : Nat} (word : LevelChildDegreeWord dimension children) : Nat :=
  Nat.card {candidate : LevelChildDegreeWord dimension children //
    ∀ tag, recursiveChildHistogram candidate tag=recursiveChildHistogram word tag}

def towerNamedCoefficient (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (returnIn : Nat) : Nat :=
  towerLevelMarginal dimension marks children returned (recursiveChildReturnCheck word returnIn)/recursiveWordMultiplicity word

def towerRootLevelCoefficient (vertices children marks : Nat) (degrees : Fin children → Fin (vertices-1+1)) : Nat :=
  if vertices=0 then 0 else towerNamedCoefficient (vertices-1) marks children false (fun child => (degrees child,false)) 0

def towerLevelValue (dimension marks children : Nat) (returned : Bool)
    (target : LevelFiniteRefinedKey dimension children) : Nat :=
  towerLevelFuel (dimension+1) dimension marks children returned target

theorem tower_return_vertex_bound (dimension marks children : Nat) :
    0 < levelNumericInputPopulation dimension marks children true (.inl true) := by sorry

def towerLevelReturn (dimension marks children : Nat) (returned : Bool) :
    Option (LevelNumericInputVertex dimension marks children returned) :=
  Bool.rec (motive := fun flag => Option (LevelNumericInputVertex dimension marks children flag))
    none (some ⟨.inl true,⟨0,tower_return_vertex_bound dimension marks children⟩⟩) returned


abbrev TowerLevelGraph (dimension marks children : Nat) (returned : Bool) :=
  LevelMarkedFlatGraph (LevelNumericInputVertex dimension marks children returned)
    (levelNumericInputEntry dimension marks children returned)
    (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
    (towerLevelReturn dimension marks children returned)


theorem layer_assignments_finite {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V)
    (profiles : V → LayerIncomingProfile C F) :
    Finite {regimes : V → LayerIncomingRegime // LayerRegimeAssignmentEnabled profiles regimes} := by sorry

theorem layer_assemblies_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :
    Finite (FixedFocusLevelAssembly forest allowed ret) := by sorry

def layerAssemblyMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyData C F → Int) : Int :=
  letI := layer_assemblies_finite cones frees forest allowed ret
  populationSum (fun assembly : FixedFocusLevelAssembly forest allowed ret => weight assembly.val.val)


theorem layer_good_finite {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V)
    (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F) :
    Finite {config : LayerIncomingConfiguration profiles // LayerConfigurationGood profiles config} := by sorry

def layerGoodMass {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int) : Int :=
  letI := layer_good_finite vertices frees profiles
  populationSum (fun config : {config : LayerIncomingConfiguration profiles // LayerConfigurationGood profiles config} =>
    weight config.val)


theorem layer_positions_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) : Finite (FullLayerPosition cones frees forest) := by sorry

theorem layer_regimes_finite : Finite LayerIncomingRegime := by sorry

theorem layer_prefix_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : Finite {graph : LayerPrefixGraphFamily plan // LayerPrefixGraphGood plan graph.val} := by sorry

def layerPrefixMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) : Int :=
  letI := layer_prefix_finite cones frees plan
  populationSum (fun graph : {graph : LayerPrefixGraphFamily plan // LayerPrefixGraphGood plan graph.val} =>
    weight graph.val.val)


def layerRowAllowed {C : Type u} {F : Type v} (profile : LayerIncomingProfile C F)
    (regime : LayerIncomingRegime) (f : F) : Prop :=
  profile.eligibleFrees f ∧ LayerIncomingRegime.casesOn (motive := fun _ => Prop) regime
    False (fun _ => True) (fun _ => ¬ profile.previousFrees f) False


abbrev LayerSourceRows {C : Type u} {F : Type v} {V : Type w}
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime) :=
  ∀ f, {target : V // layerRowAllowed (profiles target) (regimes target) f} → Prop


def layerDirectBit (regime : LayerIncomingRegime) : Bool :=
  LayerIncomingRegime.casesOn (motive := fun _ => Bool) regime true id id false

def layerSourceColumns {C : Type u} {F : Type v} {V : Type w}
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime)
    (rows : LayerSourceRows profiles regimes) : LayerIncomingConfiguration profiles :=
  fun target => ⟨⟨layerDirectBit (regimes target),
    fun f => ∃ member : layerRowAllowed (profiles target) (regimes target) f, rows f ⟨target, member⟩⟩,
    fun _ edge => edge.1.1⟩


def closedTowerChildren (plain marks : Nat) : List MarkedTowerNumericChildRow :=
  (List.range (plain+marks+1)).flatMap (fun size =>
    (List.range (marks+1)).flatMap (fun marked => [false,true].map (fun bit => (size,marked,bit))))


def towerWords {A : Type} (alphabet : List A) (length : Nat) : List (List A) :=
  Nat.rec [[]] (fun _ prior => alphabet.flatMap (fun a => prior.map (fun rest => a::rest))) length


def towerSignatureLift {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (depth : Nat) (inputs : Fin loop.children.length → Nat×Bool)
    (signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth) (i : Fin loop.children.length) : Int :=
  let signature := fun j => (signatures i j).val
  let prefixTotal := markedTowerFullExitSignaturePrefix depth signature
  if (0 < prefixTotal ↔ (inputs i).2=true) then
    standaloneSelfcoreLift (inputs i).1 prefixTotal (signature (Fin.last depth)) else 0


def towerSignatureConvolution {plain marks : Nat} (table : MarkedTowerNumericWTable)
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) (hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) : Int :=
  populationSum (fun signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth =>
    (markedTowerOrderedNumericSignatureHardResidual loop depth hist hard signatures : Int)*
      markedTowerNumericChildRemainingPoolProduct (finListing loop.children.length).elements free proper
        (markedTowerNumericReturnedProfileRow loop) (fun i =>
          let row := markedTowerNumericReturnedProfileRow loop i
          (((if row.2.2 then row.2.1 else 1)*
            table row.1 row.2.1 row.2.2 (depth+1) (fun j => (signatures i j).val) : Nat) : Int)*
            towerSignatureLift loop depth inputs signatures i))


def closedTowerKey {plain marks : Nat} (table : MarkedTowerNumericWTable)
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) : Nat :=
  populationSum (fun key : MarkedTowerOrderedNumericFullKey loop =>
    ((towerNamedCoefficient (markedTowerOrderedNumericParentSize loop) loop.sigma loop.children.length true key.1 key.2.val : Int)*
      towerSignatureConvolution table loop free proper depth hist
        (key.2.val-levelChildDegreeWordShots key.1)
        (markedTowerOrderedNumericFullKeySourceInputs loop key)).toNat)

def closedTowerTerm (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (loop : MarkedTowerNumericReturnedProfileLoop
      (size-marks-bitValue (!entry)+1) (marks-bitValue entry))
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if ∀ row ∈ loop.children,0<row.2.1 then
    markedTowerNumericWParentLabelFactor size marks entry loop.sigma loop.sing *
      closedTowerKey table loop (size-marks-(loop.sing+bitValue (!entry)))
        (marks-bitValue entry-loop.sigma) depth hist else 0

def closedTowerNumerator (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (sigma arity sing depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((towerWords (closedTowerChildren
    (size-marks-bitValue (!entry)+1) (marks-bitValue entry)) arity).map
    (fun rows => if valid : MarkedTowerReturnedArithmeticLoopCandidateValid
        (size-marks-bitValue (!entry)+1) (marks-bitValue entry) (sing,sigma,rows) then
      closedTowerTerm table size marks entry (markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩)
        depth hist else 0)).sum


def closedTowerStep (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if bitValue entry≤marks ∧ marks+bitValue (!entry)≤size then
    ((List.range (marks-bitValue entry+1)).map (fun sigma =>
      ((List.range (marks-bitValue entry+1)).map (fun arity =>
        ((List.range size).map (fun sing =>
          closedTowerNumerator table size marks entry sigma arity sing depth hist / arity.factorial)).sum)).sum)).sum
  else 0

def closedTowerFuel (fuel : Nat) : MarkedTowerNumericWTable :=
  Nat.rec (fun _ _ _ _ _ => 0) (fun _ prior => closedTowerStep prior) fuel


def closedTowerW : MarkedTowerNumericWTable :=
  fun size marks entry depth hist => closedTowerFuel size size marks entry depth hist

def towerRootSignatureConvolution {plain proper : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain proper) (depth : Nat) (hist : Fin depth → Nat)
    (hard : Nat) (inputs : Fin loop.children.length → Nat×Bool)
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) : Int :=
  populationSum (fun signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth =>
    ((finListing loop.children.length).elements.map (fun i =>
      let row := markedTowerNumericReturnedProfileRow loop i
      ((if row.2.2 then row.2.1 else 1 : Nat) : Int)*
        table row.1 row.2.1 row.2.2 (depth+1) (fun j => (signatures i j).val))).prod *
      ((markedTowerOrderedNumericSignatureHardResidual loop depth hist hard signatures : Int)*
        ((finListing loop.children.length).elements.map (towerSignatureLift loop depth inputs signatures)).prod))


def closedTowerRootCoefficient {plain proper : Nat} (loop : MarkedTowerNumericRootProfileLoop plain proper) : Nat :=
  populationSum (fun degrees : Fin loop.children.length → Fin (markedTowerOrderedNumericParentSize loop-1+1) =>
    towerRootLevelCoefficient (markedTowerOrderedNumericParentSize loop) loop.children.length loop.sigma degrees *
      (if ∀ row ∈ loop.children,0<row.2.1 then
        towerRootSignatureConvolution loop 0 (fun i => Fin.elim0 i) 0
          (fun i => ((degrees i).val,false))
          (fun size marks entry depth hist => (closedTowerW size marks entry depth hist : Int)) else 0).toNat)

def closedTowerRootNumerator (plain proper sigma arity sing : Nat) : Nat :=
  ((towerWords (closedTowerChildren plain proper) arity).map (fun rows =>
    if valid : MarkedTowerReturnedArithmeticLoopCandidateValid (plain+1) proper (sing,sigma,rows) then
      let loop := markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩
      markedTowerNumericRootOrderedAllocationFactor loop * closedTowerRootCoefficient loop else 0)).sum


def closedTowerCore (plain proper : Nat) : Nat :=
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (proper+1)).map (fun arity =>
      ((List.range (plain+1)).map (fun sing => closedTowerRootNumerator plain proper sigma arity sing / arity.factorial)).sum)).sum)).sum

def closedTowerPoolSize {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (color : Bool) : Nat :=
  Nat.card {a : C // a≠header ∧ decide (marks a)=color}

theorem closed_tower_scc_equivalence {C : Type} (E : C → C → Prop) : Equivalence (SameSCC E) := by sorry

def closedTowerComponentOf {C : Type} (E : C → C → Prop) (vertex : C) :=
  Quotient.mk (⟨SameSCC E,closed_tower_scc_equivalence E⟩ : Setoid C) vertex


def ClosedTowerQuotientReturn {C : Type} (E : C → C → Prop) (header : C) (marks : C → Prop) (fresh : C) : Prop :=
  let label := closedTowerComponentOf (deleteVertex E header)
  let relation := quotientRelation E label
  label fresh≠label header ∧ (∀ a,marks a → label a≠label fresh) ∧
    Strong (inducedRelation relation (fun v => v≠label fresh)) ∧
      ∀ v,relation (label fresh) v ↔ v=label header

abbrev ClosedTowerTagFiber {C : Type} (_vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :=
  Sigma (fun graph : {graph : TowerGraphs (Option C) (some entry) (markedTowerReturnedPointedCellMarks entry marks) //
      ClosedTowerQuotientReturn graph.val.val (some entry) (markedTowerReturnedPointedCellMarks entry marks) none} =>
    {tag : Option C → Option (Fin (depth+1)) //
      (∀ a,graph.val.val.val a none ↔ tag a≠none) ∧
        ∀ i,Nat.card {a : Option C // tag a=some i}=hist i})


abbrev ClosedTowerReturnedStock {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :=
  Sigma (fun chosen : {a : C // if marks entry then a=entry else ¬ marks a} =>
    ClosedTowerTagFiber vertices chosen.val marks depth hist)


structure ClosedTowerSpecification : Prop where
  recurrence : ∀ size marks entry depth hist,
    closedTowerW size marks entry depth hist=closedTowerStep closedTowerW size marks entry depth hist
  fuel : ∀ fuel size marks entry depth hist, size≤fuel →
    closedTowerFuel fuel size marks entry depth hist=closedTowerW size marks entry depth hist
  smaller : ∀ size marks entry, bitValue entry≤marks ∧ marks+bitValue (!entry)≤size →
    ∀ loop : MarkedTowerNumericReturnedProfileLoop (size-marks-bitValue (!entry)+1) (marks-bitValue entry),
      ∀ row ∈ loop.children,row.1<size
  returned : ∀ {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat),
    Nat.card (ClosedTowerReturnedStock vertices entry marks depth hist)=
      closedTowerW vertices.elements.length (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist
  core : ∀ {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop),
    Nat.card (TowerGraphs C header marks)=closedTowerCore
      (closedTowerPoolSize vertices header marks false) (closedTowerPoolSize vertices header marks true)
  rootDivisible : ∀ {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (sigma arity sing : Nat),
    let plain := closedTowerPoolSize vertices header marks false
    let proper := closedTowerPoolSize vertices header marks true
    sigma<proper+1 → arity<proper+1 → sing<plain+1 → closedTowerRootNumerator plain proper sigma arity sing % arity.factorial=0

def groupedMassCycle (weights : List Nat) : Int :=
  (-1 : Int)^(weights.length+1)*
    ((weights.length-1).factorial*(weights.map (fun w => 2^w-1)).prod : Nat)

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

def electionStrongPhysical {V : Type} (mode : ElectionMode) (action : LabelIso V V) : Nat :=
  ElectionMode.casesOn (motive := fun _ => Nat) mode
    (Nat.card (GammaFixedGraph action))
    (Nat.card {graph : RootSubsetGraph V (fun _ => True) // PermutationInvariant action graph.val})


def electionValidPrimitive (mode : ElectionMode) (word : List Nat) : Int :=
  if positive : ∀ d ∈ word, 0 < d then
    (electionStrongPhysical mode
      (numericCycleProfilePermutation (standaloneUnlabeledWordProfile word positive)) : Int)
  else 0


abbrev CycleFunctional := (List Nat → Rat) → Rat

def cScale (bound : Nat) (scalar : Rat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => scalar * stock (fun word => if word.sum ≤ bound then observe word else 0)

def cMul (bound : Nat) (left right : CycleFunctional) : CycleFunctional :=
  fun observe => left (fun p => right (fun q =>
    if p.sum + q.sum ≤ bound then observe (sortedMassList (p ++ q)) else 0))

def cAdd (bound : Nat) (stocks : List CycleFunctional) : CycleFunctional :=
  fun observe => (stocks.map (fun stock => stock (fun word =>
    if word.sum ≤ bound then observe word else 0))).sum

def cX : CycleFunctional := fun observe => observe [1]

def cPoint (bound : Nat) (stock : CycleFunctional) : CycleFunctional := fun observe =>
  stock (fun word => if (word.erase 1).sum ≤ bound then
    (word.count 1 : Rat) * observe (sortedMassList (word.erase 1)) else 0)


def blockTreeBody (block : Nat → CycleFunctional) (pointed : Bool) (bound : Nat) : CycleFunctional :=
  Bool.casesOn pointed (block bound) (cPoint bound (block (bound+1)))


def cOne : CycleFunctional := fun observe => observe []

def cPower (bound : Nat) (stock : CycleFunctional) (k : Nat) : CycleFunctional :=
  Nat.rec cOne (fun _ previous => cMul bound previous stock) k

def cExp (bound : Nat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => ((List.range (bound+1)).map (fun k =>
    mkRat 1 k.factorial * cPower bound stock k observe)).sum

def cAdams (bound period : Nat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => stock (fun word => if word.sum * period ≤ bound
    then observe (word.map (fun d => d*period)) else 0)

def cZero : CycleFunctional := fun _ => 0

def cSetExponent (bound : Nat) (stock : CycleFunctional) (k : Nat) : CycleFunctional :=
  Nat.rec cZero (fun index previous => cAdd bound [previous,
    cScale bound (mkRat 1 (index+1)) (cAdams bound (index+1) stock)]) k

def cSet (bound : Nat) (stock : CycleFunctional) : CycleFunctional :=
  cExp bound (cSetExponent bound stock bound)

def cPrefix (bound : Nat) (stock : CycleFunctional) (word : List Nat) : CycleFunctional :=
  word.foldl (fun accumulator period => cMul bound accumulator (cAdams bound period stock)) cOne

def cCompose (bound : Nat) (outer inner : CycleFunctional) : CycleFunctional :=
  fun observe => outer (fun word => cPrefix bound inner word observe)

def blockTreeStep (block : Nat → CycleFunctional) (bound : Nat) (root : CycleFunctional) : CycleFunctional :=
  cMul bound cX (cSet bound (cCompose bound (blockTreeBody block true bound) root))


def cIterate (step : CycleFunctional → CycleFunctional) (n : Nat) : CycleFunctional :=
  Nat.rec cZero (fun _ previous => step previous) n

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

def bareCompleteBlock (bound : Nat) : CycleFunctional :=
  Nat.casesOn bound cZero (fun previous=>(bareBlockTerms (previous+1)).total)

def bareEveryWordFraction (word : List Nat) : Rat :=
  if positive : ∀ d ∈ word, 0<d then
    let profile := standaloneUnlabeledWordProfile word positive
    if numericCycleProfileWeight profile=0 then 1 else
      blockTreeIndex bareCompleteBlock (numericCycleProfileWeight profile)
        (fun key => if key=unrestrictedCycleProfileWord profile then 1 else 0) *
          (numericCycleCentralizerFactor profile : Rat)
  else 0


def bareEveryWordCount (word : List Nat) : Int := (bareEveryWordFraction word).num


def electionOrdinaryPrimitive (period : Nat) (word : List Nat) : Int :=
  if positive : ∀ d ∈ word, 0 < d then
    ((period^(word.length-1) * Nat.card (PointedEquivariantRegion
      (numericCycleProfilePermutation (standaloneUnlabeledWordProfile word positive)))) : Nat)
  else 0


inductive CycleAddress where
  | block (vertices output : NumericCycleProfile)
  | acyclic (vertices output : NumericCycleProfile)
  | marked (unmarked marked output : NumericCycleProfile)
  | reachable (pools vertices output : NumericCycleProfile)
  | markedReachable (unmarked marked output : NumericCycleProfile)
  | header (vertices : NumericCycleProfile)


def inventoryEdgePower (leftBound rightBound : Nat) (left right : NumericCycleProfile) : Int :=
  (2 ^ OrbitInventoryEdgeKernel leftBound rightBound left.multiplicity right.multiplicity : Nat)


def inventoryMatch (output left right : NumericCycleProfile) (coefficient : Int) : Int :=
  if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true
  then coefficient else 0


def properInventoryMatch (size : Nat) (output left right : NumericCycleProfile)
    (coefficient : Int) : Int :=
  if size = 0 then 0 else inventoryMatch output left right coefficient


def cycleSplit (p : NumericCycleProfile)
    (term : NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  populationSum (fun v : NumericCycleSelectionVector p =>
    numericCycleSelectionBinomial p v *
      term (numericCycleSelectedProfile p v) (numericCycleRemainderProfile p v))


theorem cycle_partition_finite (n : Nat) : Finite (CyclePartition n) := by sorry

attribute [local instance] cycle_partition_finite

def partitionInventorySum (bound : Nat) (weight : NumericCycleProfile → Int) : Int :=
  ((List.range (bound+1)).map (fun size => populationSum
    (fun parts : CyclePartition size => weight (cyclePartitionNumericProfile size parts)))).sum

def inventoryConvolution (leftSize rightSize : Nat)
    (left right : NumericCycleProfile → Int)
    (kernel : NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  partitionInventorySum leftSize (fun l =>
    partitionInventorySum rightSize (fun r => left l * right r * kernel l r))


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


def inventoryHeader
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (p : NumericCycleProfile) : Nat :=
  (cycleSplit p (fun marked unmarked =>
    (2 ^ numericCycleProfileCycleCount unmarked : Nat) *
      partitionInventorySum (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked)
        (reachable unmarked marked))).toNat


def cycleMass (p : NumericCycleProfile) : Nat :=
  ((List.finRange (p.bound+1)).map (fun i => i.val*p.multiplicity i.val)).sum

def cycleRank : CycleAddress → Nat
  | .block p _ => 6*cycleMass p
  | .acyclic p _ => 6*cycleMass p+1
  | .marked p q _ => 6*(cycleMass p+cycleMass q)+2
  | .reachable _ p _ => 6*cycleMass p+3
  | .markedReachable p q _ => 6*(cycleMass p+cycleMass q)+4
  | .header p => 6*cycleMass p+5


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


def electionPhysicalOrbitNumber (mode : ElectionMode) (loops : Bool) (n : Nat) : Nat :=
  if loops then Nat.card (ElectionModeOriginalUnlabeledLoopedGraphs mode (Fin n))
  else Nat.card (ElectionModeOriginalUnlabeledGraphs mode (Fin n))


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

def towerPlainRoot {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) (key : Nat×Nat×Bool) : Int :=
  if ∀ c, ¬allowed c → ∃ a, forest.val a=some c then
    towerScalarValue cones forest.val
      (layerPlainProductionRootCache C (frees.elements.length-bitValue ret.isSome) ret.isSome) key
  else 0


def plainOutputKey {C : Type u} {F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : Nat×Nat×Bool :=
  (selectionSize cones.elements (fun c => data.direct (.inl c)) +
      selectionSize frees.elements (fun f => data.direct (.inr f)),
    Option.rec 0 (fun r => selectionSize frees.elements (fun f => data.freeEdges f (.inr r))) ret,
    Option.rec false (fun r => decide (data.direct (.inr r))) ret)


def plainOutputWeight {C : Type u} {F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (ret : Option F) (key : Nat×Nat×Bool) (data : LevelAssemblyData C F) : Int :=
  if plainOutputKey cones frees data ret=key then (levelPlainTerminalWeight frees data ret : Int) else 0


def towerCheckedStep {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (_valid : LayerPlainProductionCacheValid focus cache)
    (lookup : LayerPlainProductionLookup focus) (key : Nat×Nat×Bool) : Int :=
  towerScalarStep cones focus cache (fun child leaf =>
    if valid : LayerPlainProductionCacheValid focus child then lookup child valid leaf else 0) key


structure TowerPlainSpecification : Prop where
  recurrence : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) →
    ∀ (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key,
      towerScalarValue cones focus cache key=scalarTerminalValue cones cache key +
        towerCheckedStep cones focus cache valid (fun child _ leaf => towerScalarValue cones focus child leaf) key
  fuel : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) →
    ∀ fuel (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key,
      layerPlainProductionCacheRemaining cones cache≤fuel →
        towerScalarFuel cones focus fuel cache key=towerScalarValue cones focus cache key
  smaller : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (first second : LayerPlainProductionLookup focus),
    (∀ child childValid leaf, layerPlainProductionCacheRemaining cones child<layerPlainProductionCacheRemaining cones cache →
      first child childValid leaf=second child childValid leaf) →
    ∀ key, towerCheckedStep cones focus cache valid first key=towerCheckedStep cones focus cache valid second key
  root : ∀ {C : Type u} {F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) key,
    towerPlainRoot cones frees forest allowed ret key=
      layerAssemblyMass cones frees forest allowed ret (plainOutputWeight cones frees ret key)

structure LevelConjunctionSpecification : Prop where
  oneLevel : ∀ state : MarkedStrongState.{u}, state.AllMarksValid ↔
    (∀ q, MarkedLevelRoots state q → T1T2Collapse (markedLevelRelation state) q) ∧
      (∀ q, ∀ different : q ≠ markedLevelLabel state state.header,
        MarkedLevelFatChild state q →
          ((markedLevelChildBlock state q different).returnState state).AllMarksValid)
  wholeTree : ∀ state : MarkedStrongState.{u}, state.AllMarksValid ↔ MarkedLevelTreeConditions state
  originalChild : ∀ state : MarkedStrongState.{u}, ∀ q,
    q ≠ markedLevelLabel state state.header →
      HierarchyDescent state.relation (fun _ => True) state.header
        (fun a => markedLevelLabel state a = q) (markedLevelEntry state q)
  strictReturn : ∀ state : MarkedStrongState.{u}, ∀ context : MarkedReturnContext state,
    ∀ q, ∀ different : q ≠ markedLevelLabel state state.header, MarkedLevelFatChild state q →
      ((markedLevelChildBlock state q different).returnState state).vertices.elements.length - 1 <
        state.vertices.elements.length - 1
  freshSingleton : ∀ state : MarkedStrongState.{u}, ∀ block : MarkedPeelBlock state,
    ∀ v : (block.returnState state).carrier,
      markedLevelLabel (block.returnState state) v = markedLevelLabel (block.returnState state) none ↔ v = none
  soleExit : ∀ state : MarkedStrongState.{u}, ∀ block : MarkedPeelBlock state,
    ∀ q : MarkedLevelVertex (block.returnState state),
      markedLevelRelation (block.returnState state) (markedLevelLabel (block.returnState state) none) q ↔
        q = markedLevelLabel (block.returnState state) (block.returnState state).header
  returnSurvivors : ∀ state : MarkedStrongState.{u}, ∀ block : MarkedPeelBlock state,
    Strong (inducedRelation (markedLevelRelation (block.returnState state))
      (fun q => q ≠ markedLevelLabel (block.returnState state) none))
  returnBases : ∀ state : MarkedStrongState.{u}, ∀ block : MarkedPeelBlock state,
    T1T2Collapse (block.returnState state).relation (block.returnState state).header ∧
      T1T2Collapse (block.returnState state).relation none
  returnOldSCC : ∀ state : MarkedStrongState.{u}, ∀ block : MarkedPeelBlock state,
    ∀ a q, DeletedSCC (block.returnState state).relation (block.returnState state).header (some a) q ↔
      ∃ d, q = some d ∧ DeletedSCC (inducedRelation state.relation block.region) block.entry a d

def flatMasterGroups (profile : List (Nat × Nat)) (core : Nat) : List Nat :=
  List.casesOn profile [core-1] (fun first rest =>
    [first.1,first.2] ++ rest.flatMap (fun pair => [1,pair.1,pair.2]) ++ [core-1])


def flatMasterCone (n : Nat) : Nat :=
  (∑ degree ∈ Finset.range (n+1), ∑ sinks ∈ Finset.range (n+1),
    singleSourceTable n degree sinks * (2^(n-sinks) : Nat)).toNat


abbrev FlatMasterGraphs (V : Type u) (entry second : V) :=
  {graph : FlatStrongGraph V entry // T1T2Collapse graph.val second}


def flatMasterMultinomial : Nat → List Nat → Nat
  | _, [] => 1
  | total, first::rest => total.choose first * flatMasterMultinomial (total-first) rest


def flatMasterCore : Nat → Nat
  | 0 => 0
  | n+1 => (flatStrongFormula n).toNat


def flatMasterTails : Nat → List (List (Nat × Nat) × Nat)
  | 0 => []
  | remaining+1 => ([],remaining+1) :: (List.range remaining).flatMap (fun cone =>
      (List.range (remaining-cone)).flatMap (fun limbo =>
        (flatMasterTails (remaining-cone-limbo)).map
          (fun rest => ((cone,limbo)::rest.1,rest.2))))
termination_by remaining => remaining


def flatMasterProfiles (size : Nat) : List (List (Nat × Nat) × Nat) :=
  (flatMasterTails size).filter (fun profile => !profile.1.isEmpty)


def flatMasterLimbo (size pool : Nat) : Nat :=
  ∑ sources ∈ Finset.range (size+1), ∑ sinks ∈ Finset.range (size+1),
    (dagTable size sources sinks).toNat * 2^(size-sinks) *
      (2^pool-1)^sources * 2^(pool*(size-sources))


def flatMasterShell (cone limbo pool : Nat) : Nat :=
  flatMasterCone cone * flatMasterLimbo limbo pool *
    (2^pool - if limbo=0 then 1 else 0)


def flatMasterProduct (core : Nat) : List (Nat × Nat) → Nat
  | [] => flatMasterCore core
  | (cone,limbo)::rest => flatMasterProduct core rest *
      flatMasterShell (1+cone) limbo (core+(rest.map Prod.snd).sum)


def flatMaster (size : Nat) : Nat :=
  ((flatMasterProfiles size).map (fun profile =>
    flatMasterMultinomial (size-2) (flatMasterGroups profile.1 profile.2) *
      flatMasterProduct profile.2 profile.1)).sum


structure FlatMasterSpecification : Prop where
  profiles : ∀ size profile core, (profile,core) ∈ flatMasterProfiles size ↔
    profile ≠ [] ∧ 0<core ∧ size=core+(profile.map (fun pair => 1+pair.1+pair.2)).sum
  unique : ∀ size, (flatMasterProfiles size).Nodup
  allocation : ∀ size profile core, (profile,core) ∈ flatMasterProfiles size →
    flatMasterMultinomial (size-2) (flatMasterGroups profile core) *
      ((flatMasterGroups profile core).map Nat.factorial).prod = (size-2).factorial
  count : ∀ (V : Type u) (vertices : FiniteListing V) (entry second : V), second ≠ entry →
    Nat.card (FlatMasterGraphs V entry second) = flatMaster vertices.elements.length
  limbo : ∀ size pool, Nat.card (FlatMarkedLimboData (Fin size) (Fin pool)) = flatMasterLimbo size pool
  cone : ∀ size, Nat.card (FlatMarkedConeData (Sum Unit (Fin size)) (.inl ())) = flatMasterCone (size+1)
  empty : flatMaster 0 = 0 ∧ flatMaster 1 = 0

def gammaMinor {n : Nat} (nodes : Fin (n+1) → GammaNode)
    (parents : List (Fin (n+1))) (row column : Fin n) : Int :=
  (parents.map (fun parent =>
    if parent.val = row.val+1 then 0 else
      (if column = row then (gammaParentWeight (nodes parent) (nodes row.succ).fst : Int) else 0) -
      (if column.val+1 = parent.val then (gammaParentWeight (nodes parent) (nodes row.succ).fst : Int) else 0))).sum


theorem gamma_label_iso_finite (V : Type) [Finite V] : Finite (LabelIso V V) := by sorry

attribute [local instance] gamma_label_iso_finite

def gammaDeterminant {V : Type} [Finite V] (vertices : FiniteListing V)
    (matrix : V → V → Int) : Int :=
  populationSum (fun permutation : LabelIso V V =>
    electionT2PermutationWordSign vertices.elements (vertices.elements.map permutation.forward) *
      populationProduct (fun row : V => matrix row (permutation.forward row)))

structure GammaDeterminantSpecification : Prop where
  trees : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    gammaDeterminant (finListing n) (gammaMinor nodes parents) =
      (gammaTreeSum nodes (0 : Fin (n+1)) (fun v => v ∈ parents) : Int)
  nonnegative : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    0 ≤ gammaDeterminant (finListing n) (gammaMinor nodes parents)
  forbidden : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    (∃ v, ¬ (nodes 0).fst ∣ (nodes v).fst) →
    gammaDeterminant (finListing n) (gammaMinor nodes parents) = 0

abbrev GammaEarlier (word : List GammaNode) :=
  (next : List GammaNode) → next.length < word.length → Int


def GammaWordValid (word : List GammaNode) : Prop :=
  ∀ node ∈ word, 0 < node.fst ∧ node.snd ≠ [] ∧ ∀ d ∈ node.snd, 0 < d


def refinedReturnBin {C : Type u} (cache : LayerRefinedProductionCacheData C) (tag : Nat×Bool) : Nat :=
  if cache.returnStatus=1 ∨ cache.returnStatus=2 then if tag=(1,false) then 1 else 0 else 0

def refinedTerminalHistogram {C : Type u} (cache : LayerRefinedProductionCacheData C)
    (physical : LayerRefinedProductionClasses) : (Nat×Bool) → Nat :=
  fun tag => layerRefinedProductionClassHistogram physical tag + refinedReturnBin cache tag


def refinedEscapeMass (classes : LayerRefinedProductionClasses)
    (observe : LayerRefinedProductionClasses → Int) : Int :=
  classes.foldr (fun entry prior observe =>
    if entry.fst.fst=0 then prior (fun tail => observe (layerRefinedProductionEscapeForced entry.snd entry.fst.snd ++ tail))
    else populationSum (fun picked : Fin (entry.snd+1) =>
      (Binomial entry.snd picked.val : Int) * prior (fun tail =>
        observe (layerRefinedProductionEscapeSplit entry.fst.fst entry.snd entry.fst.snd picked.val ++ tail))))
    (fun observe => observe []) observe

def refinedTerminalValue {C : Type u} (cones : FiniteListing C) (cache : LayerRefinedProductionCacheData C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  if layerPlainProductionCacheTerminalCheck cones (layerRefinedProductionCachePlain cache)=true then
    refinedEscapeMass (layerRefinedProductionCacheClasses cache) (fun physical =>
      if (0,0,false)=key then if refinedTerminalHistogram cache physical=histogram then 1 else 0 else 0)
  else 0

def refinedTransferZero {C : Type u} (cones : FiniteListing C) (cache : LayerRefinedProductionCacheData C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  refinedTerminalValue cones cache key histogram


abbrev RefinedRawLookup (C : Type u) := LayerRefinedProductionCacheData C →
  (Nat×Nat×Bool) → ((Nat×Bool) → Nat) → Int

def refinedRawObservation {C : Type u} (lookup : RefinedRawLookup C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat)
    (data : LayerRefinedProductionCacheData C×(Nat×Nat×Bool)) : Int :=
  layerPlainProductionShiftLookup data.snd key (fun leaf => lookup data.fst leaf histogram)


def refinedDegreeWeight (total targets : Nat) (oldShot eligible : Bool)
    (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) : Nat :=
  let cells := layerRefinedProductionDegreeCellListing targets oldShot eligible
  numericSequentialMultinomial total (cells.elements.map (fun cell => (row.val cell).val)) *
    (cells.elements.map (fun cell => layerRefinedProductionDegreeCellWeight cell ^ (row.val cell).val)).prod


theorem refined_escapes_finite {C : Type u} {F : Type} (cones : FiniteListing C)
    (frees : FiniteListing F) (data : LevelAssemblyData C F) (ret : Option F) :
    Finite (LevelFreeEscapeBits cones frees data ret) := by sorry

def refinedGraphHistogram {C : Type u} {F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (escape : LevelFreeEscapeBits cones frees data ret) : (Nat×Bool) → Nat :=
  fun tag => selectionSize frees.elements (fun f =>
    (levelNonReturnDegree cones frees data ret f+bitValue (escape.val f),
      Option.rec false (fun r => decide (data.freeEdges f (.inr r))) ret)=tag)


def refinedGraphWeight {C : Type u} {F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (ret : Option F) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) (data : LevelAssemblyData C F) : Int :=
  letI := refined_escapes_finite cones frees data ret
  if plainOutputKey cones frees data ret=key then
    populationSum (fun escape : LevelFreeEscapeBits cones frees data ret =>
      if refinedGraphHistogram cones frees data ret escape=histogram then (1 : Int) else 0)
  else 0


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


def programWithin (N : Nat) : LabeledTableAddress → Prop
  | .binomial n k | .blocks n k | .acyclic n k => n≤N ∧ k≤N
  | .dyadic e => e≤N*N
  | .strong n | .source n | .rooted n => n≤N
  | .reachable a n k => a≤N ∧ n≤N ∧ k≤N
  | .marked u v k => u+v≤N ∧ k≤N
  | .markedReachable a u v k => a≤N ∧ u+v≤N ∧ k≤N

instance programWithinDecidable (N : Nat) (address : LabeledTableAddress) :
    Decidable (programWithin N address) := by
  cases address <;> unfold programWithin <;> infer_instance

def programMainRank (N mass stage index : Nat) : Nat :=
  N*N+1+(N+1)*(N+1)+(mass*8+stage)*(N+1)+index

def programRank (N : Nat) : LabeledTableAddress → Nat
  | .binomial n k => N*N+1+n*(N+1)+k
  | .dyadic e => e
  | .strong n => programMainRank N n 0 0
  | .blocks n k => programMainRank N n 1 k
  | .acyclic n k => programMainRank N n 2 k
  | .marked u v k => programMainRank N (u+v) 3 k
  | .reachable _ n k => programMainRank N n 4 k
  | .markedReachable _ u v k => programMainRank N (u+v) 5 k
  | .source n => programMainRank N n 6 0
  | .rooted n => programMainRank N n 7 0

def programProduct (first : List A) (second : List B) : List (A×B) :=
  first.flatMap (fun a => second.map (fun b => (a,b)))

def programRawCells (N : Nat) : List LabeledTableAddress :=
  let points := List.range (N+1)
  let pairs := programProduct points points
  let triples := programProduct points pairs
  let quadruples := programProduct points triples
  ((List.range (N*N+1)).map LabeledTableAddress.dyadic) ++
    pairs.map (fun p => .binomial p.1 p.2) ++ points.map LabeledTableAddress.strong ++
    pairs.map (fun p => .blocks p.1 p.2) ++ pairs.map (fun p => .acyclic p.1 p.2) ++
    triples.map (fun p => .reachable p.1 p.2.1 p.2.2) ++
    triples.map (fun p => .marked p.1 p.2.1 p.2.2) ++
    quadruples.map (fun p => .markedReachable p.1 p.2.1 p.2.2.1 p.2.2.2) ++
    points.map LabeledTableAddress.source ++ points.map LabeledTableAddress.rooted

def programCells (N : Nat) : List LabeledTableAddress :=
  (programRawCells N |>.filter (fun a => decide (programWithin N a))).mergeSort
    (fun a b => decide (programRank N a≤programRank N b))

def programSum : List (CachedIntExpr A) → CachedIntExpr A
  | [] => .literal 0
  | first::rest => .add first (programSum rest)

def programPrefix (n : Nat) (term : Nat → CachedIntExpr A) : CachedIntExpr A :=
  programSum ((List.finRange n).map (fun i => term i.val))

abbrev ProgramExpr := CachedIntExpr LabeledTableAddress


def programSource (size : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal 0) (fun n => programPrefix (n+1) (fun k => .read (.reachable 1 n k)))

def programStrong (size : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal 0) (fun previous => Nat.casesOn previous (.literal 1) (fun n =>
    programPrefix (n+2) (fun m =>
      .mul (.mul (.read (.binomial (n+1) m)) (.read (.dyadic (n+1-m))))
        (programPrefix (n+2) (fun k => .read (.markedReachable 1 (n+1-m) m k))))))

def programDag (n k : Nat) : ProgramExpr :=
  if k=0 then .literal (if n=0 then 1 else 0) else
  if k≤n then programPrefix k (fun j => .mul (.literal ((-1 : Int)^(j+2)))
    (programPrefix (n-k+1) (fun i =>
      .mul (.mul (.mul (.read (.binomial n (j+1+i))) (.read (.blocks (j+1+i) (j+1))))
        (.read (.dyadic ((j+1+i)*(k-(j+1))))))
        (.read (.acyclic (n-(j+1+i)) (k-(j+1))))))) else .literal 0

def programReach (a n k : Nat) : ProgramExpr :=
  if k=0 then .literal (if n=0 then 1 else 0) else
    .sub (.mul (.read (.dyadic (a*k))) (.read (.acyclic n k)))
      (programPrefix k (fun m => programPrefix (n+1) (fun s =>
        .mul (.mul (.mul (.read (.binomial n s)) (.read (.reachable a s m)))
          (.read (.dyadic ((n-s)*m)))) (.read (.acyclic (n-s) (k-m))))))

def programMarked (u v k : Nat) : ProgramExpr :=
  programPrefix (k+1) (fun m =>
    .mul (.mul (.mul (.literal ((-1 : Int)^m)) (.read (.acyclic u (k-m))))
      (.read (.blocks v m))) (.read (.dyadic (u*m))))

def programRooted (size : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal 0) (fun n => .mul (.read (.dyadic n)) (.read (.source (n+1))))

def programMarkedReach (a u v k : Nat) : ProgramExpr :=
  if k=0 then .literal (if u=0 ∧ v=0 then 1 else 0) else
    .sub (.mul (.read (.dyadic (a*k))) (.read (.marked u v k)))
      (programPrefix k (fun m => programPrefix (u+1) (fun i => programPrefix (v+1) (fun j =>
        .mul (.mul (.mul (.mul (.read (.binomial u i)) (.read (.binomial v j)))
          (.read (.markedReachable a i j m))) (.read (.dyadic ((u-i)*m))))
          (.read (.marked (u-i) (v-j) (k-m)))))))

def programBits (N : Nat) := 60*(N+1)*(N+1)+2

def source (n : Nat) (h : Fin n) : Nat :=
  Nat.card (SimpleCoreFamily (RootedSource h))

def rooted (n : Nat) (h : Fin n) : Nat :=
  Nat.card (SimpleCoreFamily (RootedReducible h))

def programAddressKey : LabeledTableAddress → Nat×List Nat
  | .binomial n k => (0,[n,k])
  | .dyadic e => (1,[e])
  | .strong n => (2,[n])
  | .blocks n k => (3,[n,k])
  | .acyclic n k => (4,[n,k])
  | .reachable a n k => (5,[a,n,k])
  | .marked u v k => (6,[u,v,k])
  | .markedReachable a u v k => (7,[a,u,v,k])
  | .source n => (8,[n])
  | .rooted n => (9,[n])

def programStore (values : LabeledTableAddress → Int) (target : LabeledTableAddress) (value : Int) :=
  fun address => if programAddressKey address=programAddressKey target then value else values address

def programOperandValues {Address : Type u} (values : Address → Int) (expression : CachedIntExpr Address) : List Int :=
  expression.recOn (fun value => [value]) (fun address => [values address])
    (fun first second left right => (first.eval values+second.eval values)::(left++right))
    (fun first second left right => (first.eval values-second.eval values)::(left++right))
    (fun first second left right => (first.eval values*second.eval values)::(left++right))

def censusStrong (n : Nat) : Nat :=
  Nat.casesOn n 0 (fun previous => Nat.card (StrongRootedGraph (Fin (previous+1)) ⟨0,Nat.zero_lt_succ previous⟩))

def censusSourceSink (n : Nat) : Nat :=
  Nat.casesOn n 0 (fun rest => Nat.casesOn rest
    (Nat.card (SimpleCoreFamily (RootedSourceSink (0 : Fin 1) (0 : Fin 1))))
    (fun middle => Nat.card (FreshSourceSinkGraph (Fin (middle+1)) ⟨0,Nat.zero_lt_succ middle⟩)))

structure RootedSinkSpecification (A T : Nat → Nat → Nat → Nat) : Prop where
  empty : ∀ a, T a 0 0=1
  step : ∀ a n k, (T a n k : Int)=(2^n : Nat)*(A a n k : Int)-
    ∑ s ∈ Finset.range n, (n.choose s : Int)*∑ m ∈ Finset.range k,
      (T a s m : Int)*(A (a+s) (n-s) (k-m) : Int)
  one : censusSourceSink 1=1
  two : censusSourceSink 2=1
  count : ∀ n, (censusSourceSink (n+3) : Int)=2*∑ k ∈ Finset.range (n+2), (T 1 (n+1) k : Int)
  above : ∀ a n k, n<k → T a n k=0


def censusRootedExit (n : Nat) : Nat :=
  Nat.casesOn n 0 (fun rest => Nat.casesOn rest
    (Nat.card (SimpleCoreFamily (RootedExit (0 : Fin 1) (0 : Fin 1))))
    (fun middle => Nat.card (SimpleCoreFamily (RootedExit (0 : Fin (middle+2)) (1 : Fin (middle+2))))))


structure RootedExitSpecification (A F : Nat → Nat → Nat → Nat) : Prop where
  empty : ∀ a k, F a 0 k=0
  step : ∀ a n k, (F a (n+1) k : Int)=(A a (n+1) k : Int)-
    ∑ s ∈ Finset.range n, (n.choose s : Int)*∑ m ∈ Finset.range (k+1),
      (F a (s+1) m : Int)*(A (a+(s+1)) (n-s) (k-m) : Int)
  one : censusRootedExit 1=1
  count : ∀ n, (censusRootedExit (n+2) : Int)=(censusStrong (n+2) : Int)+
    ∑ m ∈ Finset.range (n+1), (n.choose m : Int)*(censusStrong (m+1) : Int)*
      ∑ k ∈ Finset.range (n+2-(m+1)+1), (F (m+1) (n+2-(m+1)) k : Int)
  above : ∀ a n k, n<k → F a n k=0

structure IdentitySpecification : Prop where
  rootedLoops : ∀ n (h : Fin n), Nat.card {E : Fin n → Fin n → Prop // RootedReducible h E} =
    rooted n h * 2^n
  sourceLoops : ∀ n (h : Fin n), Nat.card {E : Fin n → Fin n → Prop // RootedSource h E} =
    source n h * 2^(n-1)
  endpointLoops : ∀ n (h t : Fin n), Nat.card {E : Fin n → Fin n → Prop // RootedSourceSink h t E} =
    Nat.card (SimpleCoreFamily (RootedSourceSink h t)) * 2^(n-2)
  entryFactor : ∀ n (h : Fin n), rooted n h=2^(n-1)*source n h
  encoding : ∀ n (h : Fin n) (E : Fin n → Fin n → Prop), Loopless E → RootedReducible h E →
    Source (encodeEntryLoops E h) h ∧ Flow (encodeEntryLoops E h) h ∧
      T1T2Collapse (encodeEntryLoops E h) h ∧ decodeEntryLoops (encodeEntryLoops E h) h=E
  decoding : ∀ n (h : Fin n) (E : Fin n → Fin n → Prop), Source E h → Flow E h → T1T2Collapse E h →
    Loopless (decodeEntryLoops E h) ∧ RootedReducible h (decodeEntryLoops E h) ∧
      encodeEntryLoops (decodeEntryLoops E h) h=E
  encodeEquivariant : ∀ n (h : Fin n) (E F : Fin n → Fin n → Prop), RootedIsomorphic h E F →
    RootedIsomorphic h (encodeEntryLoops E h) (encodeEntryLoops F h)
  decodeEquivariant : ∀ n (h : Fin n) (E F : Fin n → Fin n → Prop), RootedIsomorphic h E F →
    RootedIsomorphic h (decodeEntryLoops E h) (decodeEntryLoops F h)
  orbitCount : ∀ n (h : Fin n), Nat.card (SimpleReducibleOrbits h)=Nat.card (LoopySourceOrbits h)


inductive CycleFamily where
  | rooted (loops : Bool)
  | source
  | strong


def cycleCount (p : NumericCycleProfile) : Nat :=
  ((List.finRange (cycleMass p+1)).map (fun i => p.multiplicity i.val)).sum


def censusRank : CycleAddress → Nat :=
  CycleAddress.rec (motive := fun _ => Nat)
    (fun p _ => 6*cycleMass p) (fun p _ => 6*cycleMass p+1)
    (fun p q _ => 6*(cycleMass p+cycleMass q)+2)
    (fun _ p _ => 6*cycleMass p+3)
    (fun p q _ => 6*(cycleMass p+cycleMass q)+4) (fun p => 6*cycleMass p+5)


abbrev CycleVertices (p : NumericCycleProfile) :=
  (i : (length : Fin (p.bound+1)) × Fin (p.multiplicity length.val)) × Fin i.1.val

def endpointPredicate {V : Type} (pointed loops : Bool) (h t : V) : (V → V → Prop) → Prop :=
  if pointed then
    if loops then RootedExit h t else fun E => Loopless E ∧ RootedExit h t E
  else if loops then RootedSourceSink h t else fun E => Loopless E ∧ RootedSourceSink h t E

def endpointOrbitCount (pointed loops : Bool) (n : Nat) (h t : Fin n) : Nat :=
  Nat.card (Quotient (rootExitFamilySetoid h t (endpointPredicate pointed loops h t)))

def cycleFamilyPredicate {V : Type} (kind : CycleFamily) (h : V) : (V → V → Prop) → Prop
  | E => match kind with
    | .rooted false => Loopless E ∧ RootedReducible h E
    | .rooted true => RootedReducible h E
    | .source => Loopless E ∧ RootedSource h E
    | .strong => Strong E ∧ Loopless E ∧ T1T2Collapse E h


def cycleOrbitCount (kind : CycleFamily) (n : Nat) (h : Fin n) : Nat :=
  Nat.card (Quotient (rootedFamilySetoid h (cycleFamilyPredicate kind h)))


def blocks (n : Nat) : Nat := Nat.card (SeseBlockStructure (Fin n))

def inventoryAnchoredBlock (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (p : NumericCycleProfile) (anchor : NumericCycleProfileIndex p) (output : NumericCycleProfile) : Nat :=
  (populationSum (fun v : NumericCycleSelectionVector (numericAnchorIndexRemainder p anchor) =>
    numericCycleSelectionBinomial (numericAnchorIndexRemainder p anchor) v *
      (profileAnchorContentCell headers blocks
        (numericAnchoredSelectedProfile p anchor.fst.val (numeric_anchor_index_cycle_present p anchor) v)
        (numericAnchoredRemainderProfile p anchor.fst.val (numeric_anchor_index_cycle_present p anchor) v)
        output : Int))).toNat


def inventoryBlock (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (p output : NumericCycleProfile) : Nat :=
  match numericFirstCycleAnchor p with
  | none => emptyInventoryCoefficientCell output
  | some anchor => inventoryAnchoredBlock headers blocks p anchor output


def inventoryMarked (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (unmarked marked output : NumericCycleProfile) : Int :=
  inventoryConvolution (numericCycleProfileWeight marked) (numericCycleProfileWeight unmarked)
    (fun l => blocks marked l) (fun r => acyclic unmarked r)
    (fun l r => inventoryMatch output l r
      (AlternatingSign (NatPrefixSum (numericCycleProfileWeight marked + 1) l.multiplicity) *
        inventoryEdgePower (numericCycleProfileWeight unmarked)
          (numericCycleProfileWeight marked) unmarked l))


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


def inventoryRun : Nat → CycleAddress → Int
  | 0, _ => 0
  | n+1, address => inventoryTransition (inventoryRun n) address

def inventoryTable (address : CycleAddress) : Int := inventoryRun (cycleRank address+1) address

def cOrdinaryPrimitive (period : Nat) (word : List Nat) : Int :=
  if positive : ∀ d ∈ word, 0 < d then
    let profile := standaloneUnlabeledWordProfile word positive
    (period^(word.length-1) * word.count 1 : Nat) *
      inventoryTable (.header (numericCycleProfileRemoveUnit profile))
  else 0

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

def programBlock (size blocks : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal (if blocks=0 then 1 else 0)) (fun n =>
    Nat.casesOn blocks (.literal 0) (fun k => programPrefix (n+1) (fun i =>
      .mul (.mul (.mul (.read (.binomial n i)) (.literal (i+1))) (.read (.strong (i+1))))
        (.read (.blocks (n-i) k)))))

def programExpression : LabeledTableAddress → ProgramExpr
  | .binomial 0 k => .literal (if k=0 then 1 else 0)
  | .binomial (_+1) 0 => .literal 1
  | .binomial (n+1) (k+1) => .add (.read (.binomial n k)) (.read (.binomial n (k+1)))
  | .dyadic 0 => .literal 1
  | .dyadic (n+1) => .add (.read (.dyadic n)) (.read (.dyadic n))
  | .strong n => programStrong n
  | .blocks n k => programBlock n k
  | .acyclic n k => programDag n k
  | .reachable a n k => programReach a n k
  | .marked u v k => programMarked u v k
  | .markedReachable a u v k => programMarkedReach a u v k
  | .source n => programSource n
  | .rooted n => programRooted n


def programOperations (N : Nat) : Nat :=
  ((programCells N).map (fun a => (programExpression a).operations)).sum

def programBitCharge (M : Nat → Nat) (N : Nat) :=
  (2*programOperations N+2*(programCells N).length)*8*M (programBits N)

def programRun : List LabeledTableAddress → (LabeledTableAddress → Int) → (LabeledTableAddress → Int)
  | [],values => values
  | target::rest,values => programRun rest (programStore values target ((programExpression target).eval values))

def programCache (N : Nat) := programRun (programCells N) (fun _ => 0)

def programIntermediates : List LabeledTableAddress → (LabeledTableAddress → Int) → List Int
  | [],_ => []
  | target::rest,values => programOperandValues values (programExpression target) ++
      programIntermediates rest (programStore values target ((programExpression target).eval values))

structure RootedLabeledSpecification : Prop where
  strong : ∀ N n, 0<N → n≤N → programCache N (.strong n)=(censusStrong n : Int)
  source : ∀ N n, n+1≤N → programCache N (.source (n+1))=(source (n+1) 0 : Int)
  rooted : ∀ N n, n+1≤N → programCache N (.rooted (n+1))=(rooted (n+1) 0 : Int)
  arithmetic : ∀ N, programOperations N≤100*(N+1)^7
  operands : ∀ N, 0<N → ∀ value, value∈programIntermediates (programCells N) (fun _ => 0) →
    value.natAbs<2^(programBits N-1)
  bits : ∀ N, programBits N≤62*(N+1)^2
  bitCost : ∀ M growth, (∀ bits, 0<bits → bits≤M bits) → Monotone M →
    (∀ bits, 0<bits → M (248*bits)≤growth*M bits) → ∀ N, 0<N →
      programBitCharge M N≤(225280*growth)*(N^7*M (N*N))


def programmedReach (a n k : Nat) : Nat :=
  (programCache (a+n+k+1) (.reachable a n k)).toNat

def censusTable (address : CycleAddress) : Int := inventoryRun (censusRank address+1) address


def censusReach (pools vertices : NumericCycleProfile) : Int :=
  partitionInventorySum (cycleMass vertices) (fun output => censusTable (.reachable pools vertices output))


def censusRooted (p : NumericCycleProfile) : Int :=
  cycleSplit p (fun selected rest => censusTable (.header selected) *
    censusReach (numericRootPoolProfile selected) rest)


def censusFixed (kind : CycleFamily) (p : NumericCycleProfile) : Nat :=
  match kind with
  | .rooted loops => (censusRooted p).toNat * (if loops then 2^(cycleCount p+1) else 1)
  | .source => (censusReach unitPoolNumericProfile p).toNat
  | .strong => (censusTable (.header p)).toNat


def censusNumerator (kind : CycleFamily) (n : Nat) : Nat :=
  populationSum (fun parts : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n parts
    arithmeticCycleClassWeight profile * censusFixed kind profile)

def censusReachNat (a p o : NumericCycleProfile) : Nat :=
  (censusTable (.reachable a p o)).toNat


def censusCoStep (pointed : Bool)
    (previous : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (a p output : NumericCycleProfile) : Nat :=
  let initial : Int := if pointed then censusReachNat a (numericRootPoolProfile p) output
    else (2^numericCycleProfileCycleCount p : Nat) * (censusReachNat a p output : Int)
  (initial - cycleSplit p (fun selected rest =>
    if numericCycleProfileWeight rest=0 then 0 else
      let pool := if pointed then numericRootPoolProfile selected else selected
      inventoryConvolution (numericCycleProfileWeight pool) (numericCycleProfileWeight rest)
        (fun left => previous a selected left)
        (fun right => censusReachNat (numericCycleProfileSum a pool) rest right)
        (fun left right => inventoryMatch output left right 1))).toNat


def censusCoRun (pointed : Bool) (fuel : Nat) :
    NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat :=
  Nat.rec (fun _ _ _ => 0) (fun _ previous => censusCoStep pointed previous) fuel

def censusCo (pointed : Bool) (a p o : NumericCycleProfile) : Nat :=
  censusCoRun pointed (cycleMass p+1) a p o


def censusCoSum (pointed : Bool) (a p : NumericCycleProfile) : Nat :=
  (partitionInventorySum (cycleMass (if pointed then numericRootPoolProfile p else p))
    (fun output => (censusCo pointed a p output : Int))).toNat


def censusEndpointFixed (pointed loops : Bool) (p : NumericCycleProfile) : Nat :=
  (if pointed then
    (censusTable (.header (numericRootPoolProfile p)) +
      cycleSplit p (fun selected rest => censusTable (.header selected) *
        (censusCoSum true (numericRootPoolProfile selected) rest : Int))).toNat
   else if cycleMass p=0 then 1 else 2*censusCoSum false unitPoolNumericProfile p) *
    (if loops then 2^(cycleCount p+(if pointed then 2 else 0)) else 1)


def censusEndpointNumerator (pointed loops : Bool) (n : Nat) : Nat :=
  populationSum (fun parts : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n parts
    arithmeticCycleClassWeight profile * censusEndpointFixed pointed loops profile)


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

structure DagCoverageSpecification : Prop where
  rows : ∀ rows free mandatory, (coverageCount rows free mandatory : Int) =
    coverageRows rows free mandatory
  targets : ∀ rows mandatory free, (coverageCount rows free mandatory : Int) =
    coverageTargets rows mandatory free
  dag : ∀ n sources sinks, dagTable n sources sinks = (Nat.card (dagPopulation n sources sinks) : Int)
  nonnegative : ∀ n sources sinks, 0 ≤ dagTable n sources sinks
  flat : ∀ n, (flatStrongCount n : Int) = flatStrongFormula n

def flatCoefficients : RationalSeries := fun n => mkRat (flat n : Int) n.factorial

def denominator (tau : RationalSeries) : RationalSeries :=
  fun n => 2*sExp tau n-sOne n-2*sProduct tau (sExp tau) n

def returns (n : Nat) : Nat := Nat.card (ReturnLeafGraph (Fin (n+1)) (0 : Fin (n+1)))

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

def cTreeStep (bound : Nat) (tree : CycleFunctional) : CycleFunctional :=
  let forest := cSet bound tree
  let cone := cMul bound cX (cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne])
  let child := cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne, cScale bound (-1) tree]
  cMul bound cone child

def cKillFirst (stock : CycleFunctional) : CycleFunctional := fun observe =>
  stock (fun word => if 1 ∈ word then 0 else observe word)


def cardinalUnpointedFixed {V : Type} (action : LabelIso V V) : Nat :=
  Nat.card {graph : RootSubsetGraph V (fun _ => True) //
    PermutationInvariant action graph.val}


def cardinalCycleInventory {V : Type} (action : LabelIso V V) (length : Nat) : Nat :=
  Nat.card {orbit : PermutationOrbit action //
    Nat.card (OrbitVertexFiber action orbit)=length}


def CardinalInventoryLaw
    (claim : {V : Type} → LabelIso V V → NumericCycleProfile → Prop) : Prop :=
  ∀ (V : Type) [Finite V] (action : LabelIso V V) (profile : NumericCycleProfile),
    cardinalCycleInventory action=profile.multiplicity → claim action profile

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


def bareObservation (tables : BareClass → ElectionRationalCycleTable) : BareClass → CycleFunctional :=
  fun q => electionRationalCycleObservation (tables q)

structure BareAlgebraSpecification : Prop where
  seed : ∀ bound, bareIteration bound 0=fun _=>cZero
  closed : ∀ bound, 0<bound → bareStep bound (bareIteration bound (bound+3))=bareIteration bound (bound+3)
  stable : ∀ bound, 0<bound → ∀ fuel, bound+3≤fuel → bareIteration bound fuel=bareIteration bound (bound+3)
  unique : ∀ bound, 0<bound → ∀ candidate : BareClass → ElectionRationalCycleTable,
    (∀ q, bareStep bound (bareObservation candidate) q=bareObservation candidate q) →
      bareObservation candidate=bareIteration bound (bound+3)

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


def RowDegreeLift (R : Type u) (F : Type v) (M : Type w) (degree : R → Nat) :=
  {edges : R → Sum F M → Prop // (∀ r, ∃ t, edges r t) ∧
    (∀ m, ∃ r, edges r (.inr m)) ∧ ∀ r, Nat.card {t // edges r t} = degree r}


def ExitDegreeLift (R : Type u) (T : Type v) (required : T → Prop) (degree : T → Nat) :=
  {edges : T → R → Prop // (∀ r, ∃ t, edges t r) ∧
    (∀ t, required t → ∃ r, edges t r) ∧ ∀ t, Nat.card {r // edges t r} = degree t}


def ShiftedExitDegreeLift (R : Type u) (T : Type v) (required : T → Prop)
    (base degree : T → Nat) :=
  {edges : T → R → Prop // (∀ r, ∃ t, edges t r) ∧
    (∀ t, required t → ∃ r, edges t r) ∧ ∀ t, base t + Nat.card {r // edges t r} = degree t}


structure RefinedLiftSpecification : Prop where
  rows : ∀ {R : Type u} {F : Type v} {M : Type w} (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat),
    degreePolynomialCoefficient (displayedRefinedLiftPolynomial rows free mandatory) degree =
      (Nat.card (RowDegreeLift R F M degree) : Int)
  exits : ∀ {R : Type u} {T : Type v} (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (degree : T → Nat),
    degreePolynomialCoefficient (refinedExitLiftPolynomial rows targets required) degree =
      (Nat.card (ExitDegreeLift R T required degree) : Int)
  shifted : ∀ {R : Type u} {T : Type v} (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (base degree : T → Nat),
    degreePolynomialCoefficient
      (degreePolynomialMapProfile (exitLiftAddBase base) (refinedExitLiftPolynomial rows targets required)) degree =
      (Nat.card (ShiftedExitDegreeLift R T required base degree) : Int)
  column : ∀ {R : Type u} {T : Type v} (rows : FiniteListing R) (t : T)
    (needed : Prop) (degree : T → Nat),
    degreePolynomialCoefficient (requiredTargetColumnPolynomial rows t needed) degree =
      if (∀ other, other ≠ t → degree other = 0) ∧ (needed → 0 < degree t)
      then (rows.elements.length.choose (degree t) : Int) else 0
  bound : ∀ {R : Type u} {F : Type v} {M : Type w} (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) (r : R),
    free.elements.length + mandatory.elements.length < degree r →
      degreePolynomialCoefficient (displayedRefinedLiftPolynomial rows free mandatory) degree = 0
  add : ∀ {R : Type u} {F : Type v} {M : Type w} (free : FiniteListing F) (mandatory : FiniteListing M)
    (edges : R → Sum F M → Prop) (r : R), Nat.card {t // edges r t} =
      Nat.card {t // edges r (.inl t)} + Nat.card {t // edges r (.inr t)}
  escapes : ∀ {F : Type v} (frees : FiniteListing F) (internal : F → Nat) (chosen : Nat),
    Nat.card (LiftEscapeChoices F internal chosen) =
      if Nat.card {f // internal f = 0} ≤ chosen then
        (frees.elements.length - Nat.card {f // internal f = 0}).choose
          (chosen - Nat.card {f // internal f = 0}) else 0

def TowerLevelSelection (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (q : Nat)
    (edges : LevelNumericInputVertex dimension marks children returned →
      LevelNumericInputVertex dimension marks children returned → Prop) : Prop :=
  (∀ child, (Nat.card {target // edges (levelNumericChildVertex dimension marks children returned child) target},
    decide (∃ r, towerLevelReturn dimension marks children returned=some r ∧
      edges (levelNumericChildVertex dimension marks children returned child) r)) =
      ((word child).1.val,(word child).2)) ∧
  Nat.card {source // ∃ r, towerLevelReturn dimension marks children returned=some r ∧ edges source r}=q


abbrev TowerLevelFiber (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (q : Nat) :=
  {graph : TowerLevelGraph dimension marks children returned //
    TowerLevelSelection dimension marks children returned word q graph.val}


def towerLevelCoefficient (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (q : Nat) : Nat :=
  if marks+children+returned.toNat≤dimension then
    Nat.card (TowerLevelFiber dimension marks children returned word q) else 0


def towerRootCoefficient (vertices children marks : Nat)
    (degrees : Fin children → Fin (vertices-1+1)) : Nat :=
  if vertices=0 then 0 else towerLevelCoefficient (vertices-1) marks children false
    (fun child => (degrees child,false)) 0

structure TowerRecursiveSpecification : Prop where
  recurrence : ∀ dimension marks children returned target,
    towerLevelValue dimension marks children returned target=
      towerLevelStep towerLevelValue dimension marks children returned target
  smaller : ∀ dimension marks children returned target (first second : RecursiveLevelLookup),
    (∀ size, size<dimension → ∀ a b flag key, first size a b flag key=second size a b flag key) →
    towerLevelStep first dimension marks children returned target=
      towerLevelStep second dimension marks children returned target
  fuel : ∀ fuel dimension, dimension<fuel → ∀ marks children returned target,
    towerLevelFuel fuel dimension marks children returned target=
      towerLevelValue dimension marks children returned target
  invalid : ∀ dimension marks children returned target,
    ¬ marks+children+bitValue returned≤dimension → towerLevelValue dimension marks children returned target=0
  graph : ∀ {V : Type u} (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V},
    LevelSlotColorSpec h marks children ret →
    ∀ target : LevelFiniteRefinedKey (listing.elements.length-1) (selectionSize listing.elements children),
    Nat.card {graph : LevelMarkedFlatGraph V h (fun vertex => marks vertex ∨ children vertex) ret //
      levelActualRefinedKeySelection listing h children ret (levelFiniteRefinedEntry target)
        (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) graph.val}=
      towerLevelValue (listing.elements.length-1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome target
  named : ∀ dimension marks children returned word returnIn,
    towerNamedCoefficient dimension marks children returned word returnIn=
      towerLevelCoefficient dimension marks children returned word returnIn
  root : ∀ vertices children marks degrees,
    towerRootLevelCoefficient vertices children marks degrees=towerRootCoefficient vertices children marks degrees
  orbit_positive : ∀ {dimension children : Nat} (word : LevelChildDegreeWord dimension children),
    0<recursiveWordMultiplicity word
  exact_division : ∀ dimension marks children returned word returnIn,
    marks+children+bitValue returned≤dimension → recursiveWordMultiplicity word ∣
      towerLevelMarginal dimension marks children returned (recursiveChildReturnCheck word returnIn)

def bareBranchCondition {V : Type} (edges : Sum (Fin 2) V→Sum (Fin 2) V→Prop) : Prop :=
  let first := Sum.inl bareFirst
  let last := Sum.inl bareLast
  let closure := electionOriginalPoleClosure edges first last true true
  Loopless edges ∧ RobustSupport closure (fun _=>True) ∧ NoK4Minor (UndirectedSupport closure) ∧
    Nonempty V ∧ Strong (fun a b=>edges (Sum.inr a) (Sum.inr b) ∨ edges (Sum.inr b) (Sum.inr a)) ∧
    ¬edges first last ∧ ¬edges last first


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


structure CardinalBareGraphSpecification : Prop where
  algebra : BareAlgebraSpecification
  normalization : CardinalInventoryLaw (fun action profile =>
    ∀ bound, 0<bound → ∀ q, bareCoefficient bound q profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (barePhysicalCount action q : Int) (numericCycleCentralizerFactor profile) else 0)


def bareBlockPhysicalCount {V : Type} (action : LabelIso V V) : Nat :=
  Nat.card {graph : {edges : V→V→Prop // ElectionOriginalProperBlockCondition edges} //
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


structure RootedStructureSpecification : Prop where
  hu : ∀ n (E : Fin n → Fin n → Prop) h, Flow E h →
    (T1T2Collapse E h ↔ HUreducible E h)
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

structure CardinalStructureSpecification : Prop where
  rootedStructure : RootedStructureSpecification
  everyRootGeometry : EverywhereGeometrySpecification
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
  rootedCycleIndex : CardinalCycleSpecification
  closedUnpointedCycleIndex : CardinalBareUnpointedSpecification

theorem cycle_vertex_positive (p : NumericCycleProfile) (v : CycleVertices p) : 0<v.1.1.val := by sorry

def cycleSuccessor (p : NumericCycleProfile) (v : CycleVertices p) : CycleVertices p :=
  ⟨v.1,⟨(v.2.val+1)%v.1.1.val,Nat.mod_lt _ (cycle_vertex_positive p v)⟩⟩


def rootedCycleSuccessor (p : NumericCycleProfile) : Option (CycleVertices p) → Option (CycleVertices p) :=
  Option.map (cycleSuccessor p)


def cycleFixedStrong (p : NumericCycleProfile) : Nat :=
  Nat.card {E : Option (CycleVertices p) → Option (CycleVertices p) → Prop //
    Strong E ∧ Loopless E ∧ T1T2Collapse E none ∧
      ∀ a b, E a b ↔ E (rootedCycleSuccessor p a) (rootedCycleSuccessor p b)}


structure RootedInventorySpecification : Prop where
  fixed : ∀ address, inventoryTransition censusTable address=censusTable address
  unique : ∀ values : CycleAddress → Int,
    (∀ address, inventoryTransition values address=values address) → values=censusTable
  header : ∀ p, censusTable (.header p)=(cycleFixedStrong p : Int)
  classes : ∀ kind n (h : Fin n), cycleOrbitCount kind n h=censusNumerator kind (n-1)/(n-1).factorial
  divisible : ∀ kind n, n.factorial ∣ censusNumerator kind n
  endpoints : ∀ pointed loops n (h t : Fin n), t≠h →
    censusEndpointNumerator pointed loops (n-2)=endpointOrbitCount pointed loops n h t*(n-2).factorial
  endpointClasses : ∀ pointed loops n (h t : Fin n), t≠h →
    endpointOrbitCount pointed loops n h t=censusEndpointNumerator pointed loops (n-2)/(n-2).factorial

structure RootedEnumerationSpecification : Prop where
  identities : IdentitySpecification
  labeled : RootedLabeledSpecification ∧
    ∃ T F, RootedSinkSpecification programmedReach T ∧ RootedExitSpecification programmedReach F
  equivariant : RootedInventorySpecification

theorem gamma_block_determinant {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V)
    (periods : ∀ v, 0 < (nodes v).fst) (payloads : ∀ v d, d ∈ (nodes v).snd → 0 < d) :
    let retained := (electionT2ActualRetainedNonrootWord vertices choice.fst (gammaExcluded choice)).map nodes
    let absent := (electionT2ActualExcludedWord vertices (gammaExcluded choice)).map nodes
    gammaDeterminant (finListing (retained.length+absent.length))
      (gammaMinor (electionT2EqSourceTreeTupleNodes (nodes choice.fst) retained absent)
        ((List.finRange (retained.length+absent.length+1)).take (retained.length+1))) =
      (gammaTreeSum nodes choice.fst (fun v => ¬ gammaExcluded choice v) : Int) := by sorry

theorem gamma_partition_word_length {I : Type} [Finite I]
    (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) :
    (gammaPartitionWord cycles nodes partition choices).length = Nat.card (Quotient partition) := by sorry

theorem gamma_partition_word_strictly_shorter {I : Type} [Finite I]
    (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I)
    (different : partition ≠ discretePartition I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) :
    (gammaPartitionWord cycles nodes partition choices).length < Nat.card I := by sorry

theorem gamma_choice_finite (V : Type) [Finite V] : Finite (GammaChoice V) := by sorry

attribute [local instance] gamma_choice_finite

theorem gamma_listing_finite {V : Type} (vertices : FiniteListing V) : Finite V := by sorry

theorem core_listing_finite {A : Type u} (vertices : FiniteListing A) : Finite A := by sorry

def coreFrameProduct {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) : Nat :=
  letI := core_listing_finite core.vertices
  populationProduct (fun q => coreCellFactor (Nat.card {a : V // frame.label a = q})
    (Nat.card {r : core.carrier // core.relation q r}))


def corePopulationProduct (core : MarkedStrongState.{u}) {added : Nat} (counts : CorePopulations core added) : Nat :=
  letI := core_listing_finite core.vertices
  populationProduct (fun q => coreCellFactor (1+coreExtraCount core counts q)
    (Nat.card {r : core.carrier // core.relation q r}))


def coreInflationSum (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A) : Int :=
  letI := core_positions_finite core
  populationSum (fun counts : CorePopulations core extras.elements.length =>
    (coreMultinomial core extras counts : Int) * (corePopulationProduct core counts : Int))


structure CoreCountingSpecification : Prop where
  header : ∀ state : MarkedStrongState.{u}, ∀ v,
    canonicalMarkedCoreVertex state state.header = canonicalMarkedCoreVertex state v → state.header = v
  marks : ∀ state : MarkedStrongState.{u}, ∀ a b, state.marks a →
    canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state b → a = b
  maximal : ∀ state : MarkedStrongState.{u}, ∀ S e,
    MaximalMarkedCleanHierarchyRegion state S e → ∀ v,
      canonicalMarkedCoreVertex state v = canonicalMarkedCoreVertex state e ↔ S v
  eachRoot : ∀ state : MarkedStrongState.{u}, ∀ v,
    (v = state.header ∨ state.marks v) →
      (T1T2Collapse state.relation v ↔
        T1T2Collapse (canonicalMarkedCoreRelation state) (canonicalMarkedCoreVertex state v))
  joint : ∀ state : MarkedStrongState.{u},
    state.AllMarksValid ↔ (canonicalMarkedCleanCore state).AllMarksValid
  shape : ∀ state : MarkedStrongState.{u}, CoreSelfcoreShape (canonicalMarkedCleanCore state)
  maximalPosition : ∀ state : MarkedStrongState.{u}, ∀ region : CanonicalCleanRegion state,
    CanonicalInflatablePosition (canonicalMarkedCleanCore state) (canonicalMarkedCoreVertex state region.val.2)
  positions : ∀ state : MarkedStrongState.{u}, ∀ q,
    CanonicalInflatablePosition (canonicalMarkedCleanCore state) q →
      ∃ region : CanonicalCleanRegion state, canonicalMarkedCoreVertex state region.val.2 = q ∧
        ∀ other : CanonicalCleanRegion state, canonicalMarkedCoreVertex state other.val.2 = q → other = region
  frameCount : ∀ (core : MarkedStrongState.{u}) (V : Type v) (frame : CanonicalCoreInflationFrame core V),
    Nat.card (CanonicalInflationFiber frame) = coreFrameProduct frame
  markedFrameCount : ∀ (core : MarkedStrongState.{u}) (V : Type v) (frame : CanonicalCoreInflationFrame core V),
    Nat.card (CoreMarkedFrameFiber frame) = if core.AllMarksValid then coreFrameProduct frame else 0
  allocationCount : ∀ (core : MarkedStrongState.{u}) (A : Type v) (extras : FiniteListing A)
    (loopless : Loopless core.relation) (shape : CoreSelfcoreShape core),
    (Nat.card (CanonicalInflationUnframedGraphs core extras loopless shape) : Int) = coreInflationSum core extras
  markedAllocationCount : ∀ (core : MarkedStrongState.{u}) (A : Type v) (extras : FiniteListing A)
    (loopless : Loopless core.relation) (shape : CoreSelfcoreShape core),
    (Nat.card (CoreMarkedUnframedFiber core extras loopless shape) : Int) =
      if core.AllMarksValid then coreInflationSum core extras else 0

theorem refined_degree_rows_finite (total targets : Nat) (oldShot eligible : Bool) :
    Finite (LayerRefinedProductionDegreeRow total targets oldShot eligible) := by sorry

def refinedClassMass (targets : Nat) (eligible : Bool) (classes : LayerRefinedProductionClasses)
    (observe : LayerRefinedProductionClassKey → Int) : Int :=
  classes.foldr (fun entry prior observe =>
    letI := refined_degree_rows_finite entry.snd targets entry.fst.snd eligible
    populationSum (fun row : LayerRefinedProductionDegreeRow entry.snd targets entry.fst.snd eligible =>
      (refinedDegreeWeight entry.snd targets entry.fst.snd eligible row : Int) * prior
        (fun tail => observe (layerRefinedProductionJoinClassKeys
          (layerRefinedProductionDegreeRowClasses entry.fst.fst entry.snd targets entry.fst.snd eligible row,
            layerRefinedProductionDegreeRowShots entry.snd targets entry.fst.snd eligible row) tail))))
    (fun observe => observe ([],0)) observe

def refinedFixedClassMass {C : Type u} (cones : FiniteListing C) (width : Nat)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (observe : LayerRefinedProductionClassKey → Int) : Int :=
  let oldCap := width-layerRefinedProductionCacheRemaining cones cache
  let jointCap := oldCap+max summary.previousTargets summary.olderTargets
  let childCap := layerRefinedProductionFixedChildCap cones width cache chosen fresh pickedReturn
  refinedClassMass summary.previousTargets summary.previousReturn
    (layerRefinedProductionPreviousClasses cache.previousPhysical) (fun previous =>
      refinedClassMass summary.olderTargets summary.olderReturn cache.olderPhysical (fun older =>
        observe (layerRefinedProductionCanonicalClassKey childCap
          (layerRefinedProductionCanonicalClassKey jointCap (layerRefinedProductionJoinClassKeys previous older)))))

def sharedRefinedRecord {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : LayerRefinedProductionCacheData C)
    (record : LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache))
    (lookup : RefinedRawLookup C) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  if layerPlainProductionCacheFirstCheck cones (layerRefinedProductionCachePlain cache)=true then
    refinedRawObservation lookup key histogram
      (layerRefinedProductionInitialTransition cones cache chosen fresh pickedReturn)
  else scalarIncomingMass cones focus (layerRefinedProductionCachePlain cache) chosen fresh pickedReturn
    (fun summary => refinedFixedClassMass cones width cache chosen fresh pickedReturn summary
      (fun outcome => refinedRawObservation lookup key histogram
        (layerRefinedProductionClassTransition cache chosen fresh pickedReturn summary outcome)))


def sharedRefinedStep {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : LayerRefinedProductionCacheData C)
    (lookup : RefinedRawLookup C) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  letI := scalar_records_finite cones focus (layerRefinedProductionCachePlain cache)
  populationSum (fun record : LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache) =>
    (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
      sharedRefinedRecord cones focus width cache record lookup key histogram)


def sharedRefinedFuel {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width fuel : Nat) : RefinedRawLookup C :=
  Nat.rec (fun cache key histogram => refinedTransferZero cones cache key histogram)
    (fun _ prior cache key histogram => refinedTransferZero cones cache key histogram +
      sharedRefinedStep cones focus width cache prior key histogram) fuel

def sharedRefinedValue {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : LayerRefinedProductionCacheData C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  sharedRefinedFuel cones focus width (layerRefinedProductionCacheRemaining cones cache) cache key histogram

def sharedRefinedRoot {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  let cache := layerRefinedProductionRootCache C (frees.elements.length-bitValue ret.isSome) ret.isSome
  if ∀ c, ¬allowed c → ∃ a, forest.val a=some c then
    sharedRefinedValue cones forest.val (layerRefinedProductionCacheRemaining cones cache) cache key histogram else 0


structure SharedRefinedSpecification : Prop where
  recurrence : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) → ∀ width (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus width cache) key histogram,
    sharedRefinedValue cones focus width cache key histogram=refinedTransferZero cones cache key histogram +
      sharedRefinedStep cones focus width cache (sharedRefinedValue cones focus width) key histogram
  fuel : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) → ∀ width fuel (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus width cache) key histogram,
    layerRefinedProductionCacheRemaining cones cache≤fuel →
      sharedRefinedFuel cones focus width fuel cache key histogram=sharedRefinedValue cones focus width cache key histogram
  smaller : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) width
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    (first second : RefinedRawLookup C),
    (∀ child (childValid : LayerRefinedProductionCacheValid cones focus width child),
      layerRefinedProductionCacheRemaining cones child<layerRefinedProductionCacheRemaining cones cache →
      ∀ key histogram, first child key histogram=second child key histogram) →
    ∀ key histogram, sharedRefinedStep cones focus width cache first key histogram=
      sharedRefinedStep cones focus width cache second key histogram
  root : ∀ {C : Type u} {F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) key histogram,
    sharedRefinedRoot cones frees forest allowed ret key histogram=
      layerAssemblyMass cones frees forest allowed ret (refinedGraphWeight cones frees ret key histogram)

theorem refined_fresh_rows_finite (fresh : Nat) :
    Finite (NumericPopulationRow fresh layerOutgoingCellClasses) := by sorry

theorem layer_configurations_finite {C : Type u} {F : Type v} {V : Type w}
    (vertices : FiniteListing V) (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) :
    Finite {config : LayerIncomingConfiguration profiles // LayerRegimeConfigurationCompatible profiles regimes config} := by sorry

def layerKernel {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int) : Int :=
  letI := layer_assignments_finite vertices profiles
  populationSum (fun regimes : {regimes : V → LayerIncomingRegime // LayerRegimeAssignmentEnabled profiles regimes} =>
    letI := layer_configurations_finite vertices frees profiles regimes.val
    layerRegimeAssignmentSign vertices regimes.val * populationSum
      (fun config : {config : LayerIncomingConfiguration profiles //
        LayerRegimeConfigurationCompatible profiles regimes.val config} => weight config.val))


def layerPrefixKernel {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) : Int :=
  layerKernel (layerPlacedNodeListing cones frees plan) frees (layerPrefixProfile plan)
    (fun config => weight (layerPrefixGraphFromOptional plan
      ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward config)))


def layerWholeKernel {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) (weight : LevelAssemblyData C F → Int) : Int :=
  letI := layer_positions_finite cones frees forest
  populationSum (fun position : FullLayerPosition cones frees forest =>
    layerPrefixKernel cones frees (fullLayerPositionPlan cones frees forest ret position)
      (fun graph => weight (fullLayerRawAssemblyData cones frees forest ret position graph)))


def layerEvaluator {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyData C F → Int) : Int :=
  if ∀ c, ¬ allowed c → ∃ a, forest.val a = some c then layerWholeKernel cones frees forest ret weight else 0


theorem layer_rows_finite {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V)
    (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime) :
    Finite (LayerSourceRows profiles regimes) := by sorry

def layerRowKernel {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) : Int :=
  let vertices := layerPlacedNodeListing cones frees plan
  let profiles := layerPrefixProfile plan
  letI := layer_assignments_finite vertices profiles
  populationSum (fun regimes : {regimes : LayerPlacedNode plan → LayerIncomingRegime //
      LayerRegimeAssignmentEnabled profiles regimes} =>
    letI := layer_rows_finite vertices frees profiles regimes.val
    layerRegimeAssignmentSign vertices regimes.val * populationSum (fun rows : LayerSourceRows profiles regimes.val =>
      weight (layerPrefixGraphFromOptional plan ((layerIncomingOptionalEdgeLabels profiles).forward
        (layerSourceColumns profiles regimes.val rows)))))


structure LayerSieveSpecification : Prop where
  column : ∀ {C : Type u} {F : Type v} (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F),
    letI := layer_regimes_finite
    populationSum (layerIncomingRegimeWeight profile bits) = if LayerColumnGood profile bits then 1 else 0
  configurations : ∀ {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int),
    layerKernel vertices frees profiles weight = layerGoodMass vertices frees profiles weight
  prefixGraphs : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int),
    layerPrefixKernel cones frees plan weight = layerPrefixMass cones frees plan weight
  sourceRows : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int),
    layerRowKernel cones frees plan weight = layerPrefixKernel cones frees plan weight
  whole : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    (∀ c, ¬ allowed c → ∃ a, forest.val a = some c) →
      layerWholeKernel cones frees forest ret weight = layerAssemblyMass cones frees forest allowed ret weight
  invalid : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    (¬ ∀ c, ¬ allowed c → ∃ a, forest.val a = some c) →
      layerAssemblyMass cones frees forest allowed ret weight = 0
  evaluator : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    layerEvaluator cones frees forest allowed ret weight = layerAssemblyMass cones frees forest allowed ret weight
  count : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F),
    layerEvaluator cones frees forest allowed ret (fun _ => 1) = (Nat.card (FixedFocusLevelAssembly forest allowed ret) : Int)

theorem focus_portals_finite {C : Type u} (cones : FiniteListing C)
    (up portals : C → Prop) (inside outside : Nat) : Finite (PortalTargetSet cones up portals inside outside) := by sorry

def focusPortalMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (up allowed : C → Prop) (inside outside : Nat) (shape : RootedFocusForest C)
    (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  letI := focus_portals_finite cones up (fun c => ¬ allowed c) inside outside
  populationSum (fun targeted : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside =>
    focusShapeMass cones frees shape (portalTargetTag up targeted.val) allowed ret weight)


structure FocusOrbitSpecification : Prop where
  graft : ∀ {C : Type u} (cones : FiniteListing C) (forest : RootedFocusForest C),
    ∃ tree : RootedParentTree (Sum Unit C) (.inl ()), tree.parent = focusGraftParent forest
  inverse : ∀ {C : Type u} (cones : FiniteListing C) (tree : RootedParentTree (Sum Unit C) (.inl ())),
    ∃! forest : RootedFocusForest C, focusGraftParent forest = tree.parent
  factorial : ∀ {C : Type u} (cones : FiniteListing C) (shape : RootedFocusForest C) (tag : C → Bool × Bool),
    (∀ color, Nat.card {c // focusChartTag shape c = color} = Nat.card {c // tag c = color}) →
      Nat.card (FocusMarkedShapeFamily shape tag) = focusMultiplicity shape
  weighted : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (shape : RootedFocusForest C) (tag : C → Bool × Bool) (base : FocusMarkedShapeFamily shape tag)
    (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat),
    (∀ color, Nat.card {c // focusChartTag shape c = color} = Nat.card {c // tag c = color}) →
      focusShapeMass cones frees shape tag allowed ret weight =
        focusMultiplicity shape * focusAssemblyMass cones frees base.val allowed ret weight
  complete : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat),
    focusWholeMass cones frees allowed ret weight = focusCompressedMass cones frees allowed ret weight
  portals : ∀ {C : Type u} (cones : FiniteListing C) (up portals : C → Prop) (inside outside : Nat),
    Nat.card (PortalTargetSet cones up portals inside outside) = focusPortalFactor up portals inside outside
  portalWeighted : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (up allowed : C → Prop) (inside outside : Nat)
    (base : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside)
    (shape : RootedFocusForest C) (tags : ∀ c, focusChartTag shape c = portalTargetTag up base.val c)
    (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat),
    focusPortalMass cones frees up allowed inside outside shape ret weight =
      focusPortalFactor up (fun c => ¬ allowed c) inside outside * focusMultiplicity shape *
        focusAssemblyMass cones frees shape allowed ret weight

section
variable {V : Type u} [Finite V]
instance finitePartitions [Finite V] : Finite (Setoid V) := by sorry

end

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
instance finitePartitionBlock [Finite V] (partition : Setoid V) (block : Quotient partition) :
    Finite (PartitionBlock partition block) := by sorry

end

section
variable {V : Type u} [Finite V]
def partitionCapacity (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop)
    (block : Quotient partition) : Nat :=
  2^retainedMass (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val)-1

end

section
variable {V : Type u} [Finite V]
def unsignedBlock (weight : V → Nat) (allowed : V → Prop) : Nat :=
  if Nat.card V=1 then Nat.card {v : V // allowed v} else
    populationSum (fun v : {v : V // allowed v} => 2^weight v.val-1) ^ (Nat.card V-2) *
      populationSum (fun v : {v : V // allowed v} =>
        (2^weight v.val-1)*2^(retainedMass weight allowed-weight v.val))

end

section
variable {V : Type u} [Finite V]
def partitionFactor (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) : Nat :=
  populationProduct (fun block : Quotient partition =>
    unsignedBlock (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val)) *
      headerMass (partitionCapacity partition weight allowed)

end

section
variable {V : Type u} [Finite V]
def partitionSign (partition : Setoid V) : Int :=
  if Nat.card (Quotient partition)=Nat.card V then 0 else
    (-1 : Int)^(Nat.card V-Nat.card (Quotient partition)+1)

end

section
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

theorem gamma_compiler_equation (word : List GammaNode) :
    gammaCompiler word = gammaCompilerStep word (fun next smaller => gammaCompiler next) := by sorry

theorem gamma_unit_census {V : Type} [Finite V] (action : LabelIso V V) :
    gammaPhysicalCensus action (fun _ => [1]) = (Nat.card (GammaFixedGraph action) : Int) := by sorry

theorem gamma_empty_census (action : LabelIso (Fin 0) (Fin 0))
    (gamma : PermutationOrbit action → List Nat) : gammaPhysicalCensus action gamma = 0 := by sorry

theorem gamma_singleton_census {V : Type} [Finite V] [Subsingleton V] (base : V)
    (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat) :
    gammaPhysicalCensus action gamma = 1 := by sorry

section
variable {V : Type u} [Finite V]
def ordinaryListing (V : Type u) [Finite V] : FiniteListing V := by
  classical
  letI := Fintype.ofFinite V
  exact ⟨Finset.univ.toList,Finset.nodup_toList _,by intro v; simp⟩

end

section
variable {V : Type u} [Finite V]
instance finiteFanBlocks [Finite V] (a b : V) : Finite (AnchoredBlock V a b) := by sorry

end

section
variable {V : Type u} [Finite V]
def fanEndpoint (root : V) (fallback : Nat) (observe : V → Nat) : Nat :=
  if Nat.card {v : V // v≠root}=0 then fallback else
    (Nat.card {v : V // v≠root}-1).factorial *
      populationSum (fun v : {v : V // v≠root} => observe v.val)

end

section
variable {V : Type u} [Finite V]
def flatFanMass (capacity : V → Nat) (a b : V) (different : b≠a)
    (observe : V → Nat) : Nat :=
  capacity a^(Nat.card V-1) *
    populationProduct (fun v : {v : V // v≠a} => capacity v.val) *
    fanEndpoint (⟨b,different⟩ : {v : V // v≠a}) (observe b) (fun v => observe v.val)

end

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

section
variable {V : Type u} [Finite V]
instance finiteTwoRootGraphs [Finite V] (a b : V) : Finite (TwoHeaderStrongGraph V a b) := by sorry

end

section
variable {V : Type u} [Finite V]
def twoRootMass (capacity : V → Nat) (a b : V) : Nat :=
  populationSum (fun graph : TwoHeaderStrongGraph V a b => massWeight capacity graph.val)

end

section
variable {V : Type u} [Finite V]
instance finiteTerminalGraphs [Finite V] (a b : V) : Finite {E : V → V → Prop // TwoRootTerminal E a b} := by sorry

end

section
variable {V : Type u} [Finite V]
def predecessorMass (capacity : V → Nat) (a b p : V) : Nat :=
  populationSum (fun graph : TwoRootTerminalGraph V a b =>
    if graph.val p a then massWeight capacity graph.val else 0)

end

section
variable {V : Type u} [Finite V]
def terminalMass (capacity : V → Nat) (a b : V) : Nat :=
  populationSum (fun graph : {E : V → V → Prop // TwoRootTerminal E a b} => massWeight capacity graph.val)

end

section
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

structure NormalizedStatisticsSpecification : Prop where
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
  determinant : GammaDeterminantSpecification
  someProducer : CompiledSomeElectionSpecification
  everyProducer : BareEveryElectionSpecification
  core : CoreCountingSpecification.{u,v}
  levels : LevelConjunctionSpecification.{u}
  dagTables : DagCoverageSpecification ∧ RefinedDagSpecification
  flatMaster : FlatMasterSpecification.{u}
  refinedLifts : RefinedLiftSpecification.{u,v,w}
  focusOrbits : FocusOrbitSpecification.{u,v}
  layerSieve : LayerSieveSpecification.{u,v,w}
  plainTransfer : TowerPlainSpecification.{u}
  refinedTransfer : SharedRefinedSpecification.{u}
  recursiveLevels : TowerRecursiveSpecification.{u}
  physicalTowers : TowerPopulationSpecification.{u}
  closedTowers : ClosedTowerSpecification

structure CompletePrincipalSpecification : Prop where
  rooted : RootedEnumerationSpecification
  structureAndEveryRoot : CardinalStructureSpecification
  statisticsAndElections : NormalizedStatisticsSpecification.{u,v,w}

theorem complete_principal_package : CompletePrincipalSpecification.{u,v,w} := by sorry

section
variable {V : Type u}
theorem focus_parents_exist {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E h) :
    Nonempty (DominatorParents E h) := by sorry

theorem focus_longest_path_layers (vertices : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) {root : V} (flow : Flow E root) :
    ∃ rank : V → Nat, rank root = 0 ∧ (∀ a b, E a b → rank a < rank b) ∧
      (∀ v, v ≠ root → ∃ u, E u v ∧ rank v = rank u + 1) ∧
      (∀ v, (∀ xs, Path E root xs v → xs.length ≤ rank v) ∧
        ∃ xs, Path E root xs v ∧ xs.length = rank v) ∧
      ∀ other : V → Nat, (∀ v xs, Path E root xs v → xs.length ≤ other v) →
        (∀ v, ∃ xs, Path E root xs v ∧ xs.length = other v) → other = rank := by sorry

end

end ReducibleFlow.Statement
