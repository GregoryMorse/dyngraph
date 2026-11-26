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
universe u
variable {V : Type u}
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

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

end

section
universe u
structure MarkedStrongState where
  carrier : Type u
  vertices : FiniteListing carrier
  relation : carrier → carrier → Prop
  header : carrier
  marks : carrier → Prop
  strong : Strong relation
  headerValid : T1T2Collapse relation header

end

section
universe u
variable {V : Type u}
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

def MarkedCleanHierarchyRegion (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (entry : state.carrier) : Prop :=
  HierarchyDescent state.relation (fun _ => True) state.header S entry ∧
    ¬ S state.header ∧ ∀ v, S v → ¬ state.marks v

def MaximalMarkedCleanHierarchyRegion (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (entry : state.carrier) : Prop :=
  MarkedCleanHierarchyRegion state S entry ∧
    ∀ T b, MarkedCleanHierarchyRegion state T b → (∀ v, S v → T v) → S = T


end

section
universe u
def canonicalCleanSameFiber (state : MarkedStrongState.{u}) (a b : state.carrier) : Prop :=
  a = b ∨ ∃ S e, MaximalMarkedCleanHierarchyRegion state S e ∧ S a ∧ S b

def CanonicalInflatablePosition (core : MarkedStrongState.{u}) (q : core.carrier) : Prop :=
  q ≠ core.header ∧ ¬ core.marks q ∧
    HierarchyDescent core.relation (fun _ => True) core.header (fun r => r = q) q

def CoreSelfcoreShape (core : MarkedStrongState.{u}) : Prop :=
  ∀ T b, HierarchyDescent core.relation (fun _ => True) core.header T b →
    ¬ T core.header → (∀ q, T q → ¬ core.marks q) → ∃ q, T = fun r => r = q

end

section
universe u v
structure CanonicalCoreInflationFrame (core : MarkedStrongState.{u}) (V : Type v) where
  vertices : FiniteListing V
  label : V → core.carrier
  entry : core.carrier → V
  entry_in : ∀ q, label (entry q) = q
  noninflatable_singleton : ∀ q, ¬ CanonicalInflatablePosition core q →
    ∀ a, label a = q → a = entry q
  core_loopless : ∀ q, ¬ core.relation q q
  core_shape : CoreSelfcoreShape core

end

section
universe u w
variable {V : Type u} {W : Type w}
def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

def StrongRootedGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ T1T2Collapse E h}

end

section
universe u v
variable {V : Type u} {Q : Type v}
def quotientRelation (E : V → V → Prop) (f : V → Q) (a b : Q) : Prop :=
  a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ E x y

end

section
universe u v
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


end

section
universe u
def CanonicalCleanRegion (state : MarkedStrongState.{u}) :=
  {candidate : (state.carrier → Prop) × state.carrier //
    MaximalMarkedCleanHierarchyRegion state candidate.1 candidate.2}

def CanonicalCoreVisible (state : MarkedStrongState.{u}) (v : state.carrier) : Prop :=
  ∀ region : CanonicalCleanRegion state, region.val.1 v → v = region.val.2

end

section
universe u v
def CanonicalInflationFiber
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) :=
  {graph : StrongRootedGraph V (frame.entry core.header) //
    (∀ a b, canonicalCleanSameFiber (canonicalInflationOriginalState frame graph) a b ↔
      frame.label a = frame.label b) ∧
    quotientRelation graph.val frame.label = core.relation ∧
    ∀ q, CanonicalCoreVisible (canonicalInflationOriginalState frame graph) (frame.entry q)}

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
def MarkedStrongState.AllMarksValid (state : MarkedStrongState.{u}) : Prop :=
  ∀ x, state.marks x → T1T2Collapse state.relation x

end

section
universe u
variable {V : Type u}
inductive Path (E : V → V → Prop) : V → List V → V → Prop where
  | nil {a} : Path E a [] a
  | cons {a b c xs} : E a b → Path E b xs c →
      a ∉ xs ++ [c] → Path E a (a :: xs) c

end

section
universe u
structure MarkedPeelBlock (state : MarkedStrongState.{u}) where
  region : state.carrier → Prop
  entry : {v // region v}
  outsideHeader : ¬ region state.header
  commonEntry : ∀ a d, ¬ region a → region d → state.relation a d → d = entry.val
  strong : ∀ a d, region a → region d → Reach (inside state.relation region) a d
  escape : ∀ a d, region a → ¬ region d → state.relation a d →
    ∀ xs, Path state.relation d xs entry.val → state.header ∈ xs ++ [entry.val]

end

section
universe u
variable {V : Type u}
def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

def Dominates (E : V → V → Prop) (root x target : V) : Prop :=
  x = root ∨ x = target ∨ ¬ Reach (deleteVertex E x) root target


def HUreducible (E : V → V → Prop) (root : V) : Prop :=
  ∃ F : V → V → Prop,
    (∀ u v, F u v → E u v) ∧
    Acyclic F ∧
    (∀ u v, E u v → ¬ F u v → Dominates E root v u)


end

section
universe u v
variable {V : Type u}
def returnRelation (E : V → V → Prop) (S : V → Prop) (b : {w // S w}) :
    Option {w // S w} → Option {w // S w} → Prop
  | some a, some d => E a.val d.val
  | some a, none => ∃ w, ¬ S w ∧ E a.val w
  | none, some d => d = b
  | none, none => False

end

section
universe u
theorem marked_peel_return_strong (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state) :
    Strong (returnRelation state.relation block.region block.entry) := by sorry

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
universe u
structure MarkedReturnContext (state : MarkedStrongState.{u}) where
  fresh : state.carrier
  different : fresh ≠ state.header
  unmarked : ¬ state.marks fresh
  deletedSink : ∀ q, ¬ deleteVertex state.relation state.header fresh q

end

section
universe u
variable {V : Type u}
def inducedRelation (E : V → V → Prop) (S : V → Prop)
    (a b : {v : V // S v}) : Prop := E a.val b.val

end

section
universe u w
variable {A : Type u} {B : Type w}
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

end

section
universe u v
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

noncomputable def optionListing (listing : FiniteListing A) : FiniteListing (Option A) :=
  listingFromCover (none :: listing.elements.map some) (by
    intro value
    cases value with
    | none => exact List.mem_cons_self
    | some a => exact List.mem_cons.mpr (Or.inr
        (List.mem_map.mpr ⟨a, listing.complete a, rfl⟩)))

end

section
universe u
variable {V : Type u}
theorem marked_maximal_clean_regions_eq_or_disjoint (state : MarkedStrongState.{u})
    (S T : state.carrier → Prop) (e f : state.carrier)
    (first : MaximalMarkedCleanHierarchyRegion state S e)
    (second : MaximalMarkedCleanHierarchyRegion state T f) :
    S = T ∨ ∀ v, S v → T v → False := by sorry

end

section
universe u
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

end

section
universe u
def MarkedLevelVertex (state : MarkedStrongState.{u}) := Component (deleteVertex state.relation state.header)

end

section
universe u
variable {V : Type u}
def componentOf (E : V → V → Prop) (v : V) : Component E :=
  Quotient.mk (sccSetoid E) v

end

section
universe u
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

def MarkedLevelFatChild (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : Prop :=
  (∃ a b, markedLevelLabel state a = q ∧ markedLevelLabel state b = q ∧ a ≠ b) ∧
    ∃ x, state.marks x ∧ markedLevelLabel state x = q

def MarkedLevelRoots (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : Prop :=
  ∃ x, state.marks x ∧ markedLevelLabel state x = q

def markedLevelRelation (state : MarkedStrongState.{u}) := quotientRelation state.relation (markedLevelLabel state)

theorem marked_level_entry_spec (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) :
    markedLevelLabel state (markedLevelEntry state q) = q ∧
      (∀ a d, ¬ (markedLevelLabel state a = q) → markedLevelLabel state d = q →
        state.relation a d → d = markedLevelEntry state q) ∧
      HUreducible (inside state.relation (fun a => markedLevelLabel state a = q)) (markedLevelEntry state q) := by sorry

theorem marked_level_child_entry_different (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) : markedLevelEntry state q ≠ state.header := by sorry

end

section
universe u v
variable {V : Type u} {Q : Type v}
def StrongFibers (E : V → V → Prop) (f : V → Q) : Prop :=
  ∀ a b, f a = f b → Reach (inside E (fun w => f w = f a)) a b

structure StrongEntryPartition (E : V → V → Prop) (label : V → Q) (entry : Q → V) : Prop where
  entryIn : ∀ q, label (entry q) = q
  fibers : StrongFibers E label
  localHU : ∀ q, HUreducible (inside E (fun a => label a = q)) (entry q)
  commonEntry : ∀ a b, E a b → label a ≠ label b → b = entry (label b)

end

section
universe u
theorem marked_level_partition (state : MarkedStrongState.{u}) :
    StrongEntryPartition state.relation (markedLevelLabel state) (markedLevelEntry state) := by sorry

end

section
universe u
variable {V : Type u}
theorem top_block_escape {E : V → V → Prop} {h t b u v : V} {xs : List V}
    (entry : ∀ a d, ¬ DeletedSCC E h t a → DeletedSCC E h t d → E a d → d = b)
    (headerIn : DeletedSCC E h t b) (member : DeletedSCC E h t u)
    (outside : ¬ DeletedSCC E h t v) (edge : E u v)
    (path : Path E v xs b) :
    (∀ w, w ∈ xs → ¬ DeletedSCC E h t w) ∧ h ∈ xs ++ [b] := by sorry

end

section
universe u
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
universe u
variable {V : Type u}
theorem return_base_reducible {E : V → V → Prop} {S : V → Prop}
    {b : {v // S v}} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E)
    (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d)
    (outsideRoot : ¬ S h) (original : T1T2Collapse E h) :
    T1T2Collapse (returnRelation E S b) (some b) ∧
      T1T2Collapse (returnRelation E S b) none := by sorry

end

section
universe u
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

inductive MarkedLevelTreeConditions : MarkedStrongState.{u} → Prop where
  | node (state : MarkedStrongState.{u})
      (level : ∀ q, MarkedLevelRoots state q → T1T2Collapse (markedLevelRelation state) q)
      (children : ∀ q, ∀ different : q ≠ markedLevelLabel state state.header,
        MarkedLevelFatChild state q →
          MarkedLevelTreeConditions ((markedLevelChildBlock state q different).returnState state)) :
      MarkedLevelTreeConditions state

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
section
universe u v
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


end

section
universe u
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

theorem level_conjunction_package : LevelConjunctionSpecification.{u} := by sorry

end

section
universe u v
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

theorem core_counting_package : CoreCountingSpecification.{u, v} := by sorry

end

end ReducibleFlow.Statement
