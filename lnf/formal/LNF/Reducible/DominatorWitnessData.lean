module

public import LNF.JungleIntervals
import LNF.Reducible.AcyclicForest
public import LNF.Reducible.EntryRoot
public import DominatorTree

@[expose] public section

/-!
The manuscript's four-real-vertex dominator witness. Arithmetic tree data,
both valid input configurations, exact insertion, reachability and DAG
properties are proved internally. The actual static loop forests are then
derived as empty; no supplied oracle, desired forest or dominator table is
used as a correctness assumption.
-/

set_option autoImplicit false
namespace LNF.Reducible.DomWitness
open LNF ReducibleFlow.Formal

inductive Vertex where
  | r | a | v | b
  deriving DecidableEq, Repr

local instance vertexForall (p : Vertex → Prop) [DecidablePred p] : Decidable (∀ node, p node) :=
  decidable_of_iff (p .r ∧ p .a ∧ p .v ∧ p .b) (by
    constructor
    · rintro ⟨hr, ha, hv, hb⟩ node
      cases node <;> assumption
    · intro all
      exact ⟨all .r, all .a, all .v, all .b⟩)

local instance vertexExists (p : Vertex → Prop) [DecidablePred p] : Decidable (∃ node, p node) :=
  decidable_of_iff (p .r ∨ p .a ∨ p .v ∨ p .b) (by
    constructor
    · intro one
      rcases one with hr | ha | hv | hb
      · exact ⟨.r, hr⟩
      · exact ⟨.a, ha⟩
      · exact ⟨.v, hv⟩
      · exact ⟨.b, hb⟩
    · rintro ⟨node, included⟩
      cases node <;> simp only [included, true_or, or_true])

local instance optionForall (p : Option Vertex → Prop) [DecidablePred p] : Decidable (∀ node, p node) :=
  decidable_of_iff (p none ∧ ∀ node : Vertex, p (some node)) (by
    constructor
    · rintro ⟨root, real⟩ node
      cases node with
      | none => exact root
      | some node => exact real node
    · intro all
      exact ⟨all none, fun node => all (some node)⟩)

def vertices : List Vertex := [.r, .a, .v, .b]

def parent : Vertex → Option Vertex
  | .r => none
  | .a => some .r
  | .v => some .a
  | .b => some .r

def pre : Option Vertex → Nat
  | none => 0
  | some .r => 1
  | some .a => 2
  | some .v => 3
  | some .b => 6

def post : Option Vertex → Nat
  | none => 9
  | some .r => 8
  | some .a => 5
  | some .v => 4
  | some .b => 7

def data : IntervalTreeData Vertex where
  parent := parent
  pre := pre
  post := post
  interval_valid := by decide
  pre_injective := by decide
  post_injective := by decide
  interval_laminar := by decide
  events_distinct := by decide
  parent_strict := by decide
  parent_inside := by decide
  root_inside := by decide
  parent_cover := by decide

def jungle : Jungle Vertex := data.toJungle

def oldEdge : Vertex → Vertex → Bool
  | .r, .a => true
  | .a, .v => true
  | .r, .b => true
  | _, _ => false

def currentEdge (source target : Vertex) : Bool :=
  if source = .b ∧ target = .v then true else oldEdge source target

def oldInputs : CollapseInputs Vertex := ⟨vertices, oldEdge, jungle⟩
def currentInputs : CollapseInputs Vertex := ⟨vertices, currentEdge, jungle⟩

def oldGraph (source target : Vertex) : Prop := oldEdge source target = true
def currentGraph (source target : Vertex) : Prop := currentEdge source target = true

local instance oldGraphDecidable : DecidableRel oldGraph :=
  fun source target => inferInstanceAs (Decidable (oldEdge source target = true))

local instance currentGraphDecidable : DecidableRel currentGraph :=
  fun source target => inferInstanceAs (Decidable (currentEdge source target = true))

def rank : Vertex → Nat
  | .r => 3
  | .a => 2
  | .v => 0
  | .b => 1

theorem registered : ∀ node, node ∈ vertices := by decide
theorem unique : vertices.Nodup := by decide

private theorem input_valid_of_intervals (I : CollapseInputs Vertex)
    (realTree : ∀ source target, I.jungle.realTreeEdge source target → I.edge source target = true)
    (classes : ∀ source target, I.edge source target = true →
      (I.jungle.pre (some source) ≤ I.jungle.pre (some target) ∧ I.jungle.post (some target) ≤ I.jungle.post (some source)) ∨
      (I.jungle.pre (some target) ≤ I.jungle.pre (some source) ∧ I.jungle.post (some source) ≤ I.jungle.post (some target)) ∨
      I.jungle.post (some target) < I.jungle.pre (some source)) : ValidInput I := by
  constructor
  · exact realTree
  · intro source target edge
    rcases edge with ⟨realSource, realTarget, rfl, rfl, real⟩ | ⟨rfl, realTarget, rfl, _⟩
    · rcases classes realSource realTarget real with forward | back | cross
      · exact Or.inl ((I.jungle.ancestry_intervals _ _).mpr forward)
      · exact Or.inr (Or.inl ((I.jungle.ancestry_intervals _ _).mpr back))
      · exact Or.inr (Or.inr cross)
    · exact Or.inl (I.jungle.spans realTarget)

theorem oldValid : ValidInput oldInputs := input_valid_of_intervals oldInputs (by decide) (by decide)
theorem currentValid : ValidInput currentInputs := input_valid_of_intervals currentInputs (by decide) (by decide)

/-- BOTH directed graphs are DAGs, derived from finite edge/rank checks. -/
theorem oldAcyclic : Acyclic oldGraph :=
  strict_rank_acyclic oldGraph rank (by decide)

theorem currentAcyclic : Acyclic currentGraph :=
  strict_rank_acyclic currentGraph rank (by decide)

/-- The exact new edge is b->v; no other ordinary edge or jungle changes. -/
theorem single_insertion (source target : Vertex) :
    currentInputs.edge source target = if source = .b ∧ target = .v then true else oldInputs.edge source target := rfl

/-- The original graph reaches every real vertex from r. -/
theorem oldFlow : Flow oldGraph .r := by
  intro target
  cases target with
  | r => exact Reach.refl
  | a => exact reach_edge (by decide)
  | v => exact Reach.tail (reach_edge (show oldGraph .r .a from by decide)) (by decide)
  | b => exact reach_edge (by decide)

/-- Adding b->v preserves every real root-reachability fact. -/
theorem currentFlow : Flow currentGraph .r :=
  fun target => reach_mono (by decide : ∀ a b, oldGraph a b → currentGraph a b) (oldFlow target)

/-- The actual sorted static programs return the SAME exact empty
collapse state on BOTH graph inputs. This is derived, not supplied. -/
theorem emptyForests :
    collapse oldInputs = some initialState ∧ collapse currentInputs = some initialState ∧
      collapse oldInputs = collapse currentInputs := by
  have oldRun := acyclic_collapse_initial oldInputs oldValid oldAcyclic
  have currentRun := acyclic_collapse_initial currentInputs currentValid currentAcyclic
  exact ⟨oldRun, currentRun, oldRun.trans currentRun.symm⟩

end LNF.Reducible.DomWitness
