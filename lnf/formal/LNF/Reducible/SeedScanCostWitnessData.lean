module

public import LNF.JungleIntervals
public import LNF.Reducible.DepthCosts

@[expose] public section

/-!
A finite reachable TREE-deletion cost witness. Arithmetic data construct
both real DFS trees. The only removed ordinary edge is c->b; b is exactly
the old moved subtree, and its new tree parent is z. All other parents agree.
-/

set_option autoImplicit false
namespace LNF.Reducible.CostWitness
open LNF ReducibleFlow.Formal

inductive Vertex where
  | u | a | c | b | z
  deriving DecidableEq, Repr

local instance vertexForall (p : Vertex → Prop) [DecidablePred p] : Decidable (∀ node, p node) :=
  decidable_of_iff (p .u ∧ p .a ∧ p .c ∧ p .b ∧ p .z) (by
    constructor
    · rintro ⟨hu, ha, hc, hb, hz⟩ node
      cases node <;> assumption
    · intro all
      exact ⟨all .u, all .a, all .c, all .b, all .z⟩)

local instance vertexExists (p : Vertex → Prop) [DecidablePred p] : Decidable (∃ node, p node) :=
  decidable_of_iff (p .u ∨ p .a ∨ p .c ∨ p .b ∨ p .z) (by
    constructor
    · intro one
      rcases one with hu | ha | hc | hb | hz
      · exact ⟨.u, hu⟩
      · exact ⟨.a, ha⟩
      · exact ⟨.c, hc⟩
      · exact ⟨.b, hb⟩
      · exact ⟨.z, hz⟩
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

def vertices : List Vertex := [.u, .a, .c, .b, .z]
def moved : List Vertex := [.b]

def oldParent : Vertex → Option Vertex
  | .u => none
  | .a => some .u
  | .c => some .a
  | .b => some .c
  | .z => some .c

def currentParent : Vertex → Option Vertex
  | .u => none
  | .a => some .u
  | .c => some .a
  | .b => some .z
  | .z => some .c

def oldPre : Option Vertex → Nat
  | none => 0
  | some .u => 1
  | some .a => 2
  | some .c => 3
  | some .b => 4
  | some .z => 6

def oldPost : Option Vertex → Nat
  | none => 11
  | some .u => 10
  | some .a => 9
  | some .c => 8
  | some .b => 5
  | some .z => 7

def currentPre : Option Vertex → Nat
  | none => 0
  | some .u => 1
  | some .a => 2
  | some .c => 3
  | some .b => 5
  | some .z => 4

def currentPost : Option Vertex → Nat
  | none => 11
  | some .u => 10
  | some .a => 9
  | some .c => 8
  | some .b => 6
  | some .z => 7

def oldData : IntervalTreeData Vertex where
  parent := oldParent
  pre := oldPre
  post := oldPost
  interval_valid := by decide
  pre_injective := by decide
  post_injective := by decide
  interval_laminar := by decide
  events_distinct := by decide
  parent_strict := by decide
  parent_inside := by decide
  root_inside := by decide
  parent_cover := by decide

def currentData : IntervalTreeData Vertex where
  parent := currentParent
  pre := currentPre
  post := currentPost
  interval_valid := by decide
  pre_injective := by decide
  post_injective := by decide
  interval_laminar := by decide
  events_distinct := by decide
  parent_strict := by decide
  parent_inside := by decide
  root_inside := by decide
  parent_cover := by decide

def oldJungle : Jungle Vertex := oldData.toJungle
def currentJungle : Jungle Vertex := currentData.toJungle

def oldEdge : Vertex → Vertex → Bool
  | .u, .a => true
  | .a, .c => true
  | .c, .b => true
  | .c, .z => true
  | .z, .b => true
  | .b, .c => true
  | _, _ => false

def currentEdge (source target : Vertex) : Bool :=
  if source = .c ∧ target = .b then false else oldEdge source target

def oldInputs : CollapseInputs Vertex := ⟨vertices, oldEdge, oldJungle⟩
def currentInputs : CollapseInputs Vertex := ⟨vertices, currentEdge, currentJungle⟩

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

theorem singleDeletion (source target : Vertex) :
    currentInputs.edge source target = if source = .c ∧ target = .b then false else oldInputs.edge source target := rfl

theorem oldTree : oldJungle.realTreeEdge .c .b := by decide
theorem newTree : currentJungle.realTreeEdge .z .b := by decide

theorem movedExactlyOldSubtree : ∀ node, node ∈ moved ↔ oldJungle.Anc .b node := by
  intro node
  rw [ancestor_iff_interval]
  cases node <;> decide

theorem outsideParents : ∀ node, node ∉ moved → oldJungle.parent node = currentJungle.parent node := by decide

theorem oldSingleEntry : SingleEntry oldInputs .u := by
  unfold SingleEntry
  decide
theorem currentSingleEntry : SingleEntry currentInputs .u := by
  unfold SingleEntry
  decide

theorem oldReachable : ∀ node, Reach (fun source target => oldInputs.edge source target = true) .u node :=
  entry_tree_graph_reachable oldInputs oldValid .u ((single_entry_iff_entry_tree oldInputs .u).mp oldSingleEntry)

theorem currentReachable : ∀ node, Reach (fun source target => currentInputs.edge source target = true) .u node :=
  entry_tree_graph_reachable currentInputs currentValid .u ((single_entry_iff_entry_tree currentInputs .u).mp currentSingleEntry)

end LNF.Reducible.CostWitness
