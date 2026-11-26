module

public import LNF.JungleIntervals
import LNF.FiniteExecution
public import LNF.Reducible.EntryRoot

@[expose] public section

/-!
Finite multi-source graph/jungle witnesses. All three jungles are constructed
from arithmetic interval data; their spanning/ancestry laws are derived.
Ordinary edges and actual DFS interval classes establish validity internally.
The distinguished real entry r is isolated, so the cycle is unreachable from r.
-/

set_option autoImplicit false
namespace LNF.Reducible.JungleWitness
open LNF ReducibleFlow.Formal

inductive Vertex where
  | r | u | a | b
  deriving DecidableEq, Repr

local instance vertexForall (p : Vertex → Prop) [DecidablePred p] : Decidable (∀ node, p node) :=
  decidable_of_iff (p .r ∧ p .u ∧ p .a ∧ p .b) (by
    constructor
    · rintro ⟨hr, hu, ha, hb⟩ node
      cases node <;> assumption
    · intro all
      exact ⟨all .r, all .u, all .a, all .b⟩)

local instance vertexExists (p : Vertex → Prop) [DecidablePred p] : Decidable (∃ node, p node) :=
  decidable_of_iff (p .r ∨ p .u ∨ p .a ∨ p .b) (by
    constructor
    · intro one
      rcases one with hr | hu | ha | hb
      · exact ⟨.r, hr⟩
      · exact ⟨.u, hu⟩
      · exact ⟨.a, ha⟩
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

def vertices : List Vertex := [.r, .u, .a, .b]

def aParent : Vertex → Option Vertex
  | .b => some .a
  | _ => none

def aPre : Option Vertex → Nat
  | none => 0
  | some .r => 1
  | some .u => 7
  | some .a => 3
  | some .b => 4

def aPost : Option Vertex → Nat
  | none => 9
  | some .r => 2
  | some .u => 8
  | some .a => 6
  | some .b => 5

def bParent : Vertex → Option Vertex
  | .a => some .b
  | _ => none

def bPre : Option Vertex → Nat
  | none => 0
  | some .r => 1
  | some .u => 7
  | some .a => 4
  | some .b => 3

def bPost : Option Vertex → Nat
  | none => 9
  | some .r => 2
  | some .u => 8
  | some .a => 5
  | some .b => 6

def chainParent : Vertex → Option Vertex
  | .a => some .u
  | .b => some .a
  | _ => none

def chainPre : Option Vertex → Nat
  | none => 0
  | some .r => 1
  | some .u => 3
  | some .a => 4
  | some .b => 5

def chainPost : Option Vertex → Nat
  | none => 9
  | some .r => 2
  | some .u => 8
  | some .a => 7
  | some .b => 6

def aData : IntervalTreeData Vertex where
  parent := aParent
  pre := aPre
  post := aPost
  interval_valid := by decide
  pre_injective := by decide
  post_injective := by decide
  interval_laminar := by decide
  events_distinct := by decide
  parent_strict := by decide
  parent_inside := by decide
  root_inside := by decide
  parent_cover := by decide

def bData : IntervalTreeData Vertex where
  parent := bParent
  pre := bPre
  post := bPost
  interval_valid := by decide
  pre_injective := by decide
  post_injective := by decide
  interval_laminar := by decide
  events_distinct := by decide
  parent_strict := by decide
  parent_inside := by decide
  root_inside := by decide
  parent_cover := by decide

def chainData : IntervalTreeData Vertex where
  parent := chainParent
  pre := chainPre
  post := chainPost
  interval_valid := by decide
  pre_injective := by decide
  post_injective := by decide
  interval_laminar := by decide
  events_distinct := by decide
  parent_strict := by decide
  parent_inside := by decide
  root_inside := by decide
  parent_cover := by decide

def aJungle : Jungle Vertex := aData.toJungle
def bJungle : Jungle Vertex := bData.toJungle
def chainJungle : Jungle Vertex := chainData.toJungle

def cycleEdge : Vertex → Vertex → Bool
  | .a, .b => true
  | .b, .a => true
  | _, _ => false

def entryEdge (source target : Vertex) : Bool :=
  if source = .u ∧ target = .a then true else cycleEdge source target

def forestA : CollapseInputs Vertex := ⟨vertices, cycleEdge, aJungle⟩
def forestB : CollapseInputs Vertex := ⟨vertices, cycleEdge, bJungle⟩
def accepted : CollapseInputs Vertex := ⟨vertices, entryEdge, chainJungle⟩
def rejected : CollapseInputs Vertex := ⟨vertices, entryEdge, bJungle⟩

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

theorem forestAValid : ValidInput forestA := input_valid_of_intervals forestA (by decide) (by decide)
theorem forestBValid : ValidInput forestB := input_valid_of_intervals forestB (by decide) (by decide)
theorem acceptedValid : ValidInput accepted := input_valid_of_intervals accepted (by decide) (by decide)
theorem rejectedValid : ValidInput rejected := input_valid_of_intervals rejected (by decide) (by decide)

theorem sameForestGraph : forestA.edge = forestB.edge := rfl
theorem sameVerdictGraph : accepted.edge = rejected.edge := rfl

/-- The same two-cycle edge is back in one jungle and tree in the other. -/
theorem oppositeBackEdges :
    staticBack forestA .b .a = true ∧ staticBack forestA .a .b = false ∧
    staticBack forestB .a .b = true ∧ staticBack forestB .b .a = false := by decide

private theorem isolated_entry_reach (edge : Vertex → Vertex → Bool)
    (isolated : ∀ target, edge .r target = false) {target : Vertex}
    (walk : Reach (fun source finish => edge source finish = true) .r target) : target = .r := by
  induction walk with
  | refl => rfl
  | @tail source finish _ step ih =>
    subst source
    rw [isolated] at step
    contradiction

/-- The ordinary graphs, rather than merely their jungles, leave the
cycle unreachable from the named real entry r. -/
theorem cycleUnreachable : ∀ target, target ≠ .r →
    ¬ Reach (fun source finish => cycleEdge source finish = true) .r target := by
  intro target different walk
  exact different (isolated_entry_reach cycleEdge (by decide) walk)

theorem entryUnreachable : ∀ target, target ≠ .r →
    ¬ Reach (fun source finish => entryEdge source finish = true) .r target := by
  intro target different walk
  exact different (isolated_entry_reach entryEdge (by decide) walk)



/-- Diagnostic graph for the manuscript's stronger wording: a real
external vertex u precedes BOTH members of the unreachable two-cycle. -/
def bothEntryEdge (source target : Vertex) : Bool :=
  if source = .u ∧ (target = .a ∨ target = .b) then true else cycleEdge source target

def bothAtA : CollapseInputs Vertex := ⟨vertices, bothEntryEdge, aJungle⟩
def bothAtB : CollapseInputs Vertex := ⟨vertices, bothEntryEdge, bJungle⟩

theorem bothAtAValid : ValidInput bothAtA := input_valid_of_intervals bothAtA (by decide) (by decide)
theorem bothAtBValid : ValidInput bothAtB := input_valid_of_intervals bothAtB (by decide) (by decide)

theorem bothExternalPredecessors :
    .u ≠ (Vertex.a) ∧ .u ≠ (Vertex.b) ∧
    bothEntryEdge .u .a = true ∧ bothEntryEdge .u .b = true ∧
    bothEntryEdge .a .b = true ∧ bothEntryEdge .b .a = true := by decide

theorem bothEntryUnreachable : ∀ target, target ≠ .r →
    ¬ Reach (fun source finish => bothEntryEdge source finish = true) .r target := by
  intro target different walk
  exact different (isolated_entry_reach bothEntryEdge (by decide) walk)

end LNF.Reducible.JungleWitness
