module

public import LNF.Irreducible.RefinedHavlak
public import LNF.JungleIntervals

@[expose] public section

/-! The DFS dependence of Havlak's split trigger (`irred:inline:refined_havlak`, part 4).

Havlak's nine-vertex example (TOPLAS 1997; `lnf_tests.py::test_havlak_loops`):

  1 → 2, 9;  2 → 3, 5;  3 → 4;  4 → 5, 6;  5 → 4, 7;  6 → 3, 6, 8;  7 → 5;  8 → 2, 9.

It has two DFS orientations, differing only in the order in which `2` explores its successors
(`2 → 3, 5` against `2 → 5, 3`).  Both are valid depth-first configurations (`Configuration`) of the *same*
graph.  `havlak_trigger_dfs_dependent` proves that the split trigger fires in the first one (at vertex `5`:
back predecessor `7`, non-back predecessors `2` and `4`) and in no vertex of the second one: in the second
orientation the only non-back predecessor of `5` is `2`, because `4 → 5` becomes a back edge. -/

set_option autoImplicit false

namespace LNF.Irreducible.HavlakWitness

open ReducibleFlow.Formal LNF LNF.Irreducible

inductive Vertex where
  | n1 | n2 | n3 | n4 | n5 | n6 | n7 | n8 | n9 | n10
  deriving DecidableEq, Repr

def Vertex.all : List Vertex := [.n1, .n2, .n3, .n4, .n5, .n6, .n7, .n8, .n9, .n10]

theorem Vertex.mem_all (v : Vertex) : v ∈ Vertex.all := by cases v <;> decide

local instance vertexForall (p : Vertex → Prop) [DecidablePred p] : Decidable (∀ v, p v) :=
  decidable_of_iff (∀ v ∈ Vertex.all, p v) ⟨fun h v => h v (Vertex.mem_all v), fun h v _ => h v⟩

local instance vertexExists (p : Vertex → Prop) [DecidablePred p] : Decidable (∃ v, p v) :=
  decidable_of_iff (∃ v, v ∈ Vertex.all ∧ p v)
    ⟨fun ⟨v, _, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨v, Vertex.mem_all v, h⟩⟩

local instance optionForall (p : Option Vertex → Prop) [DecidablePred p] : Decidable (∀ v, p v) :=
  decidable_of_iff (p none ∧ ∀ v : Vertex, p (some v)) (by
    constructor
    · rintro ⟨root, real⟩ node
      cases node with
      | none => exact root
      | some node => exact real node
    · intro all
      exact ⟨all none, fun node => all (some node)⟩)

/-- The graph. -/
def edgeList : List (Vertex × Vertex) :=
  [(.n1, .n2), (.n1, .n9), (.n2, .n3), (.n2, .n5), (.n3, .n4), (.n4, .n5), (.n4, .n6), (.n5, .n4),
   (.n5, .n7), (.n6, .n3), (.n6, .n6), (.n6, .n8), (.n7, .n5), (.n8, .n2), (.n8, .n9)]

def Eg (a b : Vertex) : Prop := (a, b) ∈ edgeList

instance : DecidableRel Eg := fun a b => inferInstanceAs (Decidable ((a, b) ∈ edgeList))

/-! ### First orientation: `2 → 3, 5` -/

def p1 : Vertex → Option Vertex
  | .n1 => none | .n2 => some .n1 | .n3 => some .n2 | .n4 => some .n3 | .n5 => some .n4
  | .n6 => some .n4 | .n7 => some .n5 | .n8 => some .n6 | .n9 => some .n8 | .n10 => none

def pre1 : Option Vertex → Nat
  | none => 1 | some .n1 => 2 | some .n2 => 3 | some .n3 => 4 | some .n4 => 5 | some .n5 => 6
  | some .n7 => 7 | some .n6 => 10 | some .n8 => 11 | some .n9 => 12 | some .n10 => 21

def post1 : Option Vertex → Nat
  | none => 23 | some .n1 => 19 | some .n2 => 18 | some .n3 => 17 | some .n4 => 16 | some .n5 => 9
  | some .n7 => 8 | some .n6 => 15 | some .n8 => 14 | some .n9 => 13 | some .n10 => 22

def data1 : IntervalTreeData Vertex where
  parent := p1
  pre := pre1
  post := post1
  interval_valid := by decide
  pre_injective := by decide
  post_injective := by decide
  interval_laminar := by decide
  events_distinct := by decide
  parent_strict := by decide
  parent_inside := by decide
  root_inside := by decide
  parent_cover := by decide

/-! ### Second orientation: `2 → 5, 3` -/

def p2 : Vertex → Option Vertex
  | .n1 => none | .n2 => some .n1 | .n5 => some .n2 | .n4 => some .n5 | .n6 => some .n4
  | .n3 => some .n6 | .n8 => some .n6 | .n9 => some .n8 | .n7 => some .n5 | .n10 => none

def pre2 : Option Vertex → Nat
  | none => 1 | some .n1 => 2 | some .n2 => 3 | some .n5 => 4 | some .n4 => 5 | some .n6 => 6
  | some .n3 => 7 | some .n8 => 9 | some .n9 => 10 | some .n7 => 15 | some .n10 => 21

def post2 : Option Vertex → Nat
  | none => 23 | some .n1 => 19 | some .n2 => 18 | some .n5 => 17 | some .n4 => 14 | some .n6 => 13
  | some .n3 => 8 | some .n8 => 12 | some .n9 => 11 | some .n7 => 16 | some .n10 => 22

def data2 : IntervalTreeData Vertex where
  parent := p2
  pre := pre2
  post := post2
  interval_valid := by decide
  pre_injective := by decide
  post_injective := by decide
  interval_laminar := by decide
  events_distinct := by decide
  parent_strict := by decide
  parent_inside := by decide
  root_inside := by decide
  parent_cover := by decide

/-- A DFS configuration from interval data: tree edges are edges, every edge is a tree/forward, back or
cross edge. -/
def configOf (data : IntervalTreeData Vertex)
    (tree : ∀ a b, data.parent b = some a → Eg a b)
    (cls : ∀ s t, Eg s t →
      (data.pre (some s) ≤ data.pre (some t) ∧ data.post (some t) ≤ data.post (some s)) ∨
      (data.pre (some t) ≤ data.pre (some s) ∧ data.post (some s) ≤ data.post (some t)) ∨
      data.post (some t) < data.pre (some s)) : Configuration Vertex where
  edge := Eg
  jungle := data.toJungle
  real_tree_edges := tree
  dfs_valid := by
    intro a b h
    rcases h with ⟨x, y, rfl, rfl, e⟩ | ⟨rfl, y, rfl, _⟩
    · rcases cls x y e with f | bk | cr
      · exact Or.inl ((data.toJungle.ancestry_intervals _ _).mpr f)
      · exact Or.inr (Or.inl ((data.toJungle.ancestry_intervals _ _).mpr bk))
      · exact Or.inr (Or.inr cr)
    · exact Or.inl (data.toJungle.spans _)

def conf1 : Configuration Vertex := configOf data1 (by decide) (by decide)
def conf2 : Configuration Vertex := configOf data2 (by decide) (by decide)

/-! ### The trigger -/

instance (E : Vertex → Vertex → Prop) (Anc : Vertex → Vertex → Prop) [DecidableRel E] [DecidableRel Anc]
    (w : Vertex) : Decidable (HavlakTrigger E Anc w) := by
  unfold HavlakTrigger
  infer_instance

def IA (data : IntervalTreeData Vertex) (a b : Vertex) : Prop :=
  data.pre (some a) ≤ data.pre (some b) ∧ data.post (some b) ≤ data.post (some a)

instance (data : IntervalTreeData Vertex) : DecidableRel (IA data) :=
  fun a b => inferInstanceAs (Decidable (_ ∧ _))

theorem anc_iff (data : IntervalTreeData Vertex) (a b : Vertex) :
    data.toJungle.Anc a b ↔ IA data a b :=
  LNF.ancestor_iff_interval data.toJungle a b

theorem trigger_congr {E : Vertex → Vertex → Prop} {A B : Vertex → Vertex → Prop}
    (h : ∀ a b, A a b ↔ B a b) (w : Vertex) : HavlakTrigger E A w ↔ HavlakTrigger E B w := by
  unfold HavlakTrigger
  simp only [h]

theorem fires_first : HavlakTrigger conf1.edge conf1.jungle.Anc .n5 := by
  have := (trigger_congr (E := Eg) (A := data1.toJungle.Anc) (B := IA data1) (anc_iff data1) .n5).mpr
    (by decide)
  exact this

theorem silent_second : ∀ w, ¬ HavlakTrigger conf2.edge conf2.jungle.Anc w := by
  intro w
  have key : ∀ w : Vertex, ¬ HavlakTrigger Eg (IA data2) w := by decide
  exact fun h => key w ((trigger_congr (E := Eg) (A := data2.toJungle.Anc) (B := IA data2)
    (anc_iff data2) w).mp h)

/-- **The split trigger is DFS-dependent.**  The same graph has a valid DFS in which the trigger fires and a
valid DFS in which it fires nowhere. -/
theorem havlak_trigger_dfs_dependent :
    ∃ C₁ C₂ : Configuration Vertex, C₁.edge = C₂.edge ∧
      (∃ w, HavlakTrigger C₁.edge C₁.jungle.Anc w) ∧
      ∀ w, ¬ HavlakTrigger C₂.edge C₂.jungle.Anc w :=
  ⟨conf1, conf2, rfl, ⟨.n5, fires_first⟩, silent_second⟩

/-! ### The paper's second figure: the first orientation's split, evaluated under the second order -/

/-- The non-back predecessors of `5` in the first orientation. -/
def O1 (v : Vertex) : Prop := v = .n2 ∨ v = .n4

instance : DecidablePred O1 := fun v => inferInstanceAs (Decidable (v = .n2 ∨ v = .n4))

theorem o1_nonback : ∀ v, (Eg v .n5 ∧ ¬ conf1.jungle.Anc .n5 v) ↔ O1 v := by
  have key : ∀ v : Vertex, (Eg v .n5 ∧ ¬ IA data1 .n5 v) ↔ O1 v := by decide
  intro v
  have := anc_iff data1 .n5 v
  constructor
  · rintro ⟨e, n⟩
    exact (key v).mp ⟨e, fun h => n (this.mpr h)⟩
  · intro o
    obtain ⟨e, n⟩ := (key v).mpr o
    exact ⟨e, fun h => n (this.mp h)⟩

/-- The split graph of the first orientation. -/
def Eg3 : Vertex → Vertex → Prop :=
  splitE Eg (fun y => y = .n5) (fun _ => .n10) (fun _ => O1)

instance : DecidableRel Eg3 := fun a b => by
  unfold Eg3 splitE
  infer_instance

def p3 : Vertex → Option Vertex
  | .n1 => none | .n2 => some .n1 | .n10 => some .n2 | .n5 => some .n10 | .n4 => some .n5
  | .n6 => some .n4 | .n3 => some .n6 | .n8 => some .n6 | .n9 => some .n8 | .n7 => some .n5

def pre3 : Option Vertex → Nat
  | none => 1 | some .n1 => 2 | some .n2 => 3 | some .n10 => 4 | some .n5 => 5 | some .n4 => 6
  | some .n6 => 7 | some .n3 => 8 | some .n8 => 10 | some .n9 => 11 | some .n7 => 16

def post3 : Option Vertex → Nat
  | none => 22 | some .n1 => 21 | some .n2 => 20 | some .n10 => 19 | some .n5 => 18 | some .n4 => 15
  | some .n6 => 14 | some .n3 => 9 | some .n8 => 13 | some .n9 => 12 | some .n7 => 17

def data3 : IntervalTreeData Vertex where
  parent := p3
  pre := pre3
  post := post3
  interval_valid := by decide
  pre_injective := by decide
  post_injective := by decide
  interval_laminar := by decide
  events_distinct := by decide
  parent_strict := by decide
  parent_inside := by decide
  root_inside := by decide
  parent_cover := by decide

/-- A DFS of the split graph that explores the preheader first and then `5` (the second orientation's
order `5` before `3`). -/
def conf3 : Configuration Vertex where
  edge := Eg3
  jungle := data3.toJungle
  real_tree_edges := (by decide : ∀ a b, data3.parent b = some a → Eg3 a b)
  dfs_valid := by
    have cls : ∀ s t, Eg3 s t →
        (data3.pre (some s) ≤ data3.pre (some t) ∧ data3.post (some t) ≤ data3.post (some s)) ∨
        (data3.pre (some t) ≤ data3.pre (some s) ∧ data3.post (some s) ≤ data3.post (some t)) ∨
        data3.post (some t) < data3.pre (some s) := by decide
    intro a b h
    rcases h with ⟨x, y, rfl, rfl, e⟩ | ⟨rfl, y, rfl, _⟩
    · rcases cls x y e with f | bk | cr
      · exact Or.inl ((data3.toJungle.ancestry_intervals _ _).mpr f)
      · exact Or.inr (Or.inl ((data3.toJungle.ancestry_intervals _ _).mpr bk))
      · exact Or.inr (Or.inr cr)
    · exact Or.inl (data3.toJungle.spans _)

/-- **The second figure.**  The graph obtained by Havlak's split of the first orientation (`5` split by the
preheader `10` diverting `2` and `4`) has a DFS in which the preheader is an *irreducible* header: it stores
the re-entry record `2 → 3`, its body contains `5`, and `5` keeps its own reducible loop `{5, 7}`.  So on
this irreducible state the preheader is not a `NONHEADER` and the forest depends on the order. -/
theorem havlak_second_figure :
    conf3.edge = splitE conf1.edge (fun y => y = .n5) (fun _ => .n10) (fun _ => O1) ∧
    (∀ v, (conf1.edge v .n5 ∧ ¬ conf1.jungle.Anc .n5 v) ↔ O1 v) ∧
    Records conf3.edge (conf3.jungle.Anc .n10) .n10 .n2 .n3 ∧
    LocalBody conf3.edge (conf3.jungle.Anc .n10) .n10 .n5 ∧
    LocalBody conf3.edge (conf3.jungle.Anc .n5) .n5 .n7 := by
  have e410 : conf3.edge .n4 .n10 := (by decide : Eg3 .n4 .n10)
  have e34 : conf3.edge .n3 .n4 := (by decide : Eg3 .n3 .n4)
  have e54 : conf3.edge .n5 .n4 := (by decide : Eg3 .n5 .n4)
  have e75 : conf3.edge .n7 .n5 := (by decide : Eg3 .n7 .n5)
  have e23 : conf3.edge .n2 .n3 := (by decide : Eg3 .n2 .n3)
  have anc : ∀ a b, conf3.jungle.Anc a b ↔ IA data3 a b := fun a b => anc_iff data3 a b
  have a10_3 : conf3.jungle.Anc .n10 .n3 := (anc _ _).mpr (by decide)
  have a10_4 : conf3.jungle.Anc .n10 .n4 := (anc _ _).mpr (by decide)
  have a10_5 : conf3.jungle.Anc .n10 .n5 := (anc _ _).mpr (by decide)
  have a10_10 : conf3.jungle.Anc .n10 .n10 := (anc _ _).mpr (by decide)
  have a5_5 : conf3.jungle.Anc .n5 .n5 := (anc _ _).mpr (by decide)
  have a5_7 : conf3.jungle.Anc .n5 .n7 := (anc _ _).mpr (by decide)
  have n10_2 : ¬ conf3.jungle.Anc .n10 .n2 := fun h => absurd ((anc _ _).mp h) (by decide)
  refine ⟨rfl, o1_nonback, ⟨⟨a10_3, ?_⟩, by decide, e23, n10_2⟩, ⟨a10_5, ?_⟩, ⟨a5_7, ?_⟩⟩
  · exact Reach.tail (Reach.tail Reach.refl ⟨a10_3, a10_4, e34⟩) ⟨a10_4, a10_10, e410⟩
  · exact Reach.tail (Reach.tail Reach.refl ⟨a10_5, a10_4, e54⟩) ⟨a10_4, a10_10, e410⟩
  · exact Reach.tail Reach.refl ⟨a5_7, a5_5, e75⟩

end LNF.Irreducible.HavlakWitness
