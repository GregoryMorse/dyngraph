module

public import LNF.Reachability

public section

/-! The virtual root is `none`; real vertices are `some v`.  Loop-header
sentinels will use a separate option-valued map, never graph edges. -/

set_option autoImplicit false

namespace LNF

open ReducibleFlow.Formal

universe u
variable {V : Type u}

@[expose] def parentEdge (parent : V → Option V) (a b : Option V) : Prop :=
  ∃ v, b = some v ∧ parent v = a

/-- A spanning rooted tree with a valid DFS interval representation. -/
structure Jungle (V : Type u) where
  parent : V → Option V
  pre : Option V → Nat
  post : Option V → Nat
  interval_valid : ∀ v, pre v < post v
  pre_injective : ∀ a b, pre a = pre b → a = b
  post_injective : ∀ a b, post a = post b → a = b
  interval_laminar : ∀ a b,
    (pre a ≤ pre b ∧ post b ≤ post a) ∨
    (pre b ≤ pre a ∧ post a ≤ post b) ∨
    post a < pre b ∨ post b < pre a
  events_distinct : ∀ a b, pre a ≠ post b
  parent_strict : ∀ v, pre (parent v) < pre (some v)
  spans : ∀ v, Reach (parentEdge parent) none (some v)
  ancestry_intervals : ∀ a b,
    Reach (parentEdge parent) a b ↔ pre a ≤ pre b ∧ post b ≤ post a

@[expose] def Jungle.realTreeEdge (J : Jungle V) (a b : V) : Prop :=
  J.parent b = some a

@[expose] def Jungle.Anc (J : Jungle V) (a b : V) : Prop :=
  Reach J.realTreeEdge a b

@[expose] def augmented (E : V → V → Prop) (J : Jungle V)
    (a b : Option V) : Prop :=
  (∃ x y, a = some x ∧ b = some y ∧ E x y) ∨
    (a = none ∧ ∃ y, b = some y ∧ J.parent y = none)

/-- A graph and its DFS jungle; predecessors of real vertices read only `edge`.
The second edge class in `augmented` consists exactly of virtual tree arcs. -/
structure Configuration (V : Type u) where
  edge : V → V → Prop
  jungle : Jungle V
  real_tree_edges : ∀ a b, jungle.realTreeEdge a b → edge a b
  dfs_valid : ∀ a b, augmented edge jungle a b →
    Reach (parentEdge jungle.parent) a b ∨
    Reach (parentEdge jungle.parent) b a ∨ jungle.post b < jungle.pre a

theorem real_tree_lift {J : Jungle V} {x y : V}
    (path : J.Anc x y) :
    Reach (parentEdge J.parent) (some x) (some y) := by
  induction path with
  | refl => exact Reach.refl
  | @tail a b _ edge ih => exact Reach.tail ih ⟨b, rfl, edge⟩

theorem real_tree_project {J : Jungle V} {x y : V}
    (path : Reach (parentEdge J.parent) (some x) (some y)) : J.Anc x y := by
  have project : ∀ {b}, Reach (parentEdge J.parent) (some x) b →
      ∃ v, b = some v ∧ J.Anc x v := by
    intro b walk
    induction walk with
    | refl => exact ⟨x, rfl, Reach.refl⟩
    | @tail a b _ edge ih =>
      rcases ih with ⟨p, rfl, earlier⟩
      rcases edge with ⟨q, rfl, step⟩
      exact ⟨q, rfl, Reach.tail earlier step⟩
  rcases project path with ⟨v, same, walk⟩
  cases same
  exact walk

theorem ancestor_iff_interval (J : Jungle V) (x y : V) :
    J.Anc x y ↔ J.pre (some x) ≤ J.pre (some y) ∧
      J.post (some y) ≤ J.post (some x) := by
  constructor
  · intro h
    exact (J.ancestry_intervals _ _).mp (real_tree_lift h)
  · intro h
    exact real_tree_project ((J.ancestry_intervals _ _).mpr h)

/-- Both manuscripts' tree-path lemma, over actual real graph edges. -/
theorem tree_path (C : Configuration V) {x y : V}
    (descendant : C.jungle.Anc x y) : Reach C.edge x y :=
  reach_mono C.real_tree_edges descendant

/-- The replacement tree path stays inside every enclosing subtree. -/
theorem tree_path_inside (C : Configuration V) {h x y : V}
    (hx : C.jungle.Anc h x) (xy : C.jungle.Anc x y) :
    Reach (inside C.edge (C.jungle.Anc h)) x y := by
  induction xy with
  | refl => exact Reach.refl
  | @tail a b history edge ih =>
    have ha : C.jungle.Anc h a := reach_trans hx history
    have hb : C.jungle.Anc h b := Reach.tail ha edge
    exact Reach.tail ih ⟨ha, hb, C.real_tree_edges a b edge⟩

end LNF
