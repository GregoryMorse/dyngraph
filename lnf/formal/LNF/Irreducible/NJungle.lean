module

import LNF.Jungle
public import LNF.JungleFacts

public section

/-! Jungles with a possibly infinite real vertex type (repair of the `Jungle Nat` vacuity).

`LNF.Jungle V` forces `V` to be finite: its virtual-root interval must contain the injective
preorder numbers of every real vertex (`jungle_nat_empty`).  The irreducible development indexes
vertices by `Nat`, so it works over `NJungle`: the same data and axioms, except that the root's
interval is not required to contain every real interval (the root is only the tree root: its
parentEdge reach is spanning-free) and the ancestry-by-intervals equivalence is stated for real
vertices.  Real vertices outside the finite vertex list the theorems talk about are extra isolated
roots (`njungle_star`), so `NJungle Nat` and `NConf Nat` are inhabited. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

universe u

structure NJungle (V : Type u) where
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
  /-- The virtual root's interval lies to the left of every real interval: it is the root of the tree
  by convention (see `AncO`) and is not required to contain them. -/
  root_left : ∀ v, post none < pre (some v)
  ancestry_real : ∀ a b : V,
    Reach (parentEdge parent) (some a) (some b) ↔
      pre (some a) ≤ pre (some b) ∧ post (some b) ≤ post (some a)

variable {V : Type u}

@[expose] def NJungle.realTreeEdge (J : NJungle V) (a b : V) : Prop :=
  J.parent b = some a

@[expose] def NJungle.Anc (J : NJungle V) (a b : V) : Prop :=
  Reach J.realTreeEdge a b

@[expose] def naugmented (E : V → V → Prop) (J : NJungle V) (a b : Option V) : Prop :=
  (∃ x y, a = some x ∧ b = some y ∧ E x y) ∨
    (a = none ∧ ∃ y, b = some y ∧ J.parent y = none)

structure NConf (V : Type u) where
  edge : V → V → Prop
  jungle : NJungle V
  real_tree_edges : ∀ a b, jungle.realTreeEdge a b → edge a b
  dfs_valid : ∀ a b, naugmented edge jungle a b →
    Reach (parentEdge jungle.parent) a b ∨
    Reach (parentEdge jungle.parent) b a ∨ jungle.post b < jungle.pre a

theorem real_tree_lift' {J : NJungle V} {x y : V} (path : J.Anc x y) :
    Reach (parentEdge J.parent) (some x) (some y) := by
  induction path with
  | refl => exact Reach.refl
  | @tail a b _ edge ih => exact Reach.tail ih ⟨b, rfl, edge⟩

theorem real_tree_project' {J : NJungle V} {x y : V}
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

theorem ancestor_iff_interval' (J : NJungle V) (x y : V) :
    J.Anc x y ↔ J.pre (some x) ≤ J.pre (some y) ∧
      J.post (some y) ≤ J.post (some x) := by
  constructor
  · intro h
    exact (J.ancestry_real _ _).mp (real_tree_lift' h)
  · intro h
    exact real_tree_project' ((J.ancestry_real _ _).mpr h)

theorem tree_pathN (C : NConf V) {x y : V} (descendant : C.jungle.Anc x y) :
    Reach C.edge x y :=
  reach_mono C.real_tree_edges descendant

theorem ancestor_refl' (J : NJungle V) (v : V) : J.Anc v v := Reach.refl

theorem ancestor_trans' {J : NJungle V} {a b c : V} (ab : J.Anc a b) (bc : J.Anc b c) :
    J.Anc a c := reach_trans ab bc

theorem ancestor_antisymm' {J : NJungle V} {a b : V} (ab : J.Anc a b) (ba : J.Anc b a) :
    a = b := by
  apply Option.some.inj
  apply J.pre_injective
  exact Nat.le_antisymm ((ancestor_iff_interval' J a b).mp ab).1
    ((ancestor_iff_interval' J b a).mp ba).1

theorem proper_ancestor_pre_lt' {J : NJungle V} {a b : V} (ab : J.Anc a b) (different : a ≠ b) :
    J.pre (some a) < J.pre (some b) := by
  have weak := ((ancestor_iff_interval' J a b).mp ab).1
  have unequal : J.pre (some a) ≠ J.pre (some b) := by
    intro same
    exact different (Option.some.inj (J.pre_injective _ _ same))
  exact Nat.lt_of_le_of_ne weak unequal

/-- One step of the white-path induction. -/
theorem white_step' (C : NConf V) {u w w' : V}
    (inw : C.jungle.Anc u w) (edge : C.edge w w')
    (white : C.jungle.pre (some u) ≤ C.jungle.pre (some w')) : C.jungle.Anc u w' := by
  have valid := C.dfs_valid (some w) (some w') (Or.inl ⟨w, w', rfl, rfl, edge⟩)
  rw [ancestor_iff_interval'] at inw ⊢
  have vw := C.jungle.interval_valid (some w)
  have vw' := C.jungle.interval_valid (some w')
  have vu := C.jungle.interval_valid (some u)
  rcases valid with down | up | cross
  · have := (C.jungle.ancestry_real _ _).mp down
    omega
  · have := (C.jungle.ancestry_real _ _).mp up
    rcases C.jungle.interval_laminar (some u) (some w') with a | a | a | a
    · exact a
    · have : C.jungle.pre (some w') = C.jungle.pre (some u) := by omega
      have same := C.jungle.pre_injective _ _ this
      have : w' = u := Option.some.inj same
      subst this
      omega
    · omega
    · omega
  · omega

theorem jungle_white_path' (C : NConf V) {u w : V}
    (path : Reach (inside C.edge (fun x => C.jungle.pre (some u) ≤ C.jungle.pre (some x))) u w) :
    C.jungle.Anc u w := by
  induction path with
  | refl => exact ancestor_refl' C.jungle u
  | @tail b c _ e ih => exact white_step' C ih e.2.2 e.2.1

@[expose] def StronglyConnectedSet' (E : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ a b, S a → S b → Reach (inside E S) a b

theorem scc_in_min_subtree' (C : NConf V) {S : V → Prop}
    (scc : StronglyConnectedSet' C.edge S) {m : V} (hm : S m)
    (minimal : ∀ s, S s → C.jungle.pre (some m) ≤ C.jungle.pre (some s)) :
    ∀ s, S s → C.jungle.Anc m s := by
  intro s hs
  apply jungle_white_path'
  exact reach_mono (fun a b e => ⟨minimal a e.1, minimal b e.2.1, e.2.2⟩) (scc m s hm hs)

/-! ### Inhabitation: the star jungle over `Nat`

Every real vertex is a root: `pre v = 2v + 2`, `post v = 2v + 3`; the virtual root has the interval
`[0, 1]`. -/

@[expose] def starPre : Option Nat → Nat
  | none => 0
  | some v => 2 * v + 2

@[expose] def starPost : Option Nat → Nat
  | none => 1
  | some v => 2 * v + 3

theorem star_reach_eq {a b : Nat} (r : Reach (parentEdge (fun _ : Nat => (none : Option Nat)))
    (some a) (some b)) : a = b := by
  have : ∀ {c : Option Nat}, Reach (parentEdge (fun _ : Nat => (none : Option Nat))) (some a) c →
      c = some a := by
    intro c w
    induction w with
    | refl => rfl
    | @tail p q _ e ih =>
      obtain ⟨v, rfl, h⟩ := e
      rw [ih] at h
      cases h
  exact (Option.some.inj (this r)).symm

/-- `NJungle Nat` is inhabited. -/
@[expose] def njungle_star : NJungle Nat where
  parent := fun _ => none
  pre := starPre
  post := starPost
  interval_valid := fun v => by cases v <;> simp [starPre, starPost]
  pre_injective := fun a b h => by
    cases a <;> cases b <;> simp [starPre] at h ⊢ <;> omega
  post_injective := fun a b h => by
    cases a <;> cases b <;> simp [starPost] at h ⊢ <;> omega
  interval_laminar := fun a b => by
    cases a <;> cases b <;> simp [starPre, starPost] <;> omega
  events_distinct := fun a b => by
    cases a <;> cases b <;> simp [starPre, starPost] <;> omega
  parent_strict := fun v => by simp [starPre]
  root_left := fun v => by simp [starPost, starPre]
  ancestry_real := fun a b => by
    constructor
    · intro r
      have := star_reach_eq r
      subst this
      simp
    · intro h
      simp [starPre, starPost] at h
      have : a = b := by omega
      subst this
      exact Reach.refl

/-- `NConf Nat` is inhabited (no edges). -/
@[expose] def nconf_star : NConf Nat where
  edge := fun _ _ => False
  jungle := njungle_star
  real_tree_edges := fun a b h => by cases h
  dfs_valid := fun a b h => by
    rcases h with ⟨x, y, _, _, e⟩ | ⟨rfl, y, rfl, p⟩
    · exact e.elim
    · exact Or.inl (Reach.tail Reach.refl ⟨y, rfl, p⟩)

end LNF.Irreducible
