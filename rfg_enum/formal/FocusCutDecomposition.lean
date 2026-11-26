module
public import FocusRelabeling
public import TreeAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- A cut is a union of whole focus components, not an arbitrary
vertex subset. In particular, no focus arc crosses it in either direction. -/
def FocusCutClosed (forest : RootedFocusForest V) (selected : V → Prop) : Prop :=
  ∀ a b, ForestArc forest a b → (selected a ↔ selected b)

theorem focus_cut_complement (forest : RootedFocusForest V) (selected : V → Prop)
    (closed : FocusCutClosed forest selected) :
    FocusCutClosed forest (fun v => ¬ selected v) := by
  intro a b edge
  exact not_congr (closed a b edge)

theorem focus_cut_path (forest : RootedFocusForest V) (selected : V → Prop)
    (closed : FocusCutClosed forest selected) {a b : V}
    (path : Reach (ForestArc forest) a b) : selected a ↔ selected b := by
  induction path with
  | refl => exact Iff.rfl
  | tail _ edge ih => exact ih.trans (closed _ _ edge)

noncomputable def restrictedFocus (forest : RootedFocusForest V) (selected : V → Prop)
    (closed : FocusCutClosed forest selected) (v : {v // selected v}) :
    Option {v // selected v} :=
  match value : forest.val v.val with
  | none => none
  | some w => some ⟨w, (closed v.val w value).mp v.property⟩

theorem restricted_focus_projection (forest : RootedFocusForest V) (selected : V → Prop)
    (closed : FocusCutClosed forest selected) (v : {v // selected v}) :
    Option.map Subtype.val (restrictedFocus forest selected closed v) = forest.val v.val := by
  unfold restrictedFocus
  split <;> simp_all

theorem restricted_focus_arc (forest : RootedFocusForest V) (selected : V → Prop)
    (closed : FocusCutClosed forest selected) (a b : {v // selected v}) :
    restrictedFocus forest selected closed a = some b ↔ ForestArc forest a.val b.val := by
  rw [← option_subtype_some_iff, restricted_focus_projection]
  rfl

noncomputable def restrictFocusForest (forest : RootedFocusForest V) (selected : V → Prop)
    (closed : FocusCutClosed forest selected) : RootedFocusForest {v // selected v} :=
  ⟨restrictedFocus forest selected closed, by
    intro a b edge back
    exact forest.property a.val b.val ((restricted_focus_arc forest selected closed a b).mp edge)
      (reach_map Subtype.val
        (fun x y arc => (restricted_focus_arc forest selected closed x y).mp arc) back)⟩

theorem restricted_focus_branch (forest : RootedFocusForest V) (selected : V → Prop)
    (closed : FocusCutClosed forest selected) (v : {v // selected v}) :
    ForestBranch (restrictFocusForest forest selected closed) v ↔ ForestBranch forest v.val := by
  constructor
  · intro ⟨d, e, distinct, first, second⟩
    exact ⟨d.val, e.val, (fun same => distinct (Subtype.ext same)),
      (restricted_focus_arc forest selected closed d v).mp first,
      (restricted_focus_arc forest selected closed e v).mp second⟩
  · intro ⟨d, e, distinct, first, second⟩
    let d' : {v // selected v} := ⟨d, (closed d v.val first).mpr v.property⟩
    let e' : {v // selected v} := ⟨e, (closed e v.val second).mpr v.property⟩
    exact ⟨d', e', (fun same => distinct (congrArg Subtype.val same)),
      (restricted_focus_arc forest selected closed d' v).mpr first,
      (restricted_focus_arc forest selected closed e' v).mpr second⟩

noncomputable def restrictFocusDirect (forest : RootedFocusForest V) (selected : V → Prop)
    (closed : FocusCutClosed forest selected) (direct : ForestDirectSet forest) :
    ForestDirectSet (restrictFocusForest forest selected closed) :=
  ⟨fun v => direct.val v.val, fun v =>
    (direct.property v.val).imp id ((restricted_focus_branch forest selected closed v).mpr)⟩

noncomputable def restrictFocusAssembly (vertices : FiniteListing V) (assembly : FocusAssembly V)
    (selected : V → Prop) (closed : FocusCutClosed assembly.val.fst selected) :
    FocusAssembly {v // selected v} :=
  focusAssemblyFromPair (subtypeListing vertices selected)
    ⟨restrictFocusForest assembly.val.fst selected closed,
      restrictFocusDirect assembly.val.fst selected closed assembly.val.snd⟩

noncomputable def joinedCutFocus (selected : V → Prop)
    (inside : RootedFocusForest {v // selected v})
    (outside : RootedFocusForest {v // ¬ selected v}) (v : V) : Option V := by
  classical
  exact if member : selected v then Option.map Subtype.val (inside.val ⟨v, member⟩)
    else Option.map Subtype.val (outside.val ⟨v, member⟩)

theorem joined_cut_focus_inside (selected : V → Prop)
    (inside : RootedFocusForest {v // selected v})
    (outside : RootedFocusForest {v // ¬ selected v}) (v : {v // selected v}) :
    joinedCutFocus selected inside outside v.val = Option.map Subtype.val (inside.val v) := by
  simp [joinedCutFocus, v.property]

theorem joined_cut_focus_outside (selected : V → Prop)
    (inside : RootedFocusForest {v // selected v})
    (outside : RootedFocusForest {v // ¬ selected v}) (v : {v // ¬ selected v}) :
    joinedCutFocus selected inside outside v.val = Option.map Subtype.val (outside.val v) := by
  simp [joinedCutFocus, v.property]

theorem joined_cut_arc_closed (selected : V → Prop)
    (inside : RootedFocusForest {v // selected v})
    (outside : RootedFocusForest {v // ¬ selected v}) {a b : V}
    (edge : joinedCutFocus selected inside outside a = some b) : selected a ↔ selected b := by
  classical
  by_cases member : selected a
  · rw [joined_cut_focus_inside selected inside outside ⟨a, member⟩] at edge
    cases value : inside.val ⟨a, member⟩ with
    | none => simp [value] at edge
    | some v =>
      have same : v.val = b := Option.some.inj (by simpa only [value, Option.map_some] using edge)
      exact iff_of_true member (same ▸ v.property)
  · rw [joined_cut_focus_outside selected inside outside ⟨a, member⟩] at edge
    cases value : outside.val ⟨a, member⟩ with
    | none => simp [value] at edge
    | some v =>
      have same : v.val = b := Option.some.inj (by simpa only [value, Option.map_some] using edge)
      exact iff_of_false member (same ▸ v.property)

theorem joined_cut_arc_inside (selected : V → Prop)
    (inside : RootedFocusForest {v // selected v})
    (outside : RootedFocusForest {v // ¬ selected v}) (a b : {v // selected v}) :
    joinedCutFocus selected inside outside a.val = some b.val ↔ ForestArc inside a b := by
  rw [joined_cut_focus_inside, option_subtype_some_iff]
  rfl

theorem joined_cut_arc_outside (selected : V → Prop)
    (inside : RootedFocusForest {v // selected v})
    (outside : RootedFocusForest {v // ¬ selected v}) (a b : {v // ¬ selected v}) :
    joinedCutFocus selected inside outside a.val = some b.val ↔ ForestArc outside a b := by
  rw [joined_cut_focus_outside, option_subtype_some_iff]
  rfl

theorem joined_cut_path_inside (selected : V → Prop)
    (inside : RootedFocusForest {v // selected v})
    (outside : RootedFocusForest {v // ¬ selected v}) {a b : V}
    (path : Reach (fun x y => joinedCutFocus selected inside outside x = some y) a b)
    (member : selected a) :
    ∃ last : selected b, Reach (ForestArc inside) ⟨a, member⟩ ⟨b, last⟩ := by
  induction path with
  | refl => exact ⟨member, .refl⟩
  | @tail p q previous edge ih =>
    obtain ⟨middle, prior⟩ := ih
    let last := (joined_cut_arc_closed selected inside outside edge).mp middle
    exact ⟨last, .tail prior ((joined_cut_arc_inside selected inside outside ⟨p, middle⟩ ⟨q, last⟩).mp edge)⟩

theorem joined_cut_path_outside (selected : V → Prop)
    (inside : RootedFocusForest {v // selected v})
    (outside : RootedFocusForest {v // ¬ selected v}) {a b : V}
    (path : Reach (fun x y => joinedCutFocus selected inside outside x = some y) a b)
    (member : ¬ selected a) :
    ∃ last : ¬ selected b, Reach (ForestArc outside) ⟨a, member⟩ ⟨b, last⟩ := by
  induction path with
  | refl => exact ⟨member, .refl⟩
  | @tail p q previous edge ih =>
    obtain ⟨middle, prior⟩ := ih
    let last := (not_congr (joined_cut_arc_closed selected inside outside edge)).mp middle
    exact ⟨last, .tail prior ((joined_cut_arc_outside selected inside outside ⟨p, middle⟩ ⟨q, last⟩).mp edge)⟩

noncomputable def joinFocusForest (selected : V → Prop)
    (inside : RootedFocusForest {v // selected v})
    (outside : RootedFocusForest {v // ¬ selected v}) : RootedFocusForest V :=
  ⟨joinedCutFocus selected inside outside, by
    classical
    intro a b edge back
    by_cases member : selected b
    · obtain ⟨last, path⟩ := joined_cut_path_inside selected inside outside back member
      exact inside.property ⟨a, last⟩ ⟨b, member⟩
        ((joined_cut_arc_inside selected inside outside _ _).mp edge) path
    · obtain ⟨last, path⟩ := joined_cut_path_outside selected inside outside back member
      exact outside.property ⟨a, last⟩ ⟨b, member⟩
        ((joined_cut_arc_outside selected inside outside _ _).mp edge) path⟩

theorem join_focus_cut_closed (selected : V → Prop)
    (inside : RootedFocusForest {v // selected v})
    (outside : RootedFocusForest {v // ¬ selected v}) :
    FocusCutClosed (joinFocusForest selected inside outside) selected :=
  fun _ _ edge => joined_cut_arc_closed selected inside outside edge

end ReducibleFlow.Formal

