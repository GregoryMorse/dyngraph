module

public import LNF.JungleFacts

@[expose] public section

/-! Interval edge taxonomy and the white-path property of a valid jungle.
The computable classifier reads timestamps and the parent map only. -/

set_option autoImplicit false

namespace LNF

open ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem tree_ancestors_comparable (J : Jungle V) {a b c : Option V}
    (ac : Reach (parentEdge J.parent) a c)
    (bc : Reach (parentEdge J.parent) b c) :
    Reach (parentEdge J.parent) a b ∨ Reach (parentEdge J.parent) b a := by
  have ha := (J.ancestry_intervals a c).mp ac
  have hb := (J.ancestry_intervals b c).mp bc
  have hc := J.interval_valid c
  rcases J.interval_laminar a b with ab | ba | gap | gap
  · exact Or.inl ((J.ancestry_intervals a b).mpr ab)
  · exact Or.inr ((J.ancestry_intervals b a).mpr ba)
  · exfalso
    omega
  · exfalso
    omega

theorem ancestor_comparable (J : Jungle V) {a b c : V}
    (ac : J.Anc a c) (bc : J.Anc b c) : J.Anc a b ∨ J.Anc b a := by
  rcases tree_ancestors_comparable J (real_tree_lift ac) (real_tree_lift bc) with ab | ba
  · exact Or.inl (real_tree_project ab)
  · exact Or.inr (real_tree_project ba)

theorem edge_ancestry_cases (C : Configuration V) {a b : V}
    (edge : C.edge a b) :
    C.jungle.Anc a b ∨ C.jungle.Anc b a ∨
      C.jungle.post (some b) < C.jungle.pre (some a) := by
  rcases C.dfs_valid (some a) (some b) (Or.inl ⟨a, b, rfl, rfl, edge⟩)
    with ab | ba | gap
  · exact Or.inl (real_tree_project ab)
  · exact Or.inr (Or.inl (real_tree_project ba))
  · exact Or.inr (Or.inr gap)

theorem reverse_ancestor_not_tree {J : Jungle V} {a b : V}
    (ba : J.Anc b a) (different : a ≠ b) : ¬ J.realTreeEdge a b := by
  intro tree
  have same := ancestor_antisymm (reach_edge tree) ba
  exact different same

theorem no_forward_cross (C : Configuration V) {a b : V}
    (edge : C.edge a b) :
    ¬ C.jungle.post (some a) < C.jungle.pre (some b) := by
  have ha := C.jungle.interval_valid (some a)
  have hb := C.jungle.interval_valid (some b)
  rcases edge_ancestry_cases C edge with ab | ba | gap
  · have h := (ancestor_iff_interval C.jungle a b).mp ab
    omega
  · have h := (ancestor_iff_interval C.jungle b a).mp ba
    omega
  · omega

theorem white_path_step (C : Configuration V) {u a b : V}
    (insideA : C.jungle.Anc u a) (edge : C.edge a b)
    (notEarlier : C.jungle.pre (some u) ≤ C.jungle.pre (some b)) :
    C.jungle.Anc u b := by
  rcases edge_ancestry_cases C edge with ab | ba | gap
  · exact ancestor_trans insideA ab
  · rcases ancestor_comparable C.jungle insideA ba with ub | bu
    · exact ub
    · have weak := ((ancestor_iff_interval C.jungle b u).mp bu).1
      have same : u = b := Option.some.inj
        (C.jungle.pre_injective _ _ (Nat.le_antisymm notEarlier weak))
      subst b
      exact Reach.refl
  · apply (ancestor_iff_interval C.jungle u b).mpr
    refine ⟨notEarlier, ?_⟩
    have sourceBound := ((ancestor_iff_interval C.jungle u a).mp insideA).2
    exact Nat.le_trans (Nat.le_of_lt gap)
      (Nat.le_trans (Nat.le_of_lt (C.jungle.interval_valid (some a))) sourceBound)

theorem jungle_white_path (C : Configuration V) {u v : V}
    (walk : Reach (inside C.edge
      (fun w => C.jungle.pre (some u) ≤ C.jungle.pre (some w))) u v) :
    C.jungle.Anc u v := by
  induction walk with
  | refl => exact Reach.refl
  | tail _ edge ih => exact white_path_step C ih edge.2.2 edge.2.1

theorem minimum_discovery_region (C : Configuration V) {S : V → Prop} {m : V}
    (member : S m)
    (minimum : ∀ v, S v → C.jungle.pre (some m) ≤ C.jungle.pre (some v))
    (strong : ∀ a b, S a → S b → Reach (inside C.edge S) a b) :
    ∀ v, S v → C.jungle.Anc m v := by
  intro v inRegion
  apply jungle_white_path C
  exact reach_mono (fun a b edge =>
    ⟨minimum a edge.1, minimum b edge.2.1, edge.2.2⟩) (strong m v member inRegion)

inductive EdgeClass where
  | self | tree | back | forward | cross
  deriving DecidableEq, Repr

def intervalAncestor (J : Jungle V) (a b : V) : Prop :=
  J.pre (some a) ≤ J.pre (some b) ∧ J.post (some b) ≤ J.post (some a)

instance intervalAncestorDecidable (J : Jungle V) (a b : V) :
    Decidable (intervalAncestor J a b) :=
  inferInstanceAs (Decidable
    (J.pre (some a) ≤ J.pre (some b) ∧ J.post (some b) ≤ J.post (some a)))

instance realTreeEdgeDecidable [DecidableEq V] (J : Jungle V) (a b : V) :
    Decidable (J.realTreeEdge a b) :=
  inferInstanceAs (Decidable (J.parent b = some a))

def classify [DecidableEq V] (J : Jungle V) (a b : V) : EdgeClass :=
  if a = b then .self
  else if J.realTreeEdge a b then .tree
  else if intervalAncestor J b a then .back
  else if intervalAncestor J a b then .forward
  else .cross

/-- The disjoint, guard-ordered interpretation also fixes self-edge precedence. -/
def ClassGuards (J : Jungle V) (kind : EdgeClass) (a b : V) : Prop :=
  match kind with
  | .self => a = b
  | .tree => a ≠ b ∧ J.realTreeEdge a b
  | .back => a ≠ b ∧ ¬ J.realTreeEdge a b ∧ J.Anc b a
  | .forward => a ≠ b ∧ ¬ J.realTreeEdge a b ∧ ¬ J.Anc b a ∧ J.Anc a b
  | .cross => a ≠ b ∧ ¬ J.realTreeEdge a b ∧ ¬ J.Anc b a ∧ ¬ J.Anc a b

theorem classifier_guards [DecidableEq V] (J : Jungle V) (a b : V) (kind : EdgeClass) :
    classify J a b = kind ↔ ClassGuards J kind a b := by
  have ancAB : J.Anc a b ↔ intervalAncestor J a b := ancestor_iff_interval J a b
  have ancBA : J.Anc b a ↔ intervalAncestor J b a := ancestor_iff_interval J b a
  by_cases self : a = b <;>
    by_cases tree : J.realTreeEdge a b <;>
    by_cases back : intervalAncestor J b a <;>
    by_cases forward : intervalAncestor J a b <;>
    cases kind <;>
    simp [classify, ClassGuards, self, tree, ancAB, ancBA, back, forward]

theorem classified_cross_is_backward [DecidableEq V] (C : Configuration V)
    {a b : V} (edge : C.edge a b) (cross : classify C.jungle a b = .cross) :
    C.jungle.post (some b) < C.jungle.pre (some a) := by
  have guards := (classifier_guards C.jungle a b .cross).mp cross
  rcases edge_ancestry_cases C edge with ab | ba | gap
  · exact False.elim (guards.2.2.2 ab)
  · exact False.elim (guards.2.2.1 ba)
  · exact gap

theorem proper_ancestor_interval (J : Jungle V) {a b : V} (different : a ≠ b) :
    J.Anc a b ↔ J.pre (some a) < J.pre (some b) ∧ J.post (some b) < J.post (some a) := by
  constructor
  · intro ancestor
    refine ⟨proper_ancestor_pre_lt ancestor different, ?_⟩
    have upper := ((ancestor_iff_interval J a b).mp ancestor).2
    have unequal : J.post (some b) ≠ J.post (some a) := by
      intro same
      exact different (Option.some.inj (J.post_injective _ _ same)).symm
    exact Nat.lt_of_le_of_ne upper unequal
  · intro interval
    exact (ancestor_iff_interval J a b).mpr
      ⟨Nat.le_of_lt interval.1, Nat.le_of_lt interval.2⟩

theorem nonancestral_iff_disjoint (J : Jungle V) (a b : V) :
    (¬ J.Anc a b ∧ ¬ J.Anc b a) ↔
      J.post (some a) < J.pre (some b) ∨ J.post (some b) < J.pre (some a) := by
  constructor
  · intro neither
    rcases J.interval_laminar (some a) (some b) with ab | ba | gap | gap
    · exact False.elim (neither.1 ((ancestor_iff_interval J a b).mpr ab))
    · exact False.elim (neither.2 ((ancestor_iff_interval J b a).mpr ba))
    · exact Or.inl gap
    · exact Or.inr gap
  · intro gap
    have validA := J.interval_valid (some a)
    have validB := J.interval_valid (some b)
    constructor
    · intro ancestor
      have interval := (ancestor_iff_interval J a b).mp ancestor
      rcases gap with before | after <;> omega
    · intro ancestor
      have interval := (ancestor_iff_interval J b a).mp ancestor
      rcases gap with before | after <;> omega

theorem classify_self_iff [DecidableEq V] (J : Jungle V) (a b : V) :
    classify J a b = .self ↔ a = b := classifier_guards J a b .self

theorem classify_tree_iff [DecidableEq V] (J : Jungle V) (a b : V) :
    classify J a b = .tree ↔ J.realTreeEdge a b := by
  rw [classifier_guards]
  constructor
  · intro guards
    exact guards.2
  · intro tree
    refine ⟨?_, tree⟩
    intro same
    subst b
    exact real_tree_irreflexive J a tree

theorem classify_forward_interval [DecidableEq V] (J : Jungle V) (a b : V) :
    classify J a b = .forward ↔
      ¬ J.realTreeEdge a b ∧ J.pre (some a) < J.pre (some b) ∧
        J.post (some b) < J.post (some a) := by
  rw [classifier_guards]
  constructor
  · intro guards
    exact ⟨guards.2.1, (proper_ancestor_interval J guards.1).mp guards.2.2.2⟩
  · rintro ⟨notTree, pre, post⟩
    have different : a ≠ b := by intro same; subst b; exact Nat.lt_irrefl _ pre
    have ancestor := (proper_ancestor_interval J different).mpr ⟨pre, post⟩
    refine ⟨different, notTree, ?_, ancestor⟩
    intro reverse
    exact different (ancestor_antisymm ancestor reverse)

theorem classify_back_interval [DecidableEq V] (J : Jungle V) (a b : V) :
    classify J a b = .back ↔
      J.pre (some b) < J.pre (some a) ∧ J.post (some a) < J.post (some b) := by
  rw [classifier_guards]
  constructor
  · intro guards
    exact (proper_ancestor_interval J (Ne.symm guards.1)).mp guards.2.2
  · intro interval
    have different : a ≠ b := by intro same; subst b; exact Nat.lt_irrefl _ interval.1
    have ancestor := (proper_ancestor_interval J (Ne.symm different)).mpr interval
    exact ⟨different, reverse_ancestor_not_tree ancestor different, ancestor⟩

theorem classify_cross_interval [DecidableEq V] (J : Jungle V) (a b : V) :
    classify J a b = .cross ↔
      J.post (some a) < J.pre (some b) ∨ J.post (some b) < J.pre (some a) := by
  rw [classifier_guards]
  constructor
  · intro guards
    exact (nonancestral_iff_disjoint J a b).mp ⟨guards.2.2.2, guards.2.2.1⟩
  · intro interval
    have neither := (nonancestral_iff_disjoint J a b).mpr interval
    refine ⟨?_, ?_, neither.2, neither.1⟩
    · intro same
      subst b
      exact neither.1 (ancestor_refl J a)
    · intro tree
      exact neither.1 (ReducibleFlow.Formal.reach_edge tree)

end LNF
