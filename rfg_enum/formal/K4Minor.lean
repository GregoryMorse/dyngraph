module
public import FlatPortCompletion

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

inductive K4Label where
  | zero | one | two | three
  deriving DecidableEq

/-- The standard branch-set description of a K4 minor: four disjoint
nonempty connected sets, with an edge between every distinct pair. -/
structure K4MinorModel (H : V → V → Prop) where
  branch : K4Label → V → Prop
  nonempty : ∀ i, ∃ v, branch i v
  connected : ∀ i a b, branch i a → branch i b → Reach (inside H (branch i)) a b
  disjoint : ∀ i j, i ≠ j → ∀ v, branch i v → branch j v → False
  adjacent : ∀ i j, i ≠ j → ∃ a b, branch i a ∧ branch j b ∧ H a b

def NoK4Minor (H : V → V → Prop) : Prop := ¬ Nonempty (K4MinorModel H)

theorem k4_other_three (i : K4Label) :
    ∃ j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  cases i with
  | zero => exact ⟨.one, .two, .three, by decide⟩
  | one => exact ⟨.zero, .two, .three, by decide⟩
  | two => exact ⟨.zero, .one, .three, by decide⟩
  | three => exact ⟨.zero, .one, .two, by decide⟩

def K4MinorModel.mono {H F : V → V → Prop} (model : K4MinorModel H)
    (included : ∀ a b, H a b → F a b) : K4MinorModel F where
  branch := model.branch
  nonempty := model.nonempty
  connected := fun _ _ _ first second =>
    reach_mono (fun _ _ edge => ⟨edge.1, edge.2.1, included _ _ edge.2.2⟩)
      (model.connected _ _ _ first second)
  disjoint := model.disjoint
  adjacent := by
    intro i j different
    obtain ⟨a, b, first, second, edge⟩ := model.adjacent i j different
    exact ⟨a, b, first, second, included a b edge⟩

def K4MinorModel.restrictTo {H : V → V → Prop} (model : K4MinorModel H) (S : V → Prop)
    (covered : ∀ i v, model.branch i v → S v) : K4MinorModel (inside H S) where
  branch := model.branch
  nonempty := model.nonempty
  connected := fun i _ _ first second =>
    reach_mono (fun a b edge => ⟨edge.1, edge.2.1,
      covered i a edge.1, covered i b edge.2.1, edge.2.2⟩)
      (model.connected i _ _ first second)
  disjoint := model.disjoint
  adjacent := by
    intro i j different
    obtain ⟨a, b, first, second, edge⟩ := model.adjacent i j different
    exact ⟨a, b, first, second, covered i a first, covered j b second, edge⟩

theorem three_neighbours_not_two {H : V → V → Prop} {v a b c : V}
    (two : ∃ p q, ∀ w, H v w → w = p ∨ w = q)
    (first : H v a) (second : H v b) (third : H v c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  obtain ⟨p, q, all⟩ := two
  rcases all a first with leftA | rightA <;>
    rcases all b second with leftB | rightB <;>
      rcases all c third with leftC | rightC <;> simp_all

theorem simplicial_delete_reach_state {H : V → V → Prop} {v a b : V}
    (symmetric : ∀ x y, H x y → H y x)
    (clique : ∀ x y, H v x → H v y → x ≠ y → H x y)
    (start : a ≠ v) (path : Reach H a b) :
    (b ≠ v ∧ Reach (deleteVertex H v) a b) ∨
      (b = v ∧ ∃ p, p ≠ v ∧ Reach (deleteVertex H v) a p ∧ H p v) := by
  induction path with
  | refl => exact Or.inl ⟨start, .refl⟩
  | @tail p q _ edge ih =>
      rcases ih with ⟨notP, before⟩ | ⟨atV, u, notU, before, last⟩
      · by_cases atV : q = v
        · exact Or.inr ⟨atV, p, notP, before, atV ▸ edge⟩
        · exact Or.inl ⟨atV, .tail before ⟨notP, atV, edge⟩⟩
      · subst p
        by_cases atV : q = v
        · exact Or.inr ⟨atV, u, notU, before, last⟩
        · by_cases same : u = q
          · exact Or.inl ⟨atV, same ▸ before⟩
          · exact Or.inl ⟨atV, .tail before ⟨notU, atV,
              clique u q (symmetric u v last) edge same⟩⟩

theorem simplicial_delete_reach {H : V → V → Prop} {v a b : V}
    (symmetric : ∀ x y, H x y → H y x)
    (clique : ∀ x y, H v x → H v y → x ≠ y → H x y)
    (start : a ≠ v) (last : b ≠ v) (path : Reach H a b) :
    Reach (deleteVertex H v) a b := by
  rcases simplicial_delete_reach_state symmetric clique start path with result | impossible
  · exact result.2
  · exact False.elim (last impossible.1)

theorem k4_branch_survives_simplicial {H : V → V → Prop} (model : K4MinorModel H) (v : V)
    (two : ∃ p q, ∀ w, H v w → w = p ∨ w = q) :
    ∀ i, ∃ w, model.branch i w ∧ w ≠ v := by
  intro i
  apply Classical.byContradiction
  intro missing
  have singleton : ∀ a, model.branch i a → a = v := by
    intro a member
    exact Classical.byContradiction (fun different => missing ⟨a, member, different⟩)
  obtain ⟨j, k, l, ij, ik, il, jk, jl, kl⟩ := k4_other_three i
  obtain ⟨a, b, ha, hb, ab⟩ := model.adjacent i j ij
  obtain ⟨c, d, hc, hd, cd⟩ := model.adjacent i k ik
  obtain ⟨e, f, he, hf, ef⟩ := model.adjacent i l il
  have bd : b ≠ d := fun same => model.disjoint j k jk b hb (same.symm ▸ hd)
  have bf : b ≠ f := fun same => model.disjoint j l jl b hb (same.symm ▸ hf)
  have df : d ≠ f := fun same => model.disjoint k l kl d hd (same.symm ▸ hf)
  exact three_neighbours_not_two two (singleton a ha ▸ ab) (singleton c hc ▸ cd)
    (singleton e he ▸ ef) bd bf df

theorem k4_branch_neighbour {H : V → V → Prop} (model : K4MinorModel H) {v : V}
    (i : K4Label) (member : model.branch i v)
    (survives : ∃ w, model.branch i w ∧ w ≠ v) :
    ∃ w, model.branch i w ∧ w ≠ v ∧ H v w := by
  obtain ⟨w, inBranch, different⟩ := survives
  obtain ⟨a, b, same, notB, edge, _⟩ := first_entry
    (S := fun x => x ≠ v) (model.connected i v w member inBranch) (by simp) different
  have av : a = v := Classical.byContradiction same
  subst a
  exact ⟨b, edge.2.1, notB, edge.2.2⟩

/-- A K4 branch-set model survives removal of a simplicial vertex of
degree at most two. The surviving sets and replacement adjacencies are
constructed explicitly; no graph-minor preservation premise is used. -/
noncomputable def K4MinorModel.removeSimplicial {H : V → V → Prop}
    (model : K4MinorModel H) (v : V)
    (symmetric : ∀ x y, H x y → H y x)
    (two : ∃ p q, ∀ w, H v w → w = p ∨ w = q)
    (clique : ∀ x y, H v x → H v y → x ≠ y → H x y) :
    K4MinorModel (deleteVertex H v) where
  branch := fun i w => model.branch i w ∧ w ≠ v
  nonempty := k4_branch_survives_simplicial model v two
  connected := by
    intro i a b first second
    have symmetricInside : ∀ x y, inside H (model.branch i) x y → inside H (model.branch i) y x :=
      fun x y edge => ⟨edge.2.1, edge.1, symmetric x y edge.2.2⟩
    have cliqueInside : ∀ x y, inside H (model.branch i) v x →
        inside H (model.branch i) v y → x ≠ y → inside H (model.branch i) x y :=
      fun x y left right different => ⟨left.2.1, right.2.1, clique x y left.2.2 right.2.2 different⟩
    have path := simplicial_delete_reach symmetricInside cliqueInside first.2 second.2
      (model.connected i a b first.1 second.1)
    exact reach_mono (fun _ _ edge =>
      ⟨⟨edge.2.2.1, edge.1⟩, ⟨edge.2.2.2.1, edge.2.1⟩, edge.1, edge.2.1, edge.2.2.2.2⟩) path
  disjoint := fun i j different w first second => model.disjoint i j different w first.1 second.1
  adjacent := by
    intro i j different
    obtain ⟨a, b, first, second, edge⟩ := model.adjacent i j different
    by_cases av : a = v
    · subst a
      have bv : b ≠ v := fun same => model.disjoint i j different v first (same ▸ second)
      obtain ⟨w, inBranch, notW, neighbour⟩ := k4_branch_neighbour model i first
        (k4_branch_survives_simplicial model v two i)
      have wb : w ≠ b := fun same => model.disjoint i j different w inBranch (same.symm ▸ second)
      exact ⟨w, b, ⟨inBranch, notW⟩, ⟨second, bv⟩, notW, bv, clique w b neighbour edge wb⟩
    · by_cases bv : b = v
      · subst b
        obtain ⟨w, inBranch, notW, neighbour⟩ := k4_branch_neighbour model j second
          (k4_branch_survives_simplicial model v two j)
        have aw : a ≠ w := fun same => model.disjoint i j different a first (same.symm ▸ inBranch)
        exact ⟨a, w, ⟨first, av⟩, ⟨inBranch, notW⟩, av, notW,
          clique a w (symmetric a v edge) neighbour aw⟩
      · exact ⟨a, b, ⟨first, av⟩, ⟨second, bv⟩, av, bv, edge⟩

end ReducibleFlow.Formal

