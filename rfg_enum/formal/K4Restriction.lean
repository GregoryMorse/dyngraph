module
public import K4Quotient

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem inside_reach_start_or_eq {H : V → V → Prop} {S : V → Prop} {a b : V}
    (path : Reach (inside H S) a b) : S a ∨ a = b := by
  induction path with
  | refl => exact Or.inr rfl
  | @tail p q _ edge ih =>
      rcases ih with member | same
      · exact Or.inl member
      · exact Or.inl (same.symm ▸ edge.1)

theorem k4_inside_branches {H : V → V → Prop} {S : V → Prop}
    (model : K4MinorModel (inside H S)) : ∀ i v, model.branch i v → S v := by
  intro i v member
  obtain ⟨j, _, _, different, _⟩ := k4_other_three i
  obtain ⟨a, _, first, _, edge⟩ := model.adjacent i j different
  have path := reach_mono (fun _ _ edge => edge.2.2) (model.connected i v a member first)
  rcases inside_reach_start_or_eq path with inS | same
  · exact inS
  · exact same.symm ▸ edge.1

def K4MinorModel.toSubtype {H : V → V → Prop} {S : V → Prop}
    (model : K4MinorModel (inside H S)) : K4MinorModel (inducedRelation H S) where
  branch := fun i v => model.branch i v.val
  nonempty := by
    intro i
    obtain ⟨v, member⟩ := model.nonempty i
    exact ⟨⟨v, k4_inside_branches model i v member⟩, member⟩
  connected := by
    intro i a b first second
    have path : Reach (inside H (fun v => S v ∧ model.branch i v)) a.val b.val :=
      reach_mono (fun _ _ edge =>
        ⟨⟨edge.2.2.1, edge.1⟩, ⟨edge.2.2.2.1, edge.2.1⟩, edge.2.2.2.2⟩)
        (model.connected i a.val b.val first second)
    have helper : ∀ x y, Reach (inside H (fun v => S v ∧ model.branch i v)) x y →
        ∀ (hx : S x) (hy : S y),
        Reach (inside (inducedRelation H S) (fun v => model.branch i v.val)) ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y path
      induction path with
      | refl => exact fun _ _ => .refl
      | tail _ edge ih => exact fun hx _ => .tail (ih hx edge.1.1) ⟨edge.1.2, edge.2.1.2, edge.2.2⟩
    exact helper _ _ path a.property b.property
  disjoint := fun i j different v first second => model.disjoint i j different v.val first second
  adjacent := by
    intro i j different
    obtain ⟨a, b, first, second, edge⟩ := model.adjacent i j different
    exact ⟨⟨a, edge.1⟩, ⟨b, edge.2.1⟩, first, second, edge.2.2⟩

theorem no_k4_minor_inside {H : V → V → Prop} {S : V → Prop}
    (free : NoK4Minor (inducedRelation H S)) : NoK4Minor (inside H S) :=
  fun ⟨model⟩ => free ⟨model.toSubtype⟩

end ReducibleFlow.Formal

