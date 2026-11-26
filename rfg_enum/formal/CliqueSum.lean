module
public import TwoElimination

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem clique_gate_reach_state {H : V → V → Prop} {B S C : V → Prop} {a b : V}
    (symmetric : ∀ u v, H u v → H v u)
    (gate : ∀ u v, ¬ S u → S v → H u v → C v)
    (clique : ∀ u v, C u → C v → u ≠ v → H u v)
    (start : S a) (path : Reach (inside H B) a b) :
    (S b ∧ Reach (inside H (fun v => B v ∧ S v)) a b) ∨
      (¬ S b ∧ ∃ c, B c ∧ S c ∧ C c ∧ Reach (inside H (fun v => B v ∧ S v)) a c) := by
  induction path with
  | refl => exact Or.inl ⟨start, .refl⟩
  | @tail p q _ edge ih =>
      rcases ih with ⟨inP, before⟩ | ⟨outP, c, member, inC, boundary, before⟩
      · by_cases inQ : S q
        · exact Or.inl ⟨inQ, .tail before ⟨⟨edge.1, inP⟩, ⟨edge.2.1, inQ⟩, edge.2.2⟩⟩
        · exact Or.inr ⟨inQ, p, edge.1, inP,
            gate q p inQ inP (symmetric p q edge.2.2), before⟩
      · by_cases inQ : S q
        · have boundaryQ := gate p q outP inQ edge.2.2
          by_cases same : c = q
          · exact Or.inl ⟨inQ, same ▸ before⟩
          · exact Or.inl ⟨inQ, .tail before ⟨⟨member, inC⟩, ⟨edge.2.1, inQ⟩,
              clique c q boundary boundaryQ same⟩⟩
        · exact Or.inr ⟨inQ, c, member, inC, boundary, before⟩

theorem clique_gate_reach_confined {H : V → V → Prop} {B S C : V → Prop} {a b : V}
    (symmetric : ∀ u v, H u v → H v u)
    (gate : ∀ u v, ¬ S u → S v → H u v → C v)
    (clique : ∀ u v, C u → C v → u ≠ v → H u v)
    (start : S a) (last : S b) (path : Reach (inside H B) a b) :
    Reach (inside H (fun v => B v ∧ S v)) a b := by
  rcases clique_gate_reach_state symmetric gate clique start path with result | impossible
  · exact result.2
  · exact False.elim (impossible.1 last)

theorem k4_branch_boundary {H : V → V → Prop} (model : K4MinorModel H)
    {S C : V → Prop} (gate : ∀ u v, ¬ S u → S v → H u v → C v)
    (i : K4Label) {a : V} (member : model.branch i a) (outside : ¬ S a)
    (meets : ∃ b, model.branch i b ∧ S b) :
    ∃ c, model.branch i c ∧ S c ∧ C c := by
  obtain ⟨b, inBranch, inS⟩ := meets
  obtain ⟨u, c, outU, inC, edge, _⟩ := first_entry
    (model.connected i a b member inBranch) outside inS
  exact ⟨c, edge.2.1, inC, gate u c outU inC edge.2.2⟩

/-- If all four branch sets meet a side whose boundary is a clique,
their intersections with that side form an explicit K4 model. -/
noncomputable def K4MinorModel.clipCliqueRegion {H : V → V → Prop}
    (model : K4MinorModel H) (S C : V → Prop)
    (symmetric : ∀ u v, H u v → H v u)
    (gate : ∀ u v, ¬ S u → S v → H u v → C v)
    (clique : ∀ u v, C u → C v → u ≠ v → H u v)
    (meets : ∀ i, ∃ b, model.branch i b ∧ S b) : K4MinorModel (inside H S) where
  branch := fun i v => model.branch i v ∧ S v
  nonempty := meets
  connected := by
    intro i a b first second
    have path := clique_gate_reach_confined symmetric gate clique first.2 second.2
      (model.connected i a b first.1 second.1)
    exact reach_mono (fun _ _ edge => ⟨edge.1, edge.2.1, edge.1.2, edge.2.1.2, edge.2.2⟩) path
  disjoint := fun i j different v first second => model.disjoint i j different v first.1 second.1
  adjacent := by
    intro i j different
    obtain ⟨a, b, first, second, edge⟩ := model.adjacent i j different
    by_cases inA : S a
    · by_cases inB : S b
      · exact ⟨a, b, ⟨first, inA⟩, ⟨second, inB⟩, inA, inB, edge⟩
      · obtain ⟨c, member, inC, boundaryC⟩ := k4_branch_boundary model gate j second inB (meets j)
        have boundaryA := gate b a inB inA (symmetric a b edge)
        have differentAC : a ≠ c := fun same => model.disjoint i j different a first (same.symm ▸ member)
        exact ⟨a, c, ⟨first, inA⟩, ⟨member, inC⟩, inA, inC,
          clique a c boundaryA boundaryC differentAC⟩
    · obtain ⟨c, member, inC, boundaryC⟩ := k4_branch_boundary model gate i first inA (meets i)
      by_cases inB : S b
      · have boundaryB := gate a b inA inB edge
        have differentCB : c ≠ b := fun same => model.disjoint i j different c member (same.symm ▸ second)
        exact ⟨c, b, ⟨member, inC⟩, ⟨second, inB⟩, inC, inB,
          clique c b boundaryC boundaryB differentCB⟩
      · obtain ⟨d, memberD, inD, boundaryD⟩ := k4_branch_boundary model gate j second inB (meets j)
        have differentCD : c ≠ d := fun same => model.disjoint i j different c member (same.symm ▸ memberD)
        exact ⟨c, d, ⟨member, inC⟩, ⟨memberD, inD⟩, inC, inD,
          clique c d boundaryC boundaryD differentCD⟩

/-- Complete minors cannot straddle a clique separator. In particular
one- and two-sums along complete boundaries preserve K4-minor-freeness. -/
theorem clique_sum_no_k4_minor {H : V → V → Prop} {S C : V → Prop}
    (symmetric : ∀ u v, H u v → H v u)
    (gate : ∀ u v, ¬ S u → S v → H u v → C v)
    (clique : ∀ u v, C u → C v → u ≠ v → H u v)
    (leftFree : NoK4Minor (inside H S))
    (rightFree : NoK4Minor (inside H (fun v => ¬ S v ∨ C v))) : NoK4Minor H := by
  classical
  rintro ⟨model⟩
  by_cases allMeet : ∀ i, ∃ b, model.branch i b ∧ S b
  · exact leftFree ⟨model.clipCliqueRegion S C symmetric gate clique allMeet⟩
  · have missing : ∃ i, ¬ ∃ b, model.branch i b ∧ S b := by
      exact Classical.byContradiction (fun absent => allMeet (fun i =>
        Classical.byContradiction (fun noPoint => absent ⟨i, noPoint⟩)))
    obtain ⟨i, noPoint⟩ := missing
    let T : V → Prop := fun v => ¬ S v ∨ C v
    have otherGate : ∀ u v, ¬ T u → T v → H u v → C v := by
      intro u v outU inV edge
      have inU : S u := Classical.byContradiction (fun out => outU (Or.inl out))
      have notBoundary : ¬ C u := fun member => outU (Or.inr member)
      rcases inV with outV | boundaryV
      · exact False.elim (notBoundary (gate v u outV inU (symmetric u v edge)))
      · exact boundaryV
    have otherMeets : ∀ j, ∃ b, model.branch j b ∧ T b := by
      intro j
      by_cases same : i = j
      · subst j
        obtain ⟨b, member⟩ := model.nonempty i
        exact ⟨b, member, Or.inl (fun inS => noPoint ⟨b, member, inS⟩)⟩
      · obtain ⟨a, b, first, second, edge⟩ := model.adjacent i j same
        have outA : ¬ S a := fun inS => noPoint ⟨a, first, inS⟩
        by_cases inB : S b
        · exact ⟨b, second, Or.inr (gate a b outA inB edge)⟩
        · exact ⟨b, second, Or.inl inB⟩
    exact rightFree ⟨model.clipCliqueRegion T C symmetric otherGate clique otherMeets⟩

end ReducibleFlow.Formal

