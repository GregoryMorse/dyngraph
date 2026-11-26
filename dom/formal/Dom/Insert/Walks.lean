module

public import Dom.Basic.Nca

/-! Walks and dominance after inserting an edge (round D04, part 1).

`ins_walk`: a walk in `G.ins a b` is a walk in `G`, or it splits into a `G`-walk to `a` and a `G`-walk
from `b`.  Hence `dom_ins_iff`: for `x`, `y` reachable, `d` dominates `v` after inserting `(x, y)` iff it
dominated `v` before and either dominates `x` or every `G`-walk `y ~> v` passes `d`. -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {S : Fin n → Prop} {a b u v w x y : Fin n} {k k1 k2 : Nat}

theorem PthL.ins_walk (p : PthL (G.ins a b) S u v k) :
    (∃ k', PthL G S u v k') ∨ ((∃ k1, PthL G S u a k1) ∧ (∃ k2, PthL G S b v k2)) := by
  induction p with
  | refl s => exact Or.inl ⟨0, PthL.refl s⟩
  | step p e s ih =>
    rcases e with e | ⟨rfl, rfl⟩
    · rcases ih with ⟨k', q⟩ | ⟨h1, k2, q⟩
      · exact Or.inl ⟨k' + 1, PthL.step q e s⟩
      · exact Or.inr ⟨h1, k2 + 1, PthL.step q e s⟩
    · rcases ih with ⟨k', q⟩ | ⟨h1, k2, q⟩
      · exact Or.inr ⟨⟨k', q⟩, 0, PthL.refl s⟩
      · exact Or.inr ⟨h1, 0, PthL.refl s⟩

theorem PthL.ins_join (p : PthL G S u a k1) (q : PthL G S b v k2) :
    PthL (G.ins a b) S u v (k1 + 1 + k2) := by
  have p' : PthL (G.ins a b) S u a k1 := p.graph_mono fun _ _ e => Or.inl e
  have q' : PthL (G.ins a b) S b v k2 := q.graph_mono fun _ _ e => Or.inl e
  exact (PthL.step p' (Or.inr ⟨rfl, rfl⟩) q.src).append q'

/-- Reachability is unchanged by inserting an edge between two reachable vertices. -/
theorem reach_ins_iff {r : Fin n} (hy : Reach G r y) : Reach (G.ins x y) r v ↔ Reach G r v := by
  constructor
  · rintro ⟨k, p⟩
    rcases p.ins_walk with h | ⟨_, k2, q⟩
    · exact h
    · obtain ⟨k0, p0⟩ := hy
      exact ⟨_, p0.append q⟩
  · rintro ⟨k, p⟩
    exact ⟨k, p.graph_mono fun _ _ e => Or.inl e⟩

/-- **Dominance after an insertion.** -/
theorem dom_ins_iff {r d : Fin n} (hx : Reach G r x) (hy : Reach G r y) :
    Dom (G.ins x y) r d v ↔
      Dom G r d v ∧ (Dom G r d x ∨ ¬ ∃ k, PthL G (fun t => t ≠ d) y v k) := by
  constructor
  · intro h
    have hr : Reach G r v := (reach_ins_iff hy).mp h.1
    refine ⟨⟨hr, fun ⟨k, p⟩ => h.2 ⟨k, p.graph_mono fun _ _ e => Or.inl e⟩⟩, ?_⟩
    by_cases hd : Dom G r d x
    · exact Or.inl hd
    · right
      rintro ⟨k2, q⟩
      have avx : AvReach G r d x := Classical.byContradiction fun hn => hd ⟨hx, hn⟩
      obtain ⟨k1, p⟩ := avx
      exact h.2 ⟨_, p.ins_join q⟩
  · rintro ⟨hd, h⟩
    refine ⟨(reach_ins_iff hy).mpr hd.1, fun ⟨k, p⟩ => ?_⟩
    rcases p.ins_walk with ⟨k', q⟩ | ⟨⟨k1, q1⟩, ⟨k2, q2⟩⟩
    · exact hd.2 ⟨k', q⟩
    · rcases h with h | h
      · exact h.2 ⟨k1, q1⟩
      · exact h ⟨k2, q2⟩

end

end Dom
