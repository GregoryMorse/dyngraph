module

public import Dom.Basic.Nca
public import Dom.Delete.Locality

/-! Subtree-internal dominance under deletion (round D06, part 2).

Let `c` be a vertex whose strict subtree does not contain the head `y` of the deleted edge `(x, y)`
(every child of `z = idom y` qualifies).  For `p` dominated by `c` the dominators after the deletion are
exactly

  `Dom' p = Dom' c ∪ {d ∈ subtree(c) : d dominates p in the old graph}`,

(`dom_sub`): the part of the dominator chain below `c` is unchanged, and only the chain above `c` is
renegotiated.  This is the `domSt`/`pseudoAffected` structure of the decremental algorithms.  The proof uses
the entry lemma: after the last visit of `c`, a walk stays inside `subtree(c)` (`tail_in_sub`), so it never
uses the deleted edge. -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r c d p v x y : Fin n} {S : Fin n → Prop} {u : Fin n} {k : Nat}

/-- A walk avoiding the head `y` of the removed edge is a walk of the smaller graph. -/
theorem PthL.del_avoid (hS : ∀ t, S t → t ≠ y) (q : PthL G S u v k) : PthL (G.del x y) S u v k := by
  induction q with
  | refl s => exact PthL.refl s
  | step _ e s ih => exact PthL.step ih ((Graph.del_edge _ _ _ _ _).mpr ⟨e, fun h => hS _ s h.2⟩) s

/-- **The tail of a walk after the last visit of `c` stays in the subtree of `c`.** -/
theorem tail_in_sub (hS : ∀ t, S t → t ≠ c) {b' : Fin n} (hb : Reach G r b') (hv : Dom G r c v)
    (hvc : v ≠ c) (q : PthL G S b' v k) : PthL G (fun t => S t ∧ Dom G r c t) b' v k := by
  revert hb hv hvc
  induction q with
  | refl s => intro _ hv _; exact PthL.refl ⟨s, hv⟩
  | step q' e s ih =>
    rename_i v0 w0 k0
    intro hb hv hvc
    have hv0 : Reach G r v0 := by
      obtain ⟨k1, p1⟩ := hb
      exact ⟨k1 + k0, p1.append (q'.mono fun _ _ => trivial)⟩
    exact PthL.step (ih hb (entry hv hvc e hv0) (hS _ q'.tgt)) e ⟨s, hv⟩

/-- **Subtree-internal dominance.**  Vertices dominated by `c` have, after the deletion of `(x, y)` with `y`
outside the strict subtree of `c`, the dominators of `c` together with their old dominators below `c`. -/
theorem dom_sub (hy : ¬ (Dom G r c y ∧ y ≠ c)) (hp : Dom G r c p) (hr' : Reach (G.del x y) r p) :
    Dom (G.del x y) r d p ↔ Dom (G.del x y) r d c ∨ (Dom G r c d ∧ Dom G r d p) := by
  have hcp' : Dom (G.del x y) r c p := dom_del_mono hp hr'
  constructor
  · intro h
    by_cases hdc : Dom (G.del x y) r d c
    · exact Or.inl hdc
    refine Or.inr ?_
    by_cases hpc : p = c
    · subst hpc; exact absurd h hdc
    have hrc' : Reach (G.del x y) r c := hcp'.reach_left
    have hW : AvReach (G.del x y) r d c := Classical.byContradiction fun hn => hdc ⟨hrc', hn⟩
    obtain ⟨kW, W⟩ := hW
    have hcG : Reach G r c := hp.reach_left
    have hstep : ∀ b', G c b' → Reach G r b' := by
      intro b' eb
      obtain ⟨kc, pc⟩ := hcG
      exact ⟨kc + 1, PthL.step pc eb trivial⟩
    have hcd : Dom G r c d := by
      obtain ⟨kQ, Q⟩ := hr'
      rcases Q.split_last c with a | ⟨k1, k2, _, _, tl⟩
      · exact absurd ⟨_, a.mono fun _ h => h.2⟩ hcp'.2
      · rcases tl with ⟨hv, _⟩ | ⟨b', k2', _, eb, q⟩
        · exact absurd hv hpc
        · have qG : PthL G (fun t => True ∧ t ≠ c) b' p k2' := q.graph_mono (fun _ _ e => e.1)
          have qc := tail_in_sub (fun t ht => ht.2) (hstep b' eb.1) hp hpc qG
          have qc' : PthL (G.del x y) (fun t => (True ∧ t ≠ c) ∧ Dom G r c t) b' p k2' :=
            qc.del_avoid (fun t ht hty => by subst hty; exact hy ⟨ht.2, ht.1.2⟩)
          rcases qc'.avoid_or_split d with av | ⟨j1, j2, _, t1, _⟩
          · have W' : PthL (G.del x y) (fun t => t ≠ d) r b' (kW + 1) := PthL.step W eb av.src.2
            exact absurd ⟨_, W'.append (av.mono fun _ h => h.2)⟩ h.2
          · exact t1.tgt.2
    refine ⟨hcd, ⟨hp.reach, fun ⟨kP, P⟩ => ?_⟩⟩
    rcases P.split_last c with a | ⟨k1, k2, _, _, tl⟩
    · exact hp.2 ⟨_, a.mono fun _ h => h.2⟩
    · rcases tl with ⟨hv, _⟩ | ⟨b'', k2'', _, eb, q''⟩
      · exact hpc hv
      · have qc := tail_in_sub (fun t ht => ht.2) (hstep b'' eb) hp hpc q''
        have qc' : PthL (G.del x y) (fun t => ((t ≠ d) ∧ t ≠ c) ∧ Dom G r c t) b'' p k2'' :=
          qc.del_avoid (fun t ht hty => by subst hty; exact hy ⟨ht.2, ht.1.2⟩)
        have hby : b'' ≠ y := fun hh => by
          subst hh; exact hy ⟨qc.src.2, qc.src.1.2⟩
        have eb' : (G.del x y) c b'' := (Graph.del_edge _ _ _ _ _).mpr ⟨eb, fun hh => hby hh.2⟩
        have W' : PthL (G.del x y) (fun t => t ≠ d) r b'' (kW + 1) :=
          PthL.step W eb' qc'.src.1.1
        exact h.2 ⟨_, W'.append (qc'.mono fun _ h => h.1.1)⟩
  · rintro (hdc | ⟨hcd, hdp⟩)
    · refine ⟨hr', fun ⟨k, q⟩ => ?_⟩
      rcases q.avoid_or_split c with a | ⟨k1, k2, _, q1, _⟩
      · exact hcp'.2 ⟨_, a.mono fun _ h => h.2⟩
      · exact hdc.2 ⟨_, q1⟩
    · exact dom_del_mono hdp hr'

end

end Dom
