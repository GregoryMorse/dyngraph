module

public import Dom.Replay.Step

/-! The chain of replay calls and the final cut (round D06, obligation 2, part 3).

`dec_dom_sreedhar_gao_lee` (line 157) detaches the unreachable subtree `R = subtree(y)` and then runs
`do_dec(None, b)` for every J-target `b` of `R` that is still in the tree.  Semantically:

* `Replay D P bs Q` -- the calls on the targets `bs` take the removed set `P` (`H = G − R × P`) to `Q`; a target
  that is not in the tree (unreachable, inside `R`) or is the root is skipped, any other target runs one call
  (`Dec.Ctx.ofRem`) that enlarges the removed set by the affected set `A`;
* `replay_exists` -- the calls can always be performed (a target outside `R` other than the root has an
  immediate dominator);
* `Replay.cover` / `Replay.nR` -- the final removed set contains every target and stays outside `R`;
* `final_cut` -- **the replay is correct**: when every edge from `R` to a vertex outside `R` (other than the
  root) ends in the final removed set, `Dom(G − R × Q)` and `Dom(G − (x, y))` agree on the vertices outside `R`,
  i.e. the tree after the replay is the dominator tree after the deletion;
* `detach_iff` -- the Python guard of line 159 is exactly `Detach`;
* `leave_jedge` -- the edges leaving `R` are J-edges, so the targets are the J-successors of the subtree. -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r x y b : Fin n}

namespace Detach

variable (D : Detach G r x y)
include D

/-- Walks of the graph after the deletion are walks of `rmG` (they never visit `R`). -/
theorem g'_walk_rm_S {P : Fin n → Prop} {S : Fin n → Prop} {v : Fin n} {k : Nat}
    (p : PthL (G.del x y) S r v k) : PthL (rmG G (Dom G r y) P) S r v k := by
  induction p with
  | refl s => exact PthL.refl s
  | step p' e s ih =>
    rename_i v0 w0 k0
    have hr0 : Reach (G.del x y) r v0 := ⟨k0, p'.mono fun _ _ => trivial⟩
    have hv0 : Reach G r v0 := ⟨k0, (p'.mono fun _ _ => trivial).graph_mono fun _ _ e => e.1⟩
    have hn : ¬ Dom G r y v0 := (D.reach_g'_iff hv0).mp hr0
    exact PthL.step ih (rmG_src e.1 hn) s

/-- A walk of `rmG G R Q` to a vertex outside `R` can be taken in the graph after the deletion, when every edge
from `R` to a non-root vertex outside `R` ends in `Q`. -/
theorem rm_walk_g' {Q : Fin n → Prop} {d v : Fin n} {k : Nat}
    (hcov : ∀ s t, G s t → Dom G r y s → ¬ Dom G r y t → t ≠ r → Q t) (hvR : ¬ Dom G r y v)
    (p : PthL (rmG G (Dom G r y) Q) (fun t => t ≠ d) r v k) :
    ∃ k', PthL (G.del x y) (fun t => t ≠ d) r v k' := by
  have hyR : Dom G r y y := dom_self D.reach_y
  have conv : ∀ {u : Fin n} {j : Nat}, PthL (rmG G (Dom G r y) Q) (fun t => t ≠ d ∧ ¬ Dom G r y t) u v j →
      ∃ k', PthL (G.del x y) (fun t => t ≠ d) u v k' := by
    intro u j q
    have q' := (q.graph_mono rmG_sub).del_avoid (x := x) (y := y)
      (S := fun t => t ≠ d ∧ ¬ Dom G r y t) (fun t h hty => h.2 (hty ▸ hyR))
    exact ⟨j, q'.mono fun _ h => h.1⟩
  rcases p.split_pred (Dom G r y) with p' | ⟨k1, k2, s', _, _, hRs, tail⟩
  · exact conv p'
  · rcases tail with ⟨hv, _⟩ | ⟨t, k2', _, e, Wt⟩
    · exact absurd (hv ▸ hRs) hvR
    · have ht : ¬ Dom G r y t := Wt.src.2
      by_cases htr : t = r
      · subst htr
        exact conv Wt
      · exact absurd ⟨hRs, hcov s' t e.1 hRs ht htr⟩ e.2

/-- **The final cut.**  After the replay, the dominators of the vertices outside `R` are those of the graph
after the deletion. -/
theorem final_cut {Q : Fin n → Prop} (hQ : ∀ t, Q t → ¬ Dom G r y t)
    (hcov : ∀ s t, G s t → Dom G r y s → ¬ Dom G r y t → t ≠ r → Q t) {v : Fin n}
    (hv : Reach G r v) (hvR : ¬ Dom G r y v) (d : Fin n) :
    Dom (rmG G (Dom G r y) Q) r d v ↔ Dom (G.del x y) r d v := by
  constructor
  · intro h
    exact ⟨(D.reach_g'_iff hv).mpr hvR, fun ⟨k, p⟩ => h.2 ⟨k, D.g'_walk_rm_S p⟩⟩
  · intro h
    refine ⟨(D.reach_rm hQ).mpr hv, fun ⟨k, p⟩ => ?_⟩
    obtain ⟨k', q⟩ := D.rm_walk_g' hcov hvR p
    exact h.2 ⟨k', q⟩

end Detach

/-! ### The chain of calls -/

/-- The calls of the replay on the targets `bs`. -/
inductive Replay (D : Detach G r x y) : (Fin n → Prop) → List (Fin n) → (Fin n → Prop) → Prop
  | nil {P : Fin n → Prop} : Replay D P [] P
  | skip {P Q : Fin n → Prop} {b : Fin n} {bs : List (Fin n)} :
      (¬ Reach G r b ∨ Dom G r y b ∨ b = r) → Replay D P bs Q → Replay D P (b :: bs) Q
  | call {P Q : Fin n → Prop} {b z : Fin n} {bs : List (Fin n)} :
      Reach G r b → ¬ Dom G r y b → b ≠ r → IDom (rmG G (Dom G r y) P) r z b →
      Replay D (repP G r y P b) bs Q → Replay D P (b :: bs) Q

namespace Replay

variable {D : Detach G r x y} {P Q : Fin n → Prop} {bs : List (Fin n)}

/-- The removed set stays outside `R`. -/
theorem nR (h : Replay D P bs Q) (hP : ∀ t, P t → ¬ Dom G r y t) : ∀ t, Q t → ¬ Dom G r y t := by
  induction h with
  | nil => exact hP
  | skip _ _ ih => exact ih hP
  | call _ hb _ _ _ ih => exact ih (repP_nR hP hb)

/-- The removed set grows and eventually contains every target outside `R` and different from the root. -/
theorem cover (h : Replay D P bs Q) :
    (∀ t, P t → Q t) ∧ (∀ t, t ∈ bs → Reach G r t → ¬ Dom G r y t → t ≠ r → Q t) := by
  induction h with
  | nil => exact ⟨fun _ h => h, fun t ht => absurd ht (by simp)⟩
  | skip hs _ ih =>
    refine ⟨ih.1, fun t ht hr hn htr => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht'
    · rcases hs with h1 | h1 | h1
      · exact absurd hr h1
      · exact absurd h1 hn
      · exact absurd h1 htr
    · exact ih.2 t ht' hr hn htr
  | @call P Q b z bs hr hb hbr _ _ ih =>
    refine ⟨fun t ht => ih.1 t (repP_mono t ht), fun t ht hr' hn htr => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ih.1 t (Or.inr ⟨IdfR.base, rfl⟩)
    · exact ih.2 t ht' hr' hn htr

end Replay

/-- **The calls can always be performed.** -/
theorem replay_exists (D : Detach G r x y) (bs : List (Fin n)) :
    ∀ P : Fin n → Prop, (∀ t, P t → ¬ Dom G r y t) → ∃ Q, Replay D P bs Q := by
  induction bs with
  | nil => exact fun P _ => ⟨P, Replay.nil⟩
  | cons b bs ih =>
    intro P hP
    by_cases hs : ¬ Reach G r b ∨ Dom G r y b ∨ b = r
    · obtain ⟨Q, hQ⟩ := ih P hP
      exact ⟨Q, Replay.skip hs hQ⟩
    · have hr : Reach G r b := Classical.byContradiction fun h => hs (Or.inl h)
      have hb : ¬ Dom G r y b := fun h => hs (Or.inr (Or.inl h))
      have hbr : b ≠ r := fun h => hs (Or.inr (Or.inr h))
      have hrH : Reach (rmG G (Dom G r y) P) r b := (D.reach_rm hP).mpr hr
      obtain ⟨z, hz⟩ := idom_exists hrH hbr
      obtain ⟨Q, hQ⟩ := ih (repP G r y P b) (repP_nR hP hb)
      exact ⟨Q, Replay.call hr hb hbr hz hQ⟩

/-- **The replay is correct.**  Starting from the full graph (`P = ∅`), after the calls on any list of targets
that contains every edge head leaving `R`, the tree of the replay (`Dom(G − R × Q)`) agrees on the vertices
outside `R` with the dominator tree after the deletion of `(x, y)`. -/
theorem replay_correct (D : Detach G r x y) {Q : Fin n → Prop} {bs : List (Fin n)}
    (h : Replay D (fun _ => False) bs Q)
    (hbs : ∀ s t, G s t → Dom G r y s → ¬ Dom G r y t → t ≠ r → t ∈ bs) {v : Fin n}
    (hv : Reach G r v) (hvR : ¬ Dom G r y v) (d : Fin n) :
    Dom (rmG G (Dom G r y) Q) r d v ↔ Dom (G.del x y) r d v := by
  have hQ := h.nR (fun _ h => h.elim)
  refine D.final_cut hQ (fun s t e hs ht htr => ?_) hv hvR d
  exact h.cover.2 t (hbs s t e hs ht htr) (Reach.of_edge hs.reach e) ht htr

/-- The edges leaving the subtree `R` are J-edges. -/
theorem leave_jedge {s t : Fin n} (e : G s t) (hs : Dom G r y s)
    (ht : ¬ Dom G r y t) : JEdge G r s t := by
  refine ⟨e, hs.reach, fun hi => ht ?_⟩
  exact dom_trans hs hi.2.1

/-- **The Python guard of line 159 is `Detach`:** `x = idom y` and every predecessor of `y` after the deletion
is unreachable or lies in the subtree of `y` (`isAncestor(z, y)`). -/
theorem detach_iff :
    Detach G r x y ↔
      (G x y ∧ IDom G r x y ∧ ∀ p, (G.del x y) p y → Reach G r p → Dom G r y p) := by
  constructor
  · intro D
    refine ⟨D.hxy, D.hy, fun p e hp => ?_⟩
    apply Classical.byContradiction
    intro hn
    have hav : AvReach G r y p := Classical.byContradiction fun h => hn ⟨hp, h⟩
    obtain ⟨k, q⟩ := hav
    have q' : PthL (G.del x y) (fun t => True ∧ t ≠ y) r p k :=
      D.walk_g' (q.mono fun _ h => ⟨trivial, h⟩)
    exact D.hdet ⟨k + 1, PthL.step (q'.mono fun _ _ => trivial) e trivial⟩
  · rintro ⟨hxy, hy, hall⟩
    refine ⟨hxy, hy, ?_⟩
    rintro ⟨k, p⟩
    rcases p.split_first y with av | ⟨k1, k2, _, _, pre⟩
    · -- the walk avoids `y` but ends at `y`
      exact av.tgt.2 rfl
    · rcases pre with ⟨hu, _⟩ | ⟨a, k1', _, pfx, ea⟩
      · exact Dec.kid_ne_root hy (hu.symm)
      · have hpG : PthL G (fun t => True ∧ t ≠ y) r a k1' :=
          (pfx.graph_mono fun _ _ e => e.1)
        have hRa : Reach G r a := ⟨k1', hpG.mono fun _ _ => trivial⟩
        have hda := hall a ea hRa
        exact hda.2 ⟨k1', hpG.mono fun _ h => h.2⟩

end

end Dom
