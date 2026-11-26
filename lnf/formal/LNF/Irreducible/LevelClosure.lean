module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.Worklist

public section

/-! The dispatch's level closure is the construction's closure.

`levelEmit G st h lf v` is the list of keys a pop of the representative `v` pushes at stage `h`:
the lifts `lf w` of its plain predecessors `w` and of the sources of the records held at `v`,
kept when they land strictly inside `T(h)`.  When the lift `lf` (the climb `findLoopHead` against
the maintained map) agrees with the construction's representative map `st.rho` on the vertices
inside `T(h)` (which `flh_eq_rho_mixed` provides) and sees the same side of `T(h)` elsewhere, the
worklist's least closed set is exactly the set of group representatives of the closure body. -/

set_option autoImplicit false

namespace LNF.Irreducible

@[expose] def levelEmit (G : Flow) (st : CState) (h : Nat) (lf : Nat → Nat) (v : Nat) : List Nat :=
  ((G.verts.filter fun w => G.plain w v).filterMap fun w =>
      if G.anc h (lf w) && lf w != h then some (lf w) else none) ++
  ((st.ent v).filterMap fun p =>
      if G.anc h p.1 && lf p.1 != h then some (lf p.1) else none)

/-- The lift sees the construction's representative inside `T(h)` and the same side outside. -/
@[expose] def LiftAgrees (G : Flow) (st : CState) (h : Nat) (lf : Nat → Nat) : Prop :=
  ∀ w, w ∈ G.verts → (G.anc h (lf w) = true ↔ G.anc h (st.rho w) = true) ∧
    (G.anc h (st.rho w) = true → lf w = st.rho w) ∧
    (G.anc h w = true → G.anc h (st.rho w) = true)

/-- **The lifted ancestor test agrees with the raw one.** Extracted from the argument
`loopPreds_eq_levelEmit` makes once: `anc h (lf w)` and `anc h w` coincide for any `w ∈ G.verts`,
given `LiftAgrees` and that `lf` always climbs to an actual ancestor (`hlf`). This is the bridge
`loopPreds`'s lifted anc-check needs to match `levelEmit`'s raw one on the records branch. -/
theorem LiftAgrees.anc_iff {G : Flow} {st : CState} {h : Nat} {lf : Nat → Nat}
    (L : LiftAgrees G st h lf) (hlf : ∀ w ∈ G.verts, G.anc (lf w) w = true)
    {w : Nat} (wv : w ∈ G.verts) : G.anc h (lf w) = true ↔ G.anc h w = true :=
  ⟨fun a => anc_trans a (hlf w wv), fun a => ((L w wv).1).mpr ((L w wv).2.2 a)⟩

theorem levelEmit_sound {G : Flow} {st : CState} {h : Nat} {lf : Nat → Nat}
    (L : LiftAgrees G st h lf) (entV : ∀ g p, p ∈ st.ent g → p.1 ∈ G.verts) {v w : Nat}
    (fv : Fact G st h (.b v)) (hw : w ∈ levelEmit G st h lf v) : Fact G st h (.b w) := by
  unfold levelEmit at hw
  rcases List.mem_append.mp hw with c | c
  · rw [List.mem_filterMap] at c
    obtain ⟨w0, hw0, e⟩ := c
    rw [List.mem_filter] at hw0
    by_cases a : (G.anc h (lf w0) && lf w0 != h) = true
    · simp only [a, if_true, Option.some.injEq] at e
      have a1 : G.anc h (lf w0) = true := by simpa using (Bool.and_eq_true_iff.mp a).1
      have ne : lf w0 ≠ h := by simpa using (Bool.and_eq_true_iff.mp a).2
      have r1 : G.anc h (st.rho w0) = true := ((L w0 hw0.1).1).mp a1
      have eq := (L w0 hw0.1).2.1 r1
      rw [eq] at ne
      rw [← e, eq]
      exact Fact.absorb fv hw0.1 hw0.2 r1 ne
    · simp [a] at e
  · rw [List.mem_filterMap] at c
    obtain ⟨p, hp, e⟩ := c
    by_cases a : (G.anc h p.1 && lf p.1 != h) = true
    · simp only [a, if_true, Option.some.injEq] at e
      have a1 : G.anc h p.1 = true := by simpa using (Bool.and_eq_true_iff.mp a).1
      have ne : lf p.1 ≠ h := by simpa using (Bool.and_eq_true_iff.mp a).2
      have hv := entV v p hp
      have r1 : G.anc h (st.rho p.1) = true := (L p.1 hv).2.2 a1
      have eq := (L p.1 hv).2.1 r1
      rw [eq] at ne
      rw [← e, eq]
      exact Fact.reabsorb fv hp a1 ne
    · simp [a] at e

/-- Conversely every construction body representative is reached from the full seed set. -/
theorem fact_lfp {G : Flow} {st : CState} {h : Nat} {lf : Nat → Nat}
    (L : LiftAgrees G st h lf) (entV : ∀ g p, p ∈ st.ent g → p.1 ∈ G.verts) {g : Nat} (f : Fact G st h (.b g)) :
    Lfp (seeds G st h) (levelEmit G st h lf) g := by
  have key : ∀ x, Fact G st h x → (match x with
      | .b g => Lfp (seeds G st h) (levelEmit G st h lf) g | .r _ _ => True) := by
    intro x fx
    induction fx with
    | seed hs => exact Lfp.seed hs
    | @absorb u w fu hw pl ar rne ih =>
      refine Lfp.next ih ?_
      unfold levelEmit
      refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨w, List.mem_filter.mpr ⟨hw, pl⟩, ?_⟩)
      have eq := (L w hw).2.1 ar
      have : (G.anc h (lf w) && lf w != h) = true := by
        rw [eq]; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; exact ⟨ar, rne⟩
      rw [if_pos this, eq]
    | record _ _ _ _ _ => trivial
    | inherit _ _ _ _ => trivial
    | @reabsorb g w u fg hp ar rne ih =>
      refine Lfp.next ih ?_
      unfold levelEmit
      refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨(w, u), hp, ?_⟩)
      have wv : w ∈ G.verts := entV g (w, u) hp
      have r1 : G.anc h (st.rho w) = true := (L w wv).2.2 ar
      have eq := (L w wv).2.1 r1
      have : (G.anc h w && lf w != h) = true := by
        rw [eq]; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; exact ⟨ar, rne⟩
      rw [if_pos this, eq]
  exact key _ f

theorem flh_anc_self (anc : Nat → Nat → Bool) (head : Nat) (M : Nat → Option Nat)
    (refl : ∀ a, anc a a = true)
    (trans : ∀ a b c, anc a b = true → anc b c = true → anc a c = true)
    (hC : ∀ u p, M u = some p → anc p u = true) :
    ∀ n x, anc (flh anc M head n x) x = true := by
  intro n
  induction n with
  | zero => intro x; exact refl x
  | succ n ih =>
    intro x
    cases hM : M x with
    | none => simp only [flh, hM]; exact refl x
    | some p =>
      by_cases a : anc p head = true
      · simp only [flh, hM, a, ite_true]; exact refl x
      · simp only [flh, hM, a, ite_false]
        exact trans _ _ _ (ih p) (hC x p hM)

/-- Under the mixed-map hypotheses the climb agrees with the construction's representative map. -/
theorem liftAgrees_of_mixed {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') (M : Nat → Option Nat) (n : Nat) (hn : ∀ w ∈ G.verts, G.rk w < n)
    (hA : ∀ u p, G.anc h u = true → (done.foldl (step G) CState.init).hdr u = some p →
      M u = some p)
    (hB : ∀ u, u ∈ G.verts → G.anc h u = true → (done.foldl (step G) CState.init).hdr u = none →
      ∀ p, M u = some p → G.anc p h = true)
    (hC : ∀ u p, M u = some p → G.anc p u = true) :
    LiftAgrees G (done.foldl (step G) CState.init) h (flh G.anc M h n) := by
  have s0 : Stage G O CState.init (done ++ h :: R') := by rw [← c.eq]; exact stage_init G O
  have hs0 : HStage G O CState.init (done ++ h :: R') := by rw [← c.eq]; exact hstage_init G O
  have pre := hstage_prefix c.good c.memO c.sort done [] (h :: R') CState.init
    (by simpa using c.eq) s0 hs0
  have S := pre.1
  have HS := pre.2
  intro w hw
  have wO : w ∈ O := (c.memO w).mpr hw
  by_cases a : G.anc h w = true
  · by_cases wh : w = h
    · subst wh
      have rh : (done.foldl (step G) CState.init).rho w = w := S.fix w (by simp)
      have hh : (done.foldl (step G) CState.init).hdr w = none := (HS.hdr0 w wO).mpr rh
      have lf : flh G.anc M w n w = w := by
        obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hn w hw; omega⟩
        subst hk
        cases hM : M w with
        | none => simp [flh, hM]
        | some p => simp [flh, hM, hB w hw a hh p hM]
      rw [lf, rh]
      exact ⟨Iff.rfl, fun _ => rfl, fun x => x⟩
    · have eq := flh_eq_rho_mixed c hw a wh M hA hB n (hn w hw)
      obtain ⟨_, _, ra⟩ := c.rep_facts S hw a wh
      rw [eq]
      exact ⟨Iff.rfl, fun _ => rfl, fun _ => ra⟩
  · have na : G.anc h w = false := by simpa using a
    have lfa : G.anc (flh G.anc M h n w) w = true :=
      flh_anc_self G.anc h M (anc_refl G)
        (fun a b c x y => by
          have := (G.anc_iff a b).mp x; have := (G.anc_iff b c).mp y
          exact (G.anc_iff a c).mpr ⟨by omega, by omega⟩)
        hC n w
    have rho_anc : G.anc ((done.foldl (step G) CState.init).rho w) w = true := S.anc w wO
    have notin : ∀ r, G.anc r w = true → G.anc h r = true → G.anc h w = true := by
      intro r x y
      have := (G.anc_iff r w).mp x; have := (G.anc_iff h r).mp y
      exact (G.anc_iff h w).mpr ⟨by omega, by omega⟩
    refine ⟨?_, ?_, fun x => absurd x (by simpa using na)⟩
    · constructor
      · intro x; exact absurd (notin _ lfa x) (by simpa using na)
      · intro x; exact absurd (notin _ rho_anc x) (by simpa using na)
    · intro x; exact absurd (notin _ rho_anc x) (by simpa using na)

end LNF.Irreducible
