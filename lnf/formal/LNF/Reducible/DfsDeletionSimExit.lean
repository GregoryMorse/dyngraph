module

public import LNF.Reducible.DfsDeletionSimEnterGI

public section

/-! Exit steps (`DFS_DELETION_PROOF.md` 5.7) and frame stability.
    * with `ci1 = INF` the exit is stamped, and GI moves on when `q u = ts`;
    * with `ci1 = c1` and `q u > c1` the exit is not stamped (`post u = b u = q u > c1`);
    * a filter of a `p`-sorted list keeps its elements of `p ≤ P0` at their indices whenever the filters
      agree there: the live list of a tree frame is such a filter (GI5), so the cursor prefix is stable. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W] {c : Cfg W} {I : WIn W}

/-- the stamped exit of `u` -/
@[expose] def stampOut (u : W) (s : DS W) : DS W :=
  { s with post := upd s.post u s.ts, rev := updN s.rev s.ts u, ts := s.ts + 1, ci0 := s.ts + 1,
           done := u :: s.done, lg := s.lg ++ [(u, true)] }

theorem dExit_none (u : W) (s : DS W) (h : s.ci1 = none) : dExit u s = stampOut u s := by
  unfold dExit stampOut; simp [h, leB]

section
variable (T : Tgt c I)

/-- the ghost `done` does not enter GI -/
theorem GI_done (s : DS W) (H : GI T s) (u : W) : GI T { s with done := u :: s.done } :=
  ⟨H.pre, H.post, H.revP, H.revQ, H.revA, H.revB, H.vc, H.visC, H.ppar, H.predC, H.plist, H.cpar,
   H.clist, H.cstale, H.inv, H.ts0, H.tsle, H.ci0a, H.ci0b, H.ci0c, H.ci1, H.ci1a, H.ci1b, H.trig,
   H.trigMin, H.trigLast, H.pendPred, H.pr⟩

/-- a frozen frame exits unstamped -/
theorem dExit_frozen (s : DS W) (H : GI T s) (u : W) (hci : s.ci1 = some T.c1) (hq : T.c1 < T.q u) :
    dExit u s = { s with done := u :: s.done } := by
  have hts := H.ci1b hci
  have hp : s.post u = T.q u := by
    rw [H.post u, ite_eq_right (show ¬ T.q u < s.ts by omega)]
    exact (T.late_q u hq).symm
  have hl : leB (s.post u) s.ci1 = false := by
    rw [hci, hp]; simp [leB]; omega
  unfold dExit; simp [hl]

/-- the stamped exit of `u` at `ts = q u` -/
theorem GI_stampOut (s : DS W) (H : GI T s) (u : W) (hq : T.q u = s.ts) (hc1 : s.ts ≤ T.c1)
    (hci : s.ci1 = none) : GI T (stampOut u s) := by
  have hnp : ∀ v, T.p v ≠ s.ts := fun v h => T.p_ne_q v u (h.trans hq.symm)
  have hnq : ∀ v, v ≠ u → T.q v ≠ s.ts := fun v hv h => hv (T.q_inj _ _ (h.trans hq.symm))
  refine {
    pre := ?_, post := ?_, revP := ?_, revQ := ?_, revA := ?_, revB := ?_, vc := ?_, visC := ?_,
    ppar := H.ppar, predC := H.predC, plist := ?_, cpar := ?_, clist := ?_, cstale := ?_, inv := H.inv,
    ts0 := ?_, tsle := ?_, ci0a := ?_, ci0b := ?_, ci0c := ?_, ci1 := H.ci1, ci1a := ?_, ci1b := ?_,
    trig := H.trig, trigMin := H.trigMin, trigLast := ?_, pendPred := H.pendPred, pr := H.pr }
  · intro v
    show s.pre v = if T.p v < s.ts + 1 then T.p v else I.a v
    rw [H.pre v]
    have := hnp v
    by_cases h1 : T.p v < s.ts
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]
  · intro v
    show upd s.post u s.ts v = if T.q v < s.ts + 1 then T.q v else I.b v
    unfold upd
    by_cases e : v = u
    · rw [e, hq]; simp
    · rw [ite_eq_right e, H.post v]
      have := hnq v e
      by_cases h1 : T.q v < s.ts
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
  · intro v hv
    change T.p v < s.ts + 1 at hv
    show updN s.rev s.ts u (T.p v) = v
    unfold updN
    rw [ite_eq_right (hnp v)]; exact H.revP v (by have := hnp v; omega)
  · intro v hv
    change T.q v < s.ts + 1 at hv
    show updN s.rev s.ts u (T.q v) = v
    unfold updN
    by_cases e : v = u
    · rw [e, hq]; simp
    · rw [ite_eq_right (hnq v e)]; exact H.revQ v (by have := hnq v e; omega)
  · intro v hv
    change s.ts + 1 ≤ I.a v at hv
    show updN s.rev s.ts u (I.a v) = v
    unfold updN
    rw [ite_eq_right (by omega)]; exact H.revA v (by omega)
  · intro v hv
    change s.ts + 1 ≤ I.b v at hv
    show updN s.rev s.ts u (I.b v) = v
    unfold updN
    rw [ite_eq_right (by omega)]; exact H.revB v (by omega)
  · intro z
    show z ∈ s.vc ↔ inCW I z = true ∧ s.ts + 1 ≤ T.p z
    rw [H.vc z]
    have := hnp z
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · intro z hz
    show z ∈ s.vis ↔ T.p z < s.ts + 1
    rw [H.visC z hz]
    have := hnp z
    constructor <;> intro h <;> omega
  · intro x hx
    show kidsOf c s.tr x = (T.kids x).filter (plFilt T (stampOut u s))
    rw [H.plist x hx]
    apply List.filter_congr
    intro w _
    show (!inCW I w || decide (T.p w < s.ts) || (decide (s.trig = some w) && decide (w ∈ s.vc))) =
      (!inCW I w || decide (T.p w < s.ts + 1) || (decide (s.trig = some w) && decide (w ∈ s.vc)))
    rw [dec_lt_succ _ _ (hnp w)]
  · intro z hz hpz
    change T.p z < s.ts + 1 at hpz
    exact H.cpar z hz (by have := hnp z; omega)
  · intro z hz hpz
    change T.p z < s.ts + 1 at hpz
    show (kidsOf c s.tr z).filter (fun w => decide (T.p w < s.ts + 1)) =
      (T.kids z).filter (fun w => decide (T.p w < s.ts + 1))
    have e1 : (kidsOf c s.tr z).filter (fun w => decide (T.p w < s.ts + 1)) =
        (kidsOf c s.tr z).filter (fun w => decide (T.p w < s.ts)) :=
      List.filter_congr (fun w _ => dec_lt_succ _ _ (hnp w))
    have e2 : (T.kids z).filter (fun w => decide (T.p w < s.ts + 1)) =
        (T.kids z).filter (fun w => decide (T.p w < s.ts)) :=
      List.filter_congr (fun w _ => dec_lt_succ _ _ (hnp w))
    rw [e1, e2]
    exact H.clist z hz (by have := hnp z; omega)
  · intro z hz w hw h
    change s.ts + 1 ≤ T.p w at h
    exact H.cstale z hz w hw (by omega)
  · show I.a c.y ≤ s.ts + 1; have := H.ts0; omega
  · show s.ts + 1 ≤ T.c1 + 1; omega
  · show I.a c.y ≤ s.ts + 1; have := H.ts0; omega
  · show s.ts + 1 ≤ s.ts + 1; exact Nat.le_refl _
  · intro v hv
    exact hv
  · intro h
    exact hci
  · intro h
    change s.ci1 = some T.c1 at h
    rw [hci] at h; exact absurd h (by simp)
  · intro t ht htv
    obtain ⟨h1, h2⟩ := H.trigLast t ht htv
    refine ⟨by show T.p t < s.ts + 1; omega, fun t' h1' h2' h3' => ?_⟩
    change T.p t' < s.ts + 1 at h3'
    exact h2 t' h1' h2' (by have := hnp t'; omega)

end

/-- frame stability: a filter of a `p`-sorted list keeps its elements of `p ≤ P0` at their indices when
    the filters agree on `p ≤ P0` -/
theorem filter_idx_stable {α : Type _} (p : α → Nat) (f f' : α → Bool) (P0 : Nat) :
    ∀ (K : List α), K.Pairwise (fun x z => p x < p z) → (∀ w ∈ K, p w ≤ P0 → f w = f' w) →
    ∀ (j : Nat) (w : α), (K.filter f)[j]? = some w → p w ≤ P0 → (K.filter f')[j]? = some w := by
  intro K
  induction K with
  | nil => intro _ _ j w h; simp at h
  | cons a K ih =>
    intro hs hf j w h hw
    rw [List.pairwise_cons] at hs
    have hmem : w ∈ a :: K := (List.mem_filter.mp (List.mem_of_getElem? h)).1
    have hf' : ∀ w ∈ K, p w ≤ P0 → f w = f' w := fun w hw => hf w (List.mem_cons_of_mem _ hw)
    by_cases ha : p a ≤ P0
    · have hfa := hf a List.mem_cons_self ha
      cases hb : f a with
      | true =>
        have hb' : f' a = true := hfa ▸ hb
        have e1 : (a :: K).filter f = a :: K.filter f := by simp [hb]
        have e2 : (a :: K).filter f' = a :: K.filter f' := by simp [hb']
        rw [e1] at h; rw [e2]
        cases j with
        | zero => exact h
        | succ j =>
          rw [List.getElem?_cons_succ] at h ⊢
          exact ih hs.2 hf' j w h hw
      | false =>
        have hb' : f' a = false := hfa ▸ hb
        have e1 : (a :: K).filter f = K.filter f := by simp [hb]
        have e2 : (a :: K).filter f' = K.filter f' := by simp [hb']
        rw [e1] at h; rw [e2]
        exact ih hs.2 hf' j w h hw
    · exfalso
      rcases List.mem_cons.mp hmem with e | hk
      · rw [e] at hw; omega
      · have := hs.1 w hk; omega

/-- in a `p`-sorted list, a lower index has a smaller `p` -/
theorem sorted_get_le {α : Type _} (p : α → Nat) (L : List α) (hs : L.Pairwise (fun x z => p x < p z))
    (j i : Nat) (w v : α) (hj : L[j]? = some w) (hi : L[i]? = some v) (h : j ≤ i) : p w ≤ p v := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · rw [List.pairwise_iff_getElem] at hs
    obtain ⟨hjl, hjw⟩ := List.getElem?_eq_some_iff.mp hj
    obtain ⟨hil, hiv⟩ := List.getElem?_eq_some_iff.mp hi
    have := hs j i hjl hil h
    rw [hjw, hiv] at this; exact Nat.le_of_lt this
  · subst h; rw [hj] at hi; rw [Option.some.inj hi]; exact Nat.le_refl _

/-- in a `p`-sorted list, a smaller `p` has a lower index -/
theorem sorted_idx_lt {α : Type _} (p : α → Nat) (L : List α) (hs : L.Pairwise (fun x z => p x < p z))
    (j i : Nat) (w v : α) (hj : L[j]? = some w) (hi : L[i]? = some v) (h : p w < p v) : j < i := by
  rcases Nat.lt_or_ge j i with h' | h'
  · exact h'
  · have := sorted_get_le p L hs i j v w hi hj h'; omega

end LNF.Reducible.DfsDel
