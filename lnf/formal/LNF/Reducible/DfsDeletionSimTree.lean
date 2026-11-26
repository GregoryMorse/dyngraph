module

public import LNF.Reducible.DfsDeletionSimExit

public section

/-! Tree frames (`u ∈ P`, `DFS_DELETION_PROOF.md` 5.3): the live list is the GI5 filter of `u`'s W-kids,
    sorted by `p`. From this:
    * `tree_fu`/`tree_af`: the first unfinished element is entered no later than `ts`, and with everything
      finished `ts = q u` (Euler adjacency `top` plus NEXT);
    * `tree_stay`: a child keeps its index while the list changes behind the cursor;
    * the loop steps A (finished), B (frozen) and C (the call, with its precondition), the invariant after
      the call (`tree_after`, `tree_after_frozen`), and the invariant at the loop start. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W] {c : Cfg W} {I : WIn W}

/-- in a `p`-sorted list, a higher index has a larger `p` -/
theorem sorted_get_lt {α : Type _} (p : α → Nat) (L : List α) (hs : L.Pairwise (fun x z => p x < p z))
    (i j : Nat) (v w : α) (hi : L[i]? = some v) (hj : L[j]? = some w) (h : i < j) : p v < p w := by
  rw [List.pairwise_iff_getElem] at hs
  obtain ⟨hil, hiv⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hjl, hjw⟩ := List.getElem?_eq_some_iff.mp hj
  have := hs i j hil hjl h
  rw [hiv, hjw] at this; exact this

namespace Tgt
variable (T : Tgt c I)

/-- right after the exit of a kid `v` of `u`, no proper descendant of `u` is open -/
theorem no_act_after (u v w : W) (hv : v ∈ T.kids u) (hw1 : T.p u < T.p w) (_hw2 : T.q w < T.q u)
    (ha : T.act (T.q v + 1) w) : False := by
  obtain ⟨a1, a2⟩ := ha
  have hne := T.p_ne_q w v
  have hv1 := T.p_lt_q v
  rcases T.lam w v with h | h | h | h
  · have hwv : w ≠ v := fun e => by rw [e] at a2; omega
    obtain ⟨b1, b2⟩ := T.strict_of_le w v h hwv
    have := T.anc_par w v (T.kid_ne_root u v hv) b1 b2
    rw [T.par_of_kid u v hv] at this
    omega
  · omega
  · omega
  · omega

end Tgt

section
variable (T : Tgt c I)

/-- a W-kid of a `P`-vertex entered by `ts` is in its live list -/
theorem plFilt_of_le (u : W) (hu : inCW I u = false) (s : DS W) (H : GI T s) (hok : TrigOK T s)
    (w : W) (hw : w ∈ T.kids u) (hp : T.p w ≤ s.ts) : plFilt T s w = true := by
  unfold plFilt
  cases hC : inCW I w with
  | false => simp
  | true =>
    rcases Nat.lt_or_eq_of_le hp with h | h
    · simp [h]
    · have hpar : inCW I (T.par w) = false := by rw [T.par_of_kid u w hw]; exact hu
      obtain ⟨h1, h2⟩ := next_pending T s H hok w hC hpar h
      simp [h1, h2]

theorem tree_sorted (u : W) (hu : inCW I u = false) (s : DS W) (H : GI T s) :
    (kidsOf c s.tr u).Pairwise (fun x z => T.p x < T.p z) := by
  rw [H.plist u hu]; exact (T.kids_sorted u).filter _

theorem tree_mem (u : W) (hu : inCW I u = false) (s : DS W) (H : GI T s) (w : W) :
    w ∈ kidsOf c s.tr u ↔ w ∈ T.kids u ∧ plFilt T s w = true := by
  rw [H.plist u hu, List.mem_filter]

/-- a W-kid of `u` entered by `ts` sits at some index of the live list -/
theorem tree_idx (u : W) (hu : inCW I u = false) (s : DS W) (H : GI T s) (hok : TrigOK T s)
    (w : W) (hw : w ∈ T.kids u) (hp : T.p w ≤ s.ts) : ∃ k : Nat, (kidsOf c s.tr u)[k]? = some w :=
  List.mem_iff_getElem?.mp ((tree_mem T u hu s H w).mpr ⟨hw, plFilt_of_le T u hu s H hok w hw hp⟩)

/-- FU: the first unfinished element of the live list is entered no later than `ts` -/
theorem tree_fu (u : W) (hu : inCW I u = false) (s : DS W) (H : GI T s) (hok : TrigOK T s)
    (h1 : T.p u < s.ts) (h2 : s.ts ≤ T.q u) (j : Nat) (w : W) (hw : (kidsOf c s.tr u)[j]? = some w)
    (hnf : ¬ T.q w < s.ts)
    (hbefore : ∀ j' (w' : W), (kidsOf c s.tr u)[j']? = some w' → j' < j → T.q w' < s.ts) :
    T.p w ≤ s.ts := by
  have hs := tree_sorted T u hu s H
  have hwK : w ∈ T.kids u := ((tree_mem T u hu s H w).mp (List.mem_of_getElem? hw)).1
  by_cases hpw : T.p w ≤ s.ts
  · exact hpw
  exfalso
  have hno : ∀ w' ∈ T.kids u, ¬ (T.p w' < s.ts ∧ s.ts ≤ T.q w') := by
    intro w' hw' ⟨a1, a2⟩
    obtain ⟨k, hk⟩ := tree_idx T u hu s H hok w' hw' (by omega)
    rcases Nat.lt_or_ge k j with hkj | hkj
    · have := hbefore k w' hk hkj; omega
    · have := sorted_get_le T.p _ hs j k w w' hw hk hkj; omega
  rcases T.top u s.ts h1 h2 hno with ⟨w0, hw0, hp0⟩ | hq
  · obtain ⟨k, hk⟩ := tree_idx T u hu s H hok w0 hw0 (by omega)
    rcases Nat.lt_or_ge k j with hkj | hkj
    · have := hbefore k w0 hk hkj; have := T.p_lt_q w0; omega
    · have := sorted_get_le T.p _ hs j k w w0 hw hk hkj; omega
  · have := (T.kid_in u w hwK).2; omega

/-- AF: with the whole live list finished, W is at `u`'s exit -/
theorem tree_af (u : W) (hu : inCW I u = false) (s : DS W) (H : GI T s) (hok : TrigOK T s)
    (h1 : T.p u < s.ts) (h2 : s.ts ≤ T.q u)
    (hall : ∀ (j : Nat) (w : W), (kidsOf c s.tr u)[j]? = some w → T.q w < s.ts) : T.q u = s.ts := by
  have hno : ∀ w' ∈ T.kids u, ¬ (T.p w' < s.ts ∧ s.ts ≤ T.q w') := by
    intro w' hw' ⟨a1, a2⟩
    obtain ⟨k, hk⟩ := tree_idx T u hu s H hok w' hw' (by omega)
    have := hall k w' hk; omega
  rcases T.top u s.ts h1 h2 hno with ⟨w0, hw0, hp0⟩ | hq
  · exfalso
    obtain ⟨k, hk⟩ := tree_idx T u hu s H hok w0 hw0 (by omega)
    have := hall k w0 hk; have := T.p_lt_q w0; omega
  · exact hq

/-- frame stability: the child at the cursor keeps its index, and so does the prefix -/
theorem tree_stay (u : W) (hu : inCW I u = false) (s s1 : DS W) (H : GI T s) (H1 : GI T s1) (i : Nat) (v : W)
    (hv : (kidsOf c s.tr u)[i]? = some v) (hpv : T.p v ≤ s.ts) (hpv1 : T.p v < s1.ts) :
    (kidsOf c s1.tr u)[i]? = some v ∧
      ∀ j (w : W), j ≤ i → (kidsOf c s1.tr u)[j]? = some w → (kidsOf c s.tr u)[j]? = some w := by
  have hs1 := tree_sorted T u hu s1 H1
  have hvf : plFilt T s v = true := ((tree_mem T u hu s H v).mp (List.mem_of_getElem? hv)).2
  rw [H.plist u hu] at hv
  have hf : ∀ w ∈ T.kids u, T.p w ≤ T.p v → plFilt T s w = plFilt T s1 w := by
    intro w _ hw
    have e1 : plFilt T s1 w = true := by unfold plFilt; simp [show T.p w < s1.ts by omega]
    rw [e1]
    rcases Nat.lt_or_eq_of_le hw with h | h
    · unfold plFilt; simp [show T.p w < s.ts by omega]
    · rw [T.p_inj _ _ h]; exact hvf
  have hv1 : (kidsOf c s1.tr u)[i]? = some v := by
    rw [H1.plist u hu]
    exact filter_idx_stable T.p _ _ (T.p v) (T.kids u) (T.kids_sorted u) hf i v hv (Nat.le_refl _)
  refine ⟨hv1, fun j w hj hw => ?_⟩
  have hpw := sorted_get_le T.p _ hs1 j i w v hw hv1 hj
  rw [H.plist u hu]
  rw [H1.plist u hu] at hw
  exact filter_idx_stable T.p _ _ (T.p v) (T.kids u) (T.kids_sorted u)
    (fun w hw hp => (hf w hw hp).symm) j w hw hpw

/-- `dCheck` after a `P`-child does nothing (the trigger is a `C`-vertex) -/
theorem dCheck_P (s : DS W) (H : GI T s) (v : W) (hv : inCW I v = false) : dCheck c v s = s := by
  have : s.trig ≠ some v := fun h => by
    have := (H.trig v h).1; rw [hv] at this; exact absurd this (by simp)
  unfold dCheck; simp [this]

/-- step A: a finished element is skipped -/
theorem treeA (u : W) (i : Nat) (s : DS W) (hL : LIT T u i s) (v : W) (hv : (kidsOf c s.tr u)[i]? = some v)
    (hf : T.q v < s.ts) : childOK s false v = false ∧ LIT T u (i + 1) s := by
  obtain ⟨H, hok, hpu, hc4, h1, h2, h4⟩ := hL
  have hpost : s.post v = T.q v := by rw [H.post v, ite_eq_left hf]
  have hc0 := H.ci0c v hf
  have hvc : v ∉ s.vc := fun m => by have := ((H.vc v).mp m).2; have := T.p_lt_q v; omega
  refine ⟨?_, H, hok, hpu, hc4, ?_, h2, fun hc j w hw hj => h4 hc j w hw (by omega)⟩
  · have hd : decide (s.ci0 ≤ s.post v) = false := by rw [hpost]; simp; omega
    simp [childOK, overlap, hd, hvc]
  · intro j w hw hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
    · exact h1 j w hw hj
    · subst hj; rw [hv] at hw; rw [← Option.some.inj hw]; exact Or.inl hf

/-- step B: when frozen, an unfinished element is W-future and skipped -/
theorem treeB (u : W) (i : Nat) (s : DS W) (hL : LIT T u i s) (v : W) (hv : (kidsOf c s.tr u)[i]? = some v)
    (hci : s.ci1 = some T.c1) : childOK s false v = false ∧ LIT T u (i + 1) s := by
  obtain ⟨H, hok, hpu, hc4, h1, h2, h4⟩ := hL
  have hts := H.ci1b hci
  have hpv := h4 hci i v hv (Nat.le_refl _)
  have hpre : s.pre v = T.p v := by
    rw [H.pre v, ite_eq_right (by omega)]; exact (T.late_p v (by omega)).symm
  have hvc : v ∉ s.vc := fun m => by have := C_le_c1 T v ((H.vc v).mp m).1; omega
  refine ⟨?_, H, hok, hpu, hc4, ?_, h2, fun hc j w hw hj => h4 hc j w hw (by omega)⟩
  · have hl : leB (s.pre v) s.ci1 = false := by rw [hci, hpre]; simp [leB]; omega
    simp [childOK, overlap, hl, hvc]
  · intro j w hw hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
    · exact h1 j w hw hj
    · subst hj; rw [hv] at hw; rw [← Option.some.inj hw]
      exact Or.inr ⟨hci, by have := T.p_lt_q v; omega⟩

/-- step C: an unfinished element when not frozen is called, under CS's precondition -/
theorem treeC (u : W) (hu : inCW I u = false) (i : Nat) (s : DS W) (hL : LIT T u i s) (v : W)
    (hv : (kidsOf c s.tr u)[i]? = some v) (hci : s.ci1 = none) (hnf : ¬ T.q v < s.ts) :
    childOK s false v = true ∧ CPre T v s ∧ v ∈ T.kids u ∧ T.p v ≤ s.ts ∧ s.ts ≤ T.c1 := by
  obtain ⟨H, hok, hpu, hc4, h1, h2, h4⟩ := hL
  have hc4' : s.ts ≤ T.q u ∧ s.ts ≤ T.c1 := by
    rcases hc4 with ⟨_, a, b⟩ | ⟨e, _⟩
    · exact ⟨a, b⟩
    · rw [hci] at e; exact absurd e (by simp)
  have hvK : v ∈ T.kids u := ((tree_mem T u hu s H v).mp (List.mem_of_getElem? hv)).1
  have hbefore : ∀ j' (w' : W), (kidsOf c s.tr u)[j']? = some w' → j' < i → T.q w' < s.ts := by
    intro j' w' hw' hj'
    rcases h1 j' w' hw' hj' with h | ⟨e, _⟩
    · exact h
    · rw [hci] at e; exact absurd e (by simp)
  have hpv : T.p v ≤ s.ts := tree_fu T u hu s H hok hpu hc4'.1 i v hv hnf hbefore
  have hkin := T.kid_in u v hvK
  have hc0 := H.ci0b
  refine ⟨?_, ⟨hci, hc4'.2, hok, ?_⟩, hvK, hpv, hc4'.2⟩
  · rcases Nat.lt_or_eq_of_le hpv with hlt | heq
    · have hea := h2 hci v hkin.1 hkin.2 ⟨hlt, by omega⟩
      have hpost : s.post v = I.b v := by rw [H.post v, ite_eq_right hnf]
      have := T.q_le_b v (early_P T v hea)
      have hd : decide (s.ci0 ≤ s.post v) = true := by rw [hpost]; simp; omega
      simp [childOK, overlap, hd, hci, leB]
    · cases hC : inCW I v with
      | true =>
        have hm : v ∈ s.vc := (H.vc v).mpr ⟨hC, by omega⟩
        simp [childOK, hm]
      | false =>
        have hpost : s.post v = I.b v := by rw [H.post v, ite_eq_right hnf]
        have := T.q_le_b v hC
        have := T.p_lt_q v
        have hd : decide (s.ci0 ≤ s.post v) = true := by rw [hpost]; simp; omega
        simp [childOK, overlap, hd, hci, leB]
  · rcases Nat.lt_or_eq_of_le hpv with hlt | heq
    · right
      have hea := h2 hci v hkin.1 hkin.2 ⟨hlt, by omega⟩
      exact ⟨early_P T v hea, hea, by omega, fun w hw1 hw2 hw3 => h2 hci w (by omega) (by omega) hw3⟩
    · left
      refine ⟨heq, fun hC => ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [T.par_of_kid u v hvK]
        exact H.inv.1.pred u v (List.mem_of_getElem? hv)
      · intro t ht htv
        have h1' := H.trigMin t ht htv v ((H.vc v).mpr ⟨hC, by omega⟩)
        have h2' := ((H.vc t).mp htv).2
        exact T.p_inj _ _ (by omega)
      · intro hpar
        exact (next_pending T s H hok v hC hpar heq).1
      · intro hpar
        rw [T.par_of_kid u v hvK, hu] at hpar; exact absurd hpar (by simp)

/-- after a call that froze the window (`q v > c1`) -/
theorem tree_after_frozen (u : W) (hu : inCW I u = false) (i : Nat) (s s1 : DS W) (hL : LIT T u i s) (v : W)
    (hv : (kidsOf c s.tr u)[i]? = some v) (hvK : v ∈ T.kids u) (hpv : T.p v ≤ s.ts) (hts : s.ts ≤ T.c1)
    (H1 : GI T s1) (hok1 : TrigOK T s1) (hts1 : s1.ts = T.c1 + 1) (hci1 : s1.ci1 = some T.c1)
    (hq : T.c1 < T.q v) : LIT T u (i + 1) s1 := by
  obtain ⟨H, hok, hpu, hc4, h1, h2, h4⟩ := hL
  have hkin := T.kid_in u v hvK
  have st := tree_stay T u hu s s1 H H1 i v hv hpv (by omega)
  have hs1 := tree_sorted T u hu s1 H1
  refine ⟨H1, hok1, by omega, Or.inr ⟨hci1, by omega⟩, ?_, fun e => by rw [hci1] at e; exact absurd e (by simp), ?_⟩
  · intro j w hw hj
    have hw0 := st.2 j w (by omega) hw
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
    · rcases h1 j w hw0 hj with h | ⟨_, h⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨hci1, h⟩
    · subst hj; rw [hv] at hw0; rw [← Option.some.inj hw0]; exact Or.inr ⟨hci1, hq⟩
  · intro _ j w hw hj
    have hlt := sorted_get_lt T.p _ hs1 i j v w st.1 hw (by omega)
    have hwK : w ∈ T.kids u := ((tree_mem T u hu s1 H1 w).mp (List.mem_of_getElem? hw)).1
    have := T.sib u v w hvK hwK hlt
    omega

/-- after a call that returned at `q v + 1`, and its `dCheck` -/
theorem tree_after (u : W) (hu : inCW I u = false) (i : Nat) (s s2 : DS W) (hL : LIT T u i s) (v : W)
    (hv : (kidsOf c s.tr u)[i]? = some v) (hvK : v ∈ T.kids u) (hpv : T.p v ≤ s.ts) (hci : s.ci1 = none)
    (hnf : ¬ T.q v < s.ts)
    (H2 : GI T s2) (hok2 : TrigOK T s2) (hts2 : s2.ts = T.q v + 1)
    (hc2 : (s2.ci1 = none ∧ s2.ts ≤ T.c1) ∨ (s2.ci1 = some T.c1 ∧ T.q v = T.c1)) :
    LIT T u (i + 1) s2 := by
  obtain ⟨H, hok, hpu, hc4, h1, h2, h4⟩ := hL
  have hkin := T.kid_in u v hvK
  have st := tree_stay T u hu s s2 H H2 i v hv hpv (by have := T.p_lt_q v; omega)
  have hs2 := tree_sorted T u hu s2 H2
  refine ⟨H2, hok2, by omega, ?_, ?_, ?_, ?_⟩
  · rcases hc2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, by omega, b⟩
    · exact Or.inr ⟨a, by omega⟩
  · intro j w hw hj
    have hw0 := st.2 j w (by omega) hw
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
    · rcases h1 j w hw0 hj with h | ⟨e, _⟩
      · exact Or.inl (by omega)
      · rw [hci] at e; exact absurd e (by simp)
    · subst hj; rw [hv] at hw0; rw [← Option.some.inj hw0]; exact Or.inl (by omega)
  · intro _ w hw1 hw2 ha
    rw [hts2] at ha
    exact (T.no_act_after u v w hvK hw1 hw2 ha).elim
  · intro _ j w hw hj
    have hlt := sorted_get_lt T.p _ hs2 i j v w st.1 hw (by omega)
    have hwK : w ∈ T.kids u := ((tree_mem T u hu s2 H2 w).mp (List.mem_of_getElem? hw)).1
    have := T.sib u v w hvK hwK hlt
    omega

/-- the loop start of a fresh `P`-entry -/
theorem tree_start_P (s : DS W) (H : GI T s) (hok : TrigOK T s) (u : W) (hu : inCW I u = false)
    (hp : T.p u = s.ts) (hci : s.ci1 = none) (hc1 : s.ts ≤ T.c1) : LIT T u 0 (stampIn u s) := by
  have hpc : T.p u < T.c1 := by
    obtain ⟨z, _, hzq⟩ := T.c1_att
    have := T.p_ne_q u z
    omega
  have hq := T.p_lt_q u
  refine ⟨GI_stampP T s H u hu hp hc1, ?_, ?_, ?_, fun j w _ hj => absurd hj (Nat.not_lt_zero _), ?_,
    fun e => by change s.ci1 = some T.c1 at e; rw [hci] at e; exact absurd e (by simp)⟩
  · intro _ hne
    exact hok (hp ▸ T.BB_entryP u hu) hne
  · show T.p u < s.ts + 1; omega
  · exact Or.inl ⟨hci, by show s.ts + 1 ≤ T.q u; omega, by show s.ts + 1 ≤ T.c1; omega⟩
  · intro _ w hw1 _ ha
    have := ha.1
    change T.p w < s.ts + 1 at this
    omega

/-- the loop start of a resume entry -/
theorem tree_start_resume (s : DS W) (H : GI T s) (hok : TrigOK T s) (u : W) (hu : inCW I u = false)
    (hpu : T.p u < I.a c.y) (hq : s.ts ≤ T.q u) (hci : s.ci1 = none) (hc1 : s.ts ≤ T.c1)
    (hdesc : ∀ w, T.p u ≤ T.p w → T.q w ≤ T.q u → T.act s.ts w → T.p w < I.a c.y) :
    LIT T u 0 { s with vis := u :: s.vis } := by
  have := H.ts0
  exact ⟨GI_resume T s H u hu, hok, by show T.p u < s.ts; omega, Or.inl ⟨hci, hq, hc1⟩,
    fun j w _ hj => absurd hj (Nat.not_lt_zero _),
    fun _ w hw1 hw2 ha => hdesc w (by omega) (by omega) ha,
    fun e => by change s.ci1 = some T.c1 at e; rw [hci] at e; exact absurd e (by simp)⟩

/-- the entry of a fresh `P`-vertex is stamped -/
theorem dEnter_freshP (s : DS W) (H : GI T s) (u : W) (hu : inCW I u = false) (hp : T.p u = s.ts) :
    dEnter c u s = (false, stampIn u s) := by
  have hvc : u ∉ s.vc := fun m => by rw [((H.vc u).mp m).1] at hu; exact absurd hu (by simp)
  have hpre : s.pre u = I.a u := by rw [H.pre u, ite_eq_right (by omega)]
  have := T.p_le_a u hu
  have := H.ci0b
  exact dEnter_P c u s (by omega) hvc

/-- the entry of a resume vertex is not stamped -/
theorem dEnter_res (s : DS W) (H : GI T s) (u : W) (hu : inCW I u = false) (hpu : T.p u < I.a c.y) :
    dEnter c u s = (false, { s with vis := u :: s.vis }) := by
  have hvc : u ∉ s.vc := fun m => by rw [((H.vc u).mp m).1] at hu; exact absurd hu (by simp)
  have := H.ts0
  have := H.ci0a
  have hpre : s.pre u = T.p u := by rw [H.pre u, ite_eq_left (by omega)]
  exact dEnter_resume c u s (by omega) hvc

end

end LNF.Reducible.DfsDel
