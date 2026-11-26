module

public import LNF.Reducible.DfsDeletionWalkShape
import LNF.Reducible.DfsDeletionWalkSep
public import LNF.Reducible.DfsDeletionRTT

public section

/-! Times of the oracle walk against the old times (W1, W3, W4 of `DFS_DELETION_PROOF.md`): the early events
    come first at their old times, every other event is at or after `c0 = a y`, a `P`-event only moves
    earlier, events after the last `C`-exit `c1` keep their old time, and `P`-events keep their relative
    order. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem idxOf_app_out {α : Type _} [DecidableEq α] (R : List α) (x : α) :
    ∀ (P : List α), x ∉ P → (P ++ R).idxOf x = P.length + R.idxOf x := by
  intro P
  induction P with
  | nil => intro _; simp
  | cons a P ih =>
    intro hx
    have hax : a ≠ x := fun e => hx (e ▸ List.mem_cons_self)
    have hx' : x ∉ P := fun h => hx (List.mem_cons_of_mem _ h)
    rw [List.cons_append]
    simp [List.idxOf_cons, hax, ih hx']
    try omega

theorem idx_ge_drop {α : Type _} [DecidableEq α] (l : List α) (hnd : l.Nodup) (k : Nat) (x : α)
    (hx : x ∈ l.drop k) : k ≤ l.idxOf x := by
  have hs := List.take_append_drop k l
  have hnt : x ∉ l.take k := by
    intro m
    rw [← hs] at hnd
    exact (List.nodup_append.mp hnd).2.2 x m x hx rfl
  have hk : k < l.length := by
    have := List.length_pos_of_mem hx
    rw [List.length_drop] at this; omega
  rw [← hs, idxOf_app_out _ x _ hnt, List.length_take]
  omega

theorem idx_filter_mono {α : Type _} [DecidableEq α] (p : α → Bool) (l : List α) (e1 e2 : α) (h1 : e1 ∈ l)
    (hp1 : p e1 = true) (hp2 : p e2 = true) (h2 : e2 ∈ l) (hlt : l.idxOf e1 < l.idxOf e2) :
    (l.filter p).idxOf e1 < (l.filter p).idxOf e2 := by
  rw [idxOf_filter p e1 hp1 l h1, idxOf_filter p e2 hp2 l h2]
  have hsub : (l.take (l.idxOf e1 + 1)).Sublist (l.take (l.idxOf e2)) := by
    have : l.take (l.idxOf e1 + 1) = (l.take (l.idxOf e2)).take (l.idxOf e1 + 1) := by
      rw [List.take_take]; congr 1; omega
    rw [this]; exact List.take_sublist _ _
  have hle : (l.take (l.idxOf e1 + 1)).countP p ≤ (l.take (l.idxOf e2)).countP p := hsub.countP_le
  have hs : l.take (l.idxOf e1 + 1) = l.take (l.idxOf e1) ++ [e1] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h1), List.getElem_idxOf]; rfl
  rw [hs, List.countP_append] at hle
  simp [hp1] at hle
  omega

theorem idx_filter_rev {α : Type _} [DecidableEq α] (p : α → Bool) (l : List α) (e1 e2 : α) (h1 : e1 ∈ l)
    (hp1 : p e1 = true) (hp2 : p e2 = true) (h2 : e2 ∈ l)
    (hlt : (l.filter p).idxOf e1 < (l.filter p).idxOf e2) : l.idxOf e1 < l.idxOf e2 := by
  rcases Nat.lt_trichotomy (l.idxOf e1) (l.idxOf e2) with h | h | h
  · exact h
  · have := idxOf_inj_mem2 l e1 e2 h1 h2 h; subst this; omega
  · have := idx_filter_mono p l e2 e1 h2 hp2 hp1 h1 h; omega

@[expose] def lmax : List Nat → Nat
  | [] => 0
  | x :: l => max x (lmax l)

theorem le_lmax : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ lmax l := by
  intro l
  induction l with
  | nil => intro x h; simp at h
  | cons y l ih =>
    intro x h
    simp only [lmax]
    rcases List.mem_cons.mp h with e | e
    · omega
    · have := ih x e; omega

theorem lmax_mem : ∀ (l : List Nat), l ≠ [] → lmax l ∈ l := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons y l ih =>
    intro _
    simp only [lmax]
    by_cases hl : l = []
    · subst hl; simp [lmax]
    · have := ih hl
      by_cases hm : y ≤ lmax l
      · rw [Nat.max_eq_right hm]; exact List.mem_cons_of_mem _ this
      · rw [Nat.max_eq_left (by omega)]; exact List.mem_cons_self

theorem early_iff (c : Cfg W) (I : WIn W) (e : W × Bool) :
    earlyEv c I e = true ↔ inCW I e.1 = false ∧ timeOf I.a I.b e < I.a c.y := by
  unfold earlyEv; simp

/-- the last `C`-exit of the walk -/
@[expose] def wc1 (c : Cfg W) (I : WIn W) (n nb : Nat) : Nat := lmax (I.cl.map (fun z => wTime c I (n + 1) nb (z, true)))

section
variable (c : Cfg W) (I : WIn W) (H : WHyp c I) (hd : Dense c I.a I.b) (n nb : Nat)
  (hN : I.b c.root - I.a c.root < n + 1) (hnb : I.cl.length ≤ nb)

include H in
theorem oldTime_inj (e1 e2 : W × Bool) (h : timeOf I.a I.b e1 = timeOf I.a I.b e2) : e1 = e2 := by
  obtain ⟨v, bv⟩ := e1
  obtain ⟨w, bw⟩ := e2
  cases bv <;> cases bw <;> simp only [timeOf, Bool.false_eq_true, ite_false, ite_true] at h
  · rw [H.old.ainj v w h]
  · exact absurd h (H.abne v w)
  · exact absurd h.symm (H.abne w v)
  · rw [H.old.binj v w h]

include H hd hN in
/-- every event is in the old tour -/
theorem ev_otour (e : W × Bool) : e ∈ otour c I.T0 (n + 1) c.root := by
  have ht := otour_times c I.T0 I.a I.b H.old hd (n + 1) c.root hN
  have hr := H.old.rootAll e.1
  have hab := H.old.ab e.1
  have hm : timeOf I.a I.b e ∈ (otour c I.T0 (n + 1) c.root).map (timeOf I.a I.b) := by
    rw [ht, List.mem_range'_1]
    unfold timeOf; split <;> omega
  obtain ⟨e', he', hte⟩ := List.mem_map.mp hm
  rw [oldTime_inj c I H e' e hte] at he'
  exact he'

/-- the walk tree's tour has no repeated event -/
theorem walkTree_nodup (H : WHyp c I) (hd : Dense c I.a I.b) (hN : I.b c.root - I.a c.root < n + 1) :
    (walkTree c I (n + 1) nb).euler.Nodup := by
  rw [walkTree_euler]; exact walkEv_nodup c I H hd (n + 1) nb hN (root_notC c I H)

/-- every vertex labels a subtree of the walk tree -/
theorem walkTree_span (H : WHyp c I) (hd : Dense c I.a I.b) (hN : I.b c.root - I.a c.root < n + 1)
    (hnb : I.cl.length ≤ nb) (v : W) : ∃ s, RT.Sub s (walkTree c I (n + 1) nb) ∧ s.lab = v := by
  have hm := walk_spans c I H hd (n + 1) nb hN hnb v
  rw [← walkTree_euler] at hm
  exact RT.sub_of_mem _ _ (Nat.le_refl _) v hm

include H hd hN hnb in
/-- every event is in the walk -/
theorem ev_walk (e : W × Bool) : e ∈ walkEv c I (n + 1) nb := by
  obtain ⟨v, b⟩ := e
  have hm := walk_spans c I H hd (n + 1) nb hN hnb v
  cases b with
  | false => exact hm
  | true =>
    rw [← walkTree_euler] at hm ⊢
    obtain ⟨s, hs, hl⟩ := RT.sub_of_mem _ _ (Nat.le_refl _) v hm
    obtain ⟨A, B, hAB⟩ := RT.sub_infix hs
    rw [hAB, RT.euler_eq s, hl]; simp

theorem tp_wt (v : W) : (walkTree c I (n + 1) nb).tp (I.a c.root) v = wTime c I (n + 1) nb (v, false) := by
  unfold RT.tp RT.pos wTime; rw [walkTree_euler]

theorem tq_wt (v : W) : (walkTree c I (n + 1) nb).tq (I.a c.root) v = wTime c I (n + 1) nb (v, true) := by
  unfold RT.tq RT.pos wTime; rw [walkTree_euler]

include H hd hN hnb in
theorem wt_in_lt_out (v : W) : wTime c I (n + 1) nb (v, false) < wTime c I (n + 1) nb (v, true) := by
  rw [← tp_wt, ← tq_wt]
  exact RT.tp_lt _ _ (walkTree_nodup c I n nb H hd hN) (walkTree_span c I n nb H hd hN hnb) v

include H hd hN hnb in
theorem walk_perm : (walkEv c I (n + 1) nb).Perm (otour c I.T0 (n + 1) c.root) :=
  (List.perm_ext_iff_of_nodup (walkEv_nodup c I H hd (n + 1) nb hN (root_notC c I H))
    (otour_nodup c I.T0 I.a I.b H.old hd (n + 1) c.root hN)).mpr
    (fun e => ⟨fun _ => ev_otour c I H hd n hN e, fun _ => ev_walk c I H hd n nb hN hnb e⟩)

include H hd hN hnb in
/-- the walk has `2k = b y - a y + 1` `C`-events -/
theorem cnt_total : (walkEv c I (n + 1) nb).countP (fun e => inCW I e.1) = I.b c.y - I.a c.y + 1 := by
  rw [(walk_perm c I H hd n nb hN hnb).countP_eq]
  have ht := otour_times c I.T0 I.a I.b H.old hd (n + 1) c.root hN
  have e1 : (otour c I.T0 (n + 1) c.root).countP (fun e => inCW I e.1) =
      ((otour c I.T0 (n + 1) c.root).map (timeOf I.a I.b)).countP
        (fun t => decide (I.a c.y ≤ t ∧ t ≤ I.b c.y)) := by
    rw [List.countP_map]
    apply List.countP_congr
    intro x _
    simpa using isC_iff_time c I H x
  rw [e1, ht]
  have hr := H.old.rootAll c.y
  have hy := H.old.ab c.y
  exact countP_rng_cover _ _ _ _ hr.1 (Nat.le_of_lt hy) (by omega)

include H hd hN hnb in
/-- W1: an early event is at its old time -/
theorem early_wt (e : W × Bool) (he : earlyEv c I e = true) : wTime c I (n + 1) nb e = timeOf I.a I.b e := by
  obtain ⟨A, B, hAB, hA, hB⟩ := walkW_sep c I H nb (n + 1) c.root [] (root_notC c I H)
  have hAB' : walkEv c I (n + 1) nb = A ++ B := hAB
  obtain ⟨hP, hlt⟩ := (early_iff c I e).mp he
  have hTI := walk_TI c I H hd (n + 1) nb hN (root_notC c I H) e (ev_otour c I H hd n hN e) hP
  rw [ite_eq_left hlt] at hTI
  have hmem := ev_walk c I H hd n nb hN hnb e
  have heA : e ∈ A := by
    rw [hAB'] at hmem
    rcases List.mem_append.mp hmem with h | h
    · exact h
    · have := hB e h; rw [he] at this; cases this
  have h0 : ((walkEv c I (n + 1) nb).take ((walkEv c I (n + 1) nb).idxOf e)).countP
      (fun e' => inCW I e'.1) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    rw [hAB', idxOf_app_mem B e A heA,
      List.take_append_of_le_length (Nat.le_of_lt (List.idxOf_lt_length_of_mem heA))] at hx
    have := ((early_iff c I x).mp (hA x (List.mem_of_mem_take hx))).1
    rw [this]; simp
  rw [h0] at hTI
  omega

include H hd in
theorem pre_c0 : ∃ f, earlyEv c I f = true ∧ timeOf I.a I.b f + 1 = I.a c.y := by
  have hr := H.old.rootAll c.y
  have hne : I.a c.root ≠ I.a c.y := fun h => H.y_root (H.old.ainj _ _ h).symm
  have hy := H.old.ab c.y
  have hr2 := H.old.rootAll c.y
  obtain ⟨v, hv⟩ := hd (I.a c.y - 1) (by omega) (by omega)
  have mk : ∀ f : W × Bool, timeOf I.a I.b f = I.a c.y - 1 →
      ∃ f, earlyEv c I f = true ∧ timeOf I.a I.b f + 1 = I.a c.y := by
    intro f hf
    refine ⟨f, (early_iff c I f).mpr ⟨?_, by omega⟩, by omega⟩
    cases h : inCW I f.1 with
    | false => rfl
    | true => have := (isC_iff_time c I H f).mp h; omega
  rcases hv with h | h
  · exact mk (v, false) (by simp [timeOf, h])
  · exact mk (v, true) (by simp [timeOf, h])

include H hd hN hnb in
/-- W1: every non-early event is at or after `c0` -/
theorem late_ge (e : W × Bool) (he : earlyEv c I e = false) : I.a c.y ≤ wTime c I (n + 1) nb e := by
  obtain ⟨A, B, hAB, hA, hB⟩ := walkW_sep c I H nb (n + 1) c.root [] (root_notC c I H)
  have hAB' : walkEv c I (n + 1) nb = A ++ B := hAB
  obtain ⟨f, hf, hft⟩ := pre_c0 c I H hd
  have hfw := early_wt c I H hd n nb hN hnb f hf
  have hfA : f ∈ A := by
    have hmem := ev_walk c I H hd n nb hN hnb f
    rw [hAB'] at hmem
    rcases List.mem_append.mp hmem with h | h
    · exact h
    · have := hB f h; rw [hf] at this; cases this
  have heA : e ∉ A := fun h => by have := hA e h; rw [he] at this; cases this
  have i1 : (walkEv c I (n + 1) nb).idxOf f < A.length := by
    rw [hAB', idxOf_app_mem B f A hfA]; exact List.idxOf_lt_length_of_mem hfA
  have i2 : A.length ≤ (walkEv c I (n + 1) nb).idxOf e := by
    rw [hAB', idxOf_app_out B e A heA]; omega
  unfold wTime at hfw ⊢; omega

include H hd hN hnb in
/-- W1 read backwards: an event before `c0` is early, at its old time -/
theorem wt_early (e : W × Bool) (h : wTime c I (n + 1) nb e < I.a c.y) :
    earlyEv c I e = true ∧ wTime c I (n + 1) nb e = timeOf I.a I.b e := by
  cases he : earlyEv c I e with
  | false => have := late_ge c I H hd n nb hN hnb e he; omega
  | true => exact ⟨rfl, early_wt c I H hd n nb hN hnb e he⟩

include H hd hN hnb in
/-- W3: a `P`-event never moves later -/
theorem wt_le (e : W × Bool) (hP : inCW I e.1 = false) : wTime c I (n + 1) nb e ≤ timeOf I.a I.b e := by
  by_cases hlt : timeOf I.a I.b e < I.a c.y
  · exact Nat.le_of_eq (early_wt c I H hd n nb hN hnb e ((early_iff c I e).mpr ⟨hP, hlt⟩))
  · have hTI := walk_TI c I H hd (n + 1) nb hN (root_notC c I H) e (ev_otour c I H hd n hN e) hP
    rw [ite_eq_right hlt] at hTI
    have hle : ((walkEv c I (n + 1) nb).take ((walkEv c I (n + 1) nb).idxOf e)).countP (fun e' => inCW I e'.1) ≤
        (walkEv c I (n + 1) nb).countP (fun e' => inCW I e'.1) := (List.take_sublist _ _).countP_le
    rw [cnt_total c I H hd n nb hN hnb] at hle
    omega

include H hd hN hnb in
/-- W4.1: `C`-events end by `c1` -/
theorem wC_le_c1 (e : W × Bool) (hC : inCW I e.1 = true) : wTime c I (n + 1) nb e ≤ wc1 c I n nb := by
  obtain ⟨z, b⟩ := e
  have hz : wTime c I (n + 1) nb (z, true) ≤ wc1 c I n nb :=
    le_lmax _ _ (List.mem_map.mpr ⟨z, (inCW_iff2 I z).mp hC, rfl⟩)
  cases b with
  | true => exact hz
  | false => have := wt_in_lt_out c I H hd n nb hN hnb z; omega

include H in
theorem c1_att : ∃ z, inCW I z = true ∧ wTime c I (n + 1) nb (z, true) = wc1 c I n nb := by
  have hy : c.y ∈ I.cl := (H.cl_iff c.y).mpr ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hne : I.cl.map (fun z => wTime c I (n + 1) nb (z, true)) ≠ [] := by
    intro h; rw [List.map_eq_nil_iff] at h; rw [h] at hy; simp at hy
  obtain ⟨z, hz, he⟩ := List.mem_map.mp (lmax_mem _ hne)
  exact ⟨z, (inCW_iff2 I z).mpr hz, he⟩

include H hd hN hnb in
/-- W4.2: an event after `c1` is at its old time -/
theorem late_eq (e : W × Bool) (h : wc1 c I n nb < wTime c I (n + 1) nb e) :
    wTime c I (n + 1) nb e = timeOf I.a I.b e := by
  have hP : inCW I e.1 = false := by
    cases hC : inCW I e.1 with
    | false => rfl
    | true => have := wC_le_c1 c I H hd n nb hN hnb e hC; omega
  by_cases hlt : timeOf I.a I.b e < I.a c.y
  · exact early_wt c I H hd n nb hN hnb e ((early_iff c I e).mpr ⟨hP, hlt⟩)
  · have hTI := walk_TI c I H hd (n + 1) nb hN (root_notC c I H) e (ev_otour c I H hd n hN e) hP
    rw [ite_eq_right hlt] at hTI
    have hnd := walkEv_nodup c I H hd (n + 1) nb hN (root_notC c I H)
    have hd0 : ((walkEv c I (n + 1) nb).drop ((walkEv c I (n + 1) nb).idxOf e)).countP
        (fun e' => inCW I e'.1) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx hxC
      have hxi := idx_ge_drop _ hnd _ x hx
      have := wC_le_c1 c I H hd n nb hN hnb x hxC
      unfold wTime at h this; omega
    have h2 : (walkEv c I (n + 1) nb).countP (fun e' => inCW I e'.1) =
        ((walkEv c I (n + 1) nb).take ((walkEv c I (n + 1) nb).idxOf e)).countP (fun e' => inCW I e'.1) +
        ((walkEv c I (n + 1) nb).drop ((walkEv c I (n + 1) nb).idxOf e)).countP (fun e' => inCW I e'.1) := by
      rw [← List.countP_append, List.take_append_drop]
    rw [cnt_total c I H hd n nb hN hnb] at h2
    omega

include H hd hN hnb in
/-- W2.3: `P`-events keep their relative order -/
theorem walk_order (e1 e2 : W × Bool) (h1 : inCW I e1.1 = false) (h2 : inCW I e2.1 = false)
    (hlt : wTime c I (n + 1) nb e1 < wTime c I (n + 1) nb e2) : timeOf I.a I.b e1 < timeOf I.a I.b e2 := by
  have hF := walk_filter_eq c I H (n + 1) nb (root_notC c I H)
  have p1 : notCEv I e1 = true := by simp [notCEv, h1]
  have p2 : notCEv I e2 = true := by simp [notCEv, h2]
  have o1 := ev_otour c I H hd n hN e1
  have o2 := ev_otour c I H hd n hN e2
  have i1 := idx_filter_mono (notCEv I) _ e1 e2 (ev_walk c I H hd n nb hN hnb e1) p1 p2
    (ev_walk c I H hd n nb hN hnb e2) (by unfold wTime at hlt; omega)
  rw [hF] at i1
  have i2 := idx_filter_rev (notCEv I) _ e1 e2 o1 p1 p2 o2 i1
  have t1 := otour_get c I.T0 I.a I.b H.old hd (n + 1) c.root hN _ e1
    (by rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem o1), List.getElem_idxOf])
  have t2 := otour_get c I.T0 I.a I.b H.old hd (n + 1) c.root hN _ e2
    (by rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem o2), List.getElem_idxOf])
  omega

end

end LNF.Reducible.DfsDel
