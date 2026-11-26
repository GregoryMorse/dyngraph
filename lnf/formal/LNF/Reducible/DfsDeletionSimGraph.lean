module

public import LNF.Reducible.DfsDeletionSimTree

public section

/-! Frame ends and graph frames (`DFS_DELETION_PROOF.md` 5.4, 5.5, 5.7).
    * `tree_exit`: a tree frame's exit, stamped (`q u = ts` by AF) or frozen;
    * `dCheck_freeze`: the last block root returned with `vc = {}`, so `c1 = q v` and `ci1 := c1`;
    * graph frames: the pull of a fresh `C`-kid keeps GI and meets CS's precondition; skips; the loop start
      and the exit at `q u = gp u |succ u|`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W] {c : Cfg W} {I : WIn W}

/-- erasing an element the filter rejects does not change the filter -/
theorem filter_erase_false {α : Type _} [DecidableEq α] (f : α → Bool) (a : α) (hf : f a = false) :
    ∀ l : List α, (l.erase a).filter f = l.filter f := by
  intro l
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases e : b = a
    · subst e; simp [hf]
    · rw [List.erase_cons_tail (by simpa using e)]
      by_cases hb : f b = true <;> simp [hb, ih]

/-- in a `p`-sorted list, the elements up to `v` are those before `v`, then `v` -/
theorem filter_le_last {α : Type _} (p : α → Nat) (v : α) :
    ∀ K : List α, K.Pairwise (fun x z => p x < p z) → v ∈ K →
      K.filter (fun w => decide (p w ≤ p v)) = K.filter (fun w => decide (p w < p v)) ++ [v] := by
  intro K
  induction K with
  | nil => intro _ h; simp at h
  | cons a K ih =>
    intro hs hv
    rw [List.pairwise_cons] at hs
    by_cases e : a = v
    · subst e
      have h1 : K.filter (fun w => decide (p w ≤ p a)) = [] :=
        List.filter_eq_nil_iff.mpr (fun w hw => by have := hs.1 w hw; simp; omega)
      have h2 : K.filter (fun w => decide (p w < p a)) = [] :=
        List.filter_eq_nil_iff.mpr (fun w hw => by have := hs.1 w hw; simp; omega)
      simp [h1, h2]
    · have hvK : v ∈ K := by
        rcases List.mem_cons.mp hv with h | h
        · exact absurd h.symm e
        · exact h
      have hav := hs.1 v hvK
      rw [List.filter_cons, List.filter_cons, ih hs.2 hvK]
      simp [show p a ≤ p v by omega, hav]

namespace Tgt
variable (T : Tgt c I)

/-- the exit time of a `P`-vertex is between blocks -/
theorem BB_exitP (u : W) (hu : inCW I u = false) : T.BB (T.q u) := by
  intro z hz ⟨a1, a2⟩
  rcases T.lam z u with h | h | h | h
  · have := T.C_sub z u hz h.1 h.2; rw [hu] at this; exact absurd this (by simp)
  · have e : T.q z = T.q u := by omega
    have := T.q_inj _ _ e; rw [this, hu] at hz; exact absurd hz (by simp)
  · have := T.p_lt_q u; omega
  · omega

/-- inside a block (a `C`-parent open), the time is not between blocks -/
theorem not_BB_kid (z v : W) (hz : inCW I z = true) (hv : v ∈ T.kids z) (t : Nat) (h1 : T.p v ≤ t)
    (h2 : t ≤ T.q v + 1) : ¬ T.BB t := by
  intro hb
  have := T.kid_in z v hv
  have := T.p_lt_q v
  exact hb z hz ⟨by omega, by omega⟩

end Tgt

section
variable (T : Tgt c I)

/-- a tree frame's exit -/
theorem tree_exit (u : W) (hu : inCW I u = false) (i : Nat) (s : DS W) (hL : LIT T u i s)
    (hend : (kidsOf c s.tr u)[i]? = none) :
    GI T (dExit u s) ∧ TrigOK T (dExit u s) ∧ (dExit u s).trig = s.trig ∧ (dExit u s).r = s.r ∧
    (T.q u ≤ T.c1 → (dExit u s).ts = T.q u + 1 ∧ (dExit u s).ci1 = none) ∧
    (T.c1 < T.q u → (dExit u s).ts = T.c1 + 1 ∧ (dExit u s).ci1 = some T.c1) := by
  obtain ⟨H, hok, hpu, hc4, h1, _, _⟩ := hL
  have hlen := List.getElem?_eq_none_iff.mp hend
  rcases hc4 with ⟨hci, hq, hc1⟩ | ⟨hci, hq⟩
  · have hall : ∀ (j : Nat) (w : W), (kidsOf c s.tr u)[j]? = some w → T.q w < s.ts := by
      intro j w hw
      rcases Nat.lt_or_ge j i with hj | hj
      · rcases h1 j w hw hj with h | ⟨e, _⟩
        · exact h
        · rw [hci] at e; exact absurd e (by simp)
      · rw [List.getElem?_eq_none_iff.mpr (by omega)] at hw; exact absurd hw (by simp)
    have hqu := tree_af T u hu s H hok hpu hq hall
    rw [dExit_none u s hci]
    refine ⟨GI_stampOut T s H u hqu hc1 hci, ?_, rfl, rfl, fun _ => ⟨by show s.ts + 1 = T.q u + 1; omega, hci⟩,
      fun h => by omega⟩
    intro _ hne
    exact hok (hqu ▸ T.BB_exitP u hu) hne
  · have hts := H.ci1b hci
    rw [dExit_frozen T s H u hci hq]
    refine ⟨GI_done T s H u, ?_, rfl, rfl, fun h => by omega, fun _ => ⟨hts, hci⟩⟩
    intro _ hne
    exfalso
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
    have h := (H.vc z).mp hz
    have := C_le_c1 T z h.1
    omega

/-- `dCheck` after the last block root, with `vc = {}`: the window closes at `c1 = q v` -/
theorem dCheck_freeze (s : DS W) (H : GI T s) (v : W) (hv : inCW I v = true) (hpv : inCW I (T.par v) = false)
    (hts : s.ts = T.q v + 1) (ht : s.trig = some v) (hvc : s.vc = []) :
    let s2 := dCheck c v s
    GI T s2 ∧ TrigOK T s2 ∧ s2.ts = s.ts ∧ s2.ci1 = some T.c1 ∧ T.q v = T.c1 ∧ s2.trig = s.trig ∧ s2.r = s.r := by
  have hvr := T.C_ne_root v hv
  -- every `C`-vertex is entered, and none is open after the block of `v`, so `c1 = q v`
  have hc1 : T.q v = T.c1 := by
    obtain ⟨z, hz, hzq⟩ := T.c1_att
    have hzp : T.p z < s.ts := by
      by_cases h : s.ts ≤ T.p z
      · have : z ∈ s.vc := (H.vc z).mpr ⟨hz, h⟩
        rw [hvc] at this; exact absurd this (by simp)
      · omega
    have hbb : T.BB (T.q v + 1) := by
      intro z' hz' ⟨a1, a2⟩
      have hne := T.p_ne_q z' v
      rcases T.lam z' v with h | h | h | h
      · have hzv : z' ≠ v := fun e => by rw [e] at a2; omega
        obtain ⟨b1, b2⟩ := T.strict_of_le z' v h hzv
        have := T.anc_par z' v hvr b1 b2
        have := T.C_sub z' (T.par v) hz' this.1 this.2
        rw [hpv] at this; exact absurd this (by simp)
      · omega
      · have := T.p_lt_q v; omega
      · omega
    have hzq' : T.q z ≤ T.q v := by
      by_cases h : T.q z ≤ T.q v
      · exact h
      · exact absurd ⟨by omega, by omega⟩ (hbb z hz)
    have := (T.C_win v hv).2
    omega
  have e : dCheck c v s = { s with ci1 := some (s.ts - 1) } := by
    unfold dCheck; simp [ht, hvc]
  have hts' : s.ts - 1 = T.c1 := by omega
  rw [e, hts']
  refine ⟨?_, fun _ hne => absurd hvc hne, rfl, rfl, hc1, rfl, rfl⟩
  exact ⟨H.pre, H.post, H.revP, H.revQ, H.revA, H.revB, H.vc, H.visC, H.ppar, H.predC, H.plist, H.cpar,
    H.clist, H.cstale, H.inv, H.ts0, H.tsle, H.ci0a, H.ci0b, H.ci0c, Or.inr rfl,
    fun h => by change s.ts ≤ T.c1 at h; omega, fun _ => by change s.ts = T.c1 + 1; omega,
    H.trig, H.trigMin, H.trigLast, H.pendPred, H.pr⟩

/-- the pull of a fresh `C`-kid `v` by the graph frame of `u` -/
theorem pullD_eq (u v q : W) (s : DS W) (hq : s.tr.pred v = some q) :
    pullD c u v s = { s with tr := addEdge c (removeEdge c s.tr q v) u v } := by
  unfold pullD; rw [hq]

theorem GI_pull (s : DS W) (H : GI T s) (u v : W) (hu : inCW I u = true) (hv : inCW I v = true)
    (hvc : v ∈ s.vc) (htg : ∀ t, s.trig = some t → t ∉ s.vc) : GI T (pullD c u v s) := by
  have hvr := T.C_ne_root v hv
  have hur := T.C_ne_root u hu
  obtain ⟨q, hq⟩ := H.inv.1.tot v hvr
  rw [pullD_eq u v q s hq]
  have hpv : s.ts ≤ T.p v := ((H.vc v).mp hvc).2
  -- `v` is in no `P`-list
  have hvf : plFilt T s v = false := by
    unfold plFilt
    have : s.trig ≠ some v := fun e => htg v e hvc
    simp [hv, this, show ¬ T.p v < s.ts by omega]
  have hnP : ∀ x, inCW I x = false → v ∉ kidsOf c s.tr x := by
    intro x hx m
    rw [H.plist x hx] at m
    rw [(List.mem_filter.mp m).2] at hvf; exact absurd hvf (by simp)
  have kids' : ∀ z, kidsOf c (addEdge c (removeEdge c s.tr q v) u v) z =
      if z = u then (if z = q then (kidsOf c s.tr z).erase v else kidsOf c s.tr z) ++ [v]
      else (if z = q then (kidsOf c s.tr z).erase v else kidsOf c s.tr z) := by
    intro z; rw [kidsOf_addEdge, kidsOf_removeEdge]
  have pred' : ∀ w, w ≠ v → (addEdge c (removeEdge c s.tr q v) u v).pred w = s.tr.pred w := by
    intro w hw; rw [pred_addEdge, pred_removeEdge]; simp [hw]
  have predv : (addEdge c (removeEdge c s.tr q v) u v).pred v = some u := by
    rw [pred_addEdge]; simp [hur]
  -- the list of a vertex, without `v`
  have sub : ∀ z w, w ∈ (if z = q then (kidsOf c s.tr z).erase v else kidsOf c s.tr z) → w ∈ kidsOf c s.tr z := by
    intro z w hw
    by_cases e : z = q
    · rw [ite_eq_left e] at hw; exact List.mem_of_mem_erase hw
    · rw [ite_eq_right e] at hw; exact hw
  have filt : ∀ z (f : W → Bool), f v = false →
      (if z = q then (kidsOf c s.tr z).erase v else kidsOf c s.tr z).filter f = (kidsOf c s.tr z).filter f := by
    intro z f hf
    by_cases e : z = q
    · rw [ite_eq_left e]; exact filter_erase_false f v hf _
    · rw [ite_eq_right e]
  refine {
    pre := H.pre, post := H.post, revP := H.revP, revQ := H.revQ, revA := H.revA, revB := H.revB,
    vc := H.vc, visC := H.visC, ppar := ?_, predC := ?_, plist := ?_, cpar := ?_, clist := ?_, cstale := ?_,
    inv := ?_, ts0 := H.ts0, tsle := H.tsle, ci0a := H.ci0a, ci0b := H.ci0b, ci0c := H.ci0c, ci1 := H.ci1,
    ci1a := H.ci1a, ci1b := H.ci1b, trig := H.trig, trigMin := H.trigMin, trigLast := H.trigLast,
    pendPred := ?_, pr := H.pr }
  · intro w hw
    have : w ≠ v := fun e => by rw [e, hv] at hw; exact absurd hw (by simp)
    show (addEdge c (removeEdge c s.tr q v) u v).pred w = I.T0.pred w
    rw [pred' w this]; exact H.ppar w hw
  · intro w z h hz
    change (addEdge c (removeEdge c s.tr q v) u v).pred w = some z at h
    by_cases e : w = v
    · rw [e]; exact hv
    · rw [pred' w e] at h; exact H.predC w z h hz
  · intro x hx
    have hxu : x ≠ u := fun e => by rw [e, hu] at hx; exact absurd hx (by simp)
    show kidsOf c (addEdge c (removeEdge c s.tr q v) u v) x = (T.kids x).filter (plFilt T s)
    rw [kids', ite_eq_right hxu, ← H.plist x hx]
    by_cases e : x = q
    · rw [ite_eq_left e]; exact List.erase_of_not_mem (hnP x hx)
    · rw [ite_eq_right e]
  · intro z hz hpz
    change T.p z < s.ts at hpz
    have : z ≠ v := fun e => by rw [e] at hpz; omega
    show (addEdge c (removeEdge c s.tr q v) u v).pred z = some (T.par z)
    rw [pred' z this]; exact H.cpar z hz hpz
  · intro z hz hpz
    change T.p z < s.ts at hpz
    show (kidsOf c (addEdge c (removeEdge c s.tr q v) u v) z).filter (fun w => decide (T.p w < s.ts)) =
      (T.kids z).filter (fun w => decide (T.p w < s.ts))
    have hf : decide (T.p v < s.ts) = false := by simp; omega
    rw [kids']
    by_cases e : z = u
    · rw [ite_eq_left e, List.filter_append, filt z _ hf, H.clist z hz hpz]
      simp [hf]
    · rw [ite_eq_right e, filt z _ hf, H.clist z hz hpz]
  · intro z hz w hw h
    change w ∈ kidsOf c (addEdge c (removeEdge c s.tr q v) u v) z at hw
    rw [kids'] at hw
    by_cases e : z = u
    · rw [ite_eq_left e, List.mem_append] at hw
      rcases hw with hw | hw
      · exact H.cstale z hz w (sub z w hw) h
      · rw [List.mem_singleton.mp hw]; exact hv
    · rw [ite_eq_right e] at hw; exact H.cstale z hz w (sub z w hw) h
  · have := childPre_inv c true u v s H.inv (fun _ => hvc)
    simp only [childPre, ite_true] at this
    rw [pullD_eq u v q s hq] at this
    exact this
  · intro t ht htv
    exact absurd htv (htg t ht)

/-- the pulled kid meets CS's fresh precondition -/
theorem pull_CPre (s : DS W) (H : GI T s) (u v : W) (hu : inCW I u = true) (hvK : v ∈ T.kids u)
    (hv : inCW I v = true) (hp : T.p v = s.ts) (hci : s.ci1 = none)
    (htg : ∀ t, s.trig = some t → t ∉ s.vc) : CPre T v (pullD c u v s) := by
  have hvr := T.C_ne_root v hv
  have hur := T.C_ne_root u hu
  have hvc : v ∈ s.vc := (H.vc v).mpr ⟨hv, by omega⟩
  obtain ⟨q, hq⟩ := H.inv.1.tot v hvr
  have hkin := T.kid_in u v hvK
  have hpu : T.p u < s.ts := by omega
  have hpar := T.par_of_kid u v hvK
  rw [pullD_eq u v q s hq]
  refine ⟨hci, ?_, ?_, Or.inl ⟨hp, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · have := (T.C_win v hv).2; have := T.p_lt_q v
    show s.ts ≤ T.c1; omega
  · have := T.p_lt_q v
    intro hb; exact absurd hb (T.not_BB_kid u v hu hvK s.ts (by omega) (by omega))
  · show (addEdge c (removeEdge c s.tr q v) u v).pred v = some (T.par v)
    rw [pred_addEdge, hpar]; simp [hur]
  · intro t ht htv; exact absurd htv (htg t ht)
  · intro h; rw [hpar, hu] at h; exact absurd h (by simp)
  · intro _
    rw [hpar]
    show (kidsOf c (addEdge c (removeEdge c s.tr q v) u v) u).filter (fun w => decide (T.p w ≤ s.ts)) =
      (T.kids u).filter (fun w => decide (T.p w ≤ s.ts))
    rw [kidsOf_addEdge, ite_eq_left rfl, kidsOf_removeEdge, List.filter_append]
    -- `v` is not in `u`'s list after the removal
    have hnot : v ∉ (if u = q then (kidsOf c s.tr u).erase v else kidsOf c s.tr u) := by
      by_cases e : u = q
      · rw [ite_eq_left e]; exact (H.inv.1.nodup u).not_mem_erase
      · rw [ite_eq_right e]
        intro m
        have := H.inv.1.pred u v m
        rw [hq] at this; exact e (Option.some.inj this).symm
    have hle : (if u = q then (kidsOf c s.tr u).erase v else kidsOf c s.tr u).filter
        (fun w => decide (T.p w ≤ s.ts)) =
        (if u = q then (kidsOf c s.tr u).erase v else kidsOf c s.tr u).filter
        (fun w => decide (T.p w < s.ts)) := by
      apply List.filter_congr
      intro w hw
      have : w ≠ v := fun e => hnot (e ▸ hw)
      have : T.p w ≠ T.p v := fun e => this (T.p_inj _ _ e)
      simp only [decide_eq_decide]; omega
    have hf : decide (T.p v < s.ts) = false := by simp; omega
    have hfilt : (if u = q then (kidsOf c s.tr u).erase v else kidsOf c s.tr u).filter
        (fun w => decide (T.p w < s.ts)) = (kidsOf c s.tr u).filter (fun w => decide (T.p w < s.ts)) := by
      by_cases e : u = q
      · rw [ite_eq_left e]; exact filter_erase_false _ v hf _
      · rw [ite_eq_right e]
    rw [hle, hfilt, H.clist u hu hpu]
    have := filter_le_last T.p v (T.kids u) (T.kids_sorted u) hvK
    rw [hp] at this
    rw [this]
    simp [hp]

/-- a skipped graph successor -/
theorem graph_skip (u : W) (tg : Option W) (i : Nat) (s : DS W) (hL : LIG T u tg i s) (hu : inCW I u = true)
    (v : W) (hv : (c.gsucc u)[i]? = some v) (hno : ¬ (inCW I v = true ∧ T.gp u i ≤ T.p v)) :
    childOK s true v = false ∧ LIG T u tg (i + 1) s := by
  obtain ⟨H, hci, hts, hi, htr, htg⟩ := hL
  have hlt : i < (c.gsucc u).length := (List.getElem?_eq_some_iff.mp hv).1
  refine ⟨?_, H, hci, by rw [T.gp_skip u i v hu hv hno]; exact hts, hlt, htr, htg⟩
  have : v ∉ s.vc := fun m => hno ⟨((H.vc v).mp m).1, by have := ((H.vc v).mp m).2; omega⟩
  simp [childOK, this]

/-- a pulled graph successor: the test passes and CS applies -/
theorem graph_pull (u : W) (tg : Option W) (i : Nat) (s : DS W) (hL : LIG T u tg i s) (hu : inCW I u = true)
    (v : W) (hv : (c.gsucc u)[i]? = some v) (hvC : inCW I v = true) (hge : T.gp u i ≤ T.p v) :
    childOK s true v = true ∧ CPre T v (pullD c u v s) ∧ v ∈ T.kids u ∧ T.p v = s.ts ∧
      T.gp u (i + 1) = T.q v + 1 ∧ v ∈ s.vc := by
  obtain ⟨H, hci, hts, _, htr, htg⟩ := hL
  obtain ⟨hp, hvK, hgp⟩ := T.gp_in u i v hu hv hvC hge
  have hvc : v ∈ s.vc := (H.vc v).mpr ⟨hvC, by omega⟩
  have hvis : v ∉ s.vis := fun m => by have := (H.visC v hvC).mp m; omega
  have htg' : ∀ t, s.trig = some t → t ∉ s.vc := fun t ht => htg t (htr ▸ ht)
  refine ⟨by simp [childOK, hvc, hvis], pull_CPre T s H u v hu hvK hvC (by omega) hci htg', hvK, by omega, hgp, hvc⟩

/-- after a pulled kid returned at `q v + 1` -/
theorem graph_after (u : W) (tg : Option W) (i : Nat) (s s1 : DS W) (hL : LIG T u tg i s) (v : W)
    (hv : (c.gsucc u)[i]? = some v) (hvc : v ∈ s.vc) (hgp : T.gp u (i + 1) = T.q v + 1)
    (H1 : GI T s1) (hts1 : s1.ts = T.q v + 1) (hci1 : s1.ci1 = none) (htr1 : s1.trig = s.trig)
    (hp : T.p v = s.ts) : dCheck c v s1 = s1 ∧ LIG T u tg (i + 1) s1 := by
  obtain ⟨H, hci, hts, _, htr, htg⟩ := hL
  have hlt : i < (c.gsucc u).length := (List.getElem?_eq_some_iff.mp hv).1
  have hne : s1.trig ≠ some v := fun e => by rw [htr1, htr] at e; exact htg v e hvc
  refine ⟨by unfold dCheck; simp [hne], H1, hci1, by omega, hlt, htr1.trans htr, fun t ht m => ?_⟩
  have h := (H1.vc t).mp m
  exact htg t ht ((H.vc t).mpr ⟨h.1, by have := T.p_lt_q v; omega⟩)

/-- the graph loop starts after the entry of a fresh `C`-vertex -/
theorem graph_start (s : DS W) (H : GI T s) (u : W) (hu : inCW I u = true) (hp : T.p u = s.ts)
    (hci : s.ci1 = none) (hpar : s.tr.pred u = some (T.par u))
    (hone : ∀ t, s.trig = some t → t ∈ s.vc → t = u)
    (hbr : inCW I (T.par u) = false → s.trig = some u)
    (hpl : inCW I (T.par u) = true →
      (kidsOf c s.tr (T.par u)).filter (fun w => decide (T.p w ≤ s.ts)) =
        (T.kids (T.par u)).filter (fun w => decide (T.p w ≤ s.ts))) :
    LIG T u s.trig 0 (enterC c u s) := by
  refine ⟨GI_enterC T s H u hu hp hpar hbr hpl, hci, ?_, Nat.zero_le _, rfl, fun t ht m => ?_⟩
  · show s.ts + 1 = T.gp u 0; rw [T.gp0 u hu, hp]
  · change t ∈ s.vc.filter (fun w => decide (w ≠ u)) at m
    obtain ⟨m1, m2⟩ := List.mem_filter.mp m
    have := hone t ht m1
    simp [this] at m2

/-- a graph frame's exit at `q u` -/
theorem graph_exit (u : W) (tg : Option W) (i : Nat) (s : DS W) (hL : LIG T u tg i s) (hu : inCW I u = true)
    (hend : (c.gsucc u)[i]? = none) :
    GI T (dExit u s) ∧ (dExit u s).ts = T.q u + 1 ∧ (dExit u s).ci1 = none ∧ (dExit u s).trig = s.trig ∧
      (dExit u s).r = s.r := by
  obtain ⟨H, hci, hts, hi, _, _⟩ := hL
  have hlen := List.getElem?_eq_none_iff.mp hend
  have hieq : i = (c.gsucc u).length := by omega
  have hq : T.q u = s.ts := by rw [hts, hieq, T.gp_end u hu]
  have hc1 := (T.C_win u hu).2
  rw [dExit_none u s hci]
  exact ⟨GI_stampOut T s H u hq (by omega) hci, by show s.ts + 1 = T.q u + 1; omega, hci, rfl, rfl⟩

end

end LNF.Reducible.DfsDel
