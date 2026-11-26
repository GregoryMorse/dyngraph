module

public import Dom.Decremental.TreeBound

/-! `SGL-TREE-MEET`: the sharper pop bound `pops ≤ |Aff| + m_A·(n+1)` (round D09, part 9; HANDOFF M6b).

The potential of `TreeBound` counts acts.  Here we count the *re-adds* of the monitor scan (lines 238-247)
directly.  The pair potential is

  `Ψ(s) = Σ_{x ∈ Aff} Σ_{q : Pred x q} ψ(s, q)`,  `ψ(s, q) = if q resolved then |chain q| else n + 1`,

a sum over the `m_A` edges that enter affected vertices.  Two facts about one act (of `w` to the target `u`):

* `psi_mono` -- no `ψ` ever grows (a resolved chain only shrinks, an unresolved term is the maximum);
* `psi_drop` -- every re-added `x` has a predecessor `q` whose `ψ` strictly drops: for a first resolution the
  monitored vertex is `w` itself (everything below an unresolved `w` is in its block) and `q` goes from
  unresolved to resolved; for a resolved act the monitored `zz` lies below `w`, so the chain of `q` loses the
  old parent of `w`.

Distinct re-added vertices use distinct pairs, so `Ψ` falls by at least the number of re-adds.  Hence
`pops ≤ |Aff| + Ψ(init) ≤ |Aff| + m_A·(n+1)` (`trun_pops_pair`), with no hypothesis. -/

namespace Dom

namespace Dec

public section

variable {n : Nat}

theorem sum_add_cnt {α : Type} (l : List α) (f g : α → Nat) (P : α → Prop)
    (h1 : ∀ i ∈ l, g i ≤ f i) (h2 : ∀ i ∈ l, P i → g i + 1 ≤ f i) :
    (l.map g).sum + WL.cntP l P ≤ (l.map f).sum := by
  induction l with
  | nil => simp [WL.cntP]
  | cons a l ih =>
    have e1 := h1 a List.mem_cons_self
    have e2 := ih (fun i hi => h1 i (List.mem_cons_of_mem a hi)) (fun i hi => h2 i (List.mem_cons_of_mem a hi))
    simp only [List.map_cons, List.sum_cons, WL.cntP]
    by_cases hp : P a
    · have := h2 a List.mem_cons_self hp
      simp only [hp, ↓reduceIte]
      omega
    · simp only [hp, ↓reduceIte]
      omega

open Classical in
theorem sum_filter_le {α : Type} (l : List α) (c : α → Nat) (P : α → Prop) (k : Nat) (hc : ∀ i, c i ≤ k) :
    (l.map fun i => if P i then c i else 0).sum ≤ WL.cntP l P * k := by
  induction l with
  | nil => simp [WL.cntP]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, WL.cntP]
    by_cases hp : P a
    · have := hc a
      simp only [hp, ↓reduceIte]
      rw [Nat.add_mul]
      omega
    · simp only [hp, ↓reduceIte, Nat.add_zero]
      omega

namespace Ctx

variable {C : Ctx n}

open Classical in
/-- The term of a vertex `q` in the pair potential: its live chain length if resolved, `n + 1` otherwise. -/
@[expose] noncomputable def psi (C : Ctx n) (s : TS n) (q : Fin n) : Nat :=
  if C.Res (C.tval s) q then C.chainLen s q else n + 1

open Classical in
/-- The inner sum of the pair potential for one affected vertex `x`: over its reachable predecessors. -/
@[expose] noncomputable def pairSum (C : Ctx n) (s : TS n) (x : Fin n) : Nat :=
  ((List.finRange n).map fun q => if C.Pred x q then C.psi s q else 0).sum

/-- The pair potential. -/
@[expose] noncomputable def psiT (C : Ctx n) (idx : List (Fin n)) (s : TS n) : Nat :=
  (idx.map (C.pairSum s)).sum

/-- The number of edges entering the affected vertices from reachable vertices. -/
@[expose] noncomputable def edgesA (C : Ctx n) (idx : List (Fin n)) : Nat :=
  (idx.map fun x => WL.cntP (List.finRange n) (fun q => C.Pred x q)).sum

theorem psi_le (s : TS n) (q : Fin n) : C.psi s q ≤ n + 1 := by
  unfold psi
  by_cases h : C.Res (C.tval s) q
  · simp only [h, ↓reduceIte]
    exact Nat.le_succ_of_le (chainLen_le s q)
  · simp only [h, ↓reduceIte]
    exact Nat.le_refl _

theorem pairSum_le (s : TS n) (x : Fin n) : C.pairSum s x ≤ WL.cntP (List.finRange n) (fun q => C.Pred x q) * (n + 1) :=
  sum_filter_le (List.finRange n) (C.psi s) (fun q => C.Pred x q) (n + 1) (psi_le s)

theorem psiT_le (idx : List (Fin n)) (s : TS n) : C.psiT idx s ≤ C.edgesA idx * (n + 1) := by
  unfold psiT edgesA
  induction idx with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := pairSum_le (C := C) s a
    rw [Nat.add_mul]
    omega

theorem psiT_idle (idx : List (Fin n)) (s : TS n) (f : Fin n → Prop) :
    C.psiT idx { s with wl := f } = C.psiT idx s := rfl

namespace ActOK

variable {s : TS n} {w u : Fin n} (h : ActOK C s w u)
include h

theorem par_ne : s.par w ≠ w := by
  intro e
  exact aff_ne_root h.aff (h.inv.ok.self_of_fix (by rw [lp_aff s h.aff]; exact e))

/-- A vertex below a resolved affected `w` is resolved if it is affected. -/
theorem desc_chg (hch : s.chg w) {zz : Fin n} (hzA : C.Aff zz) (hz : C.lAnc s zz w) : s.chg zz := by
  refine Classical.byContradiction fun hn => ?_
  have hu := (h.inv.unres zz hzA hn).1
  rcases lAnc_aff_cases hzA hz with e | h1
  · exact hn (e ▸ hch)
  · rw [hu] at h1
    have hd := (static_top s _ C.z rfl top_z z_reach w).mp h1
    have hk := C.hAff w h.aff
    exact hk.1 (dom_antisymm hk.2.1 hd)

/-- The chain of a resolved vertex only shrinks (the statement of `psi_mono` without the potential). -/
theorem chain_mono {q : Fin n} (hq : Reach C.G C.r q) (hr : C.Res (C.tval s) q) :
    ∀ d, C.lAnc (hangSt s w u) q d → C.lAnc s q d := by
  intro d hd
  cases ht : C.top q with
  | none => exact (static_top s _ q rfl ht hq d).mpr ((static_top (hangSt s w u) _ q rfl ht hq d).mp hd)
  | some c =>
    have hA := ((C.top_spec q c).mp ht).1
    have hch : s.chg c := (res_iff s).mp hr c ht
    rcases (static_block (hangSt s w u) _ q c rfl ht d).mp hd with h1 | h1
    · exact (static_block s _ q c rfl ht d).mpr (Or.inl h1)
    · exact (static_block s _ q c rfl ht d).mpr (Or.inr (h.shrink hA hch d h1))

set_option linter.unusedSectionVars false in
theorem res_new_of_res {q : Fin n} (hr : C.Res (C.tval s) q) : C.Res (C.tval (hangSt s w u)) q := by
  rw [res_iff] at hr ⊢
  intro c hc
  exact Or.inl (hr c hc)

/-- **No term of the pair potential ever grows.** -/
theorem psi_mono {q : Fin n} (hq : Reach C.G C.r q) : C.psi (hangSt s w u) q ≤ C.psi s q := by
  unfold psi
  by_cases hr : C.Res (C.tval s) q
  · simp only [hr, h.res_new_of_res hr, ↓reduceIte]
    exact chainLen_mono (h.chain_mono hq hr)
  · simp only [hr, ↓reduceIte]
    by_cases hr' : C.Res (C.tval (hangSt s w u)) q
    · simp only [hr', ↓reduceIte]
      exact Nat.le_succ_of_le (chainLen_le _ q)
    · simp only [hr', ↓reduceIte]
      exact Nat.le_refl _

/-- **Every re-added vertex has a predecessor whose term strictly drops.** -/
theorem psi_drop {x : Fin n} (hx : C.ReAdd (hangSt s w u) (u ≠ s.par w) w x) :
    ∃ q, C.Pred x q ∧ C.psi (hangSt s w u) q < C.psi s q := by
  obtain ⟨zz, hmv, hnmv, hzz, hmon, _⟩ := hx
  obtain ⟨_, _, q, hq, htq⟩ := hmon
  refine ⟨q, hq, ?_⟩
  have hreach : Reach C.G C.r q := reachG_of_G' hq.2
  have hzzA : C.Aff zz := ((C.top_spec q zz).mp htq).1
  have hbelow : C.lAnc s zz w := by
    by_cases hb : C.lAnc s zz w
    · exact hb
    · exact (lAnc_hang_off h.aff hb).mp hzz
  by_cases hch : s.chg w
  · -- a resolved act: the chain of `q` loses the old parent of `w`
    have hne : u ≠ s.par w := h.ne.resolve_left (fun hn => hn hch)
    have hchz : s.chg zz := h.desc_chg hch hzzA hbelow
    have hrq : C.Res (C.tval s) q := (res_iff s).mpr fun c hc => by
      have := Option.some.inj (htq.symm.trans hc)
      exact this ▸ hchz
    have hrq' := h.res_new_of_res hrq
    unfold psi
    simp only [hrq, hrq', ↓reduceIte]
    refine chainLen_lt (h.chain_mono hreach hrq) (s.par w) ?_ ?_
    · exact (static_block s _ q zz rfl htq _).mpr (Or.inr (lAnc_trans hbelow (lAnc_par s h.aff)))
    · intro hh
      obtain ⟨t, hc, h1, h2⟩ := h.m
      have hmeet := h1 hch
      rcases (static_block (hangSt s w u) _ q zz rfl htq _).mp hh with ⟨hd1, hd2⟩ | hd
      · -- `par w` would lie in the block of `zz`
        have htp : C.top (s.par w) = some zz := (C.top_spec _ zz).mpr ⟨hzzA, hd1⟩
        have h3 : C.lAnc s (s.par w) zz :=
          (static_block s _ (s.par w) zz rfl htp zz).mpr (Or.inl ⟨dom_self (aff_reach hzzA), hd1⟩)
        have h4 : C.lAnc s zz (s.par w) := lAnc_trans hbelow (lAnc_par s h.aff)
        have e1 : s.par w = zz := h.inv.ok.antisymm h3 h4
        have e2 : w = zz := h.inv.ok.antisymm (e1 ▸ lAnc_par s h.aff) hbelow
        exact h.par_ne (e1.trans e2.symm)
      · rcases (lAnc_hang_on h.inv.ok h.aff h.acyc hbelow).mp hd with ⟨_, h5⟩ | h5
        · exact h.par_ne (h.inv.ok.antisymm (lAnc_par s h.aff) h5).symm
        · exact hne (h.inv.ok.antisymm hmeet.2.1 h5).symm
  · -- a first resolution: the monitored vertex is `w`
    have hzw : zz = w := by
      by_cases hm : u ≠ s.par w
      · exact h.first_aff hch hbelow (hmv hm)
      · exact hnmv hm
    subst hzw
    have hnr : ¬ C.Res (C.tval s) q := fun hr => hch ((res_iff s).mp hr zz htq)
    have hrq' : C.Res (C.tval (hangSt s zz u)) q := (res_iff _).mpr fun c hc => by
      have := Option.some.inj (htq.symm.trans hc)
      exact Or.inr this.symm
    unfold psi
    simp only [hnr, hrq', ↓reduceIte]
    exact Nat.lt_succ_of_le (chainLen_le _ q)

/-- **One act lowers the pair potential by at least the number of re-added vertices.** -/
theorem psiT_drop (idx : List (Fin n)) :
    C.psiT idx (C.actSt s w u) +
      WL.cntP idx (fun x => C.ReAdd (hangSt s w u) (u ≠ s.par w) w x) ≤ C.psiT idx s := by
  unfold psiT
  refine sum_add_cnt idx (C.pairSum s) (C.pairSum (C.actSt s w u)) _ ?_ ?_
  · intro x _
    unfold pairSum
    refine sum_le_sum_map (List.finRange n) _ _ ?_
    intro q _
    by_cases hp : C.Pred x q
    · simp only [hp, ↓reduceIte]
      exact h.psi_mono (reachG_of_G' hp.2)
    · simp only [hp, ↓reduceIte]
      exact Nat.le_refl _
  · intro x _ hx
    obtain ⟨q, hq, hlt⟩ := h.psi_drop hx
    unfold pairSum
    refine sum_lt_sum_map (List.finRange n) _ _ ?_ q (List.mem_finRange q) ?_
    · intro q' _
      by_cases hp : C.Pred x q'
      · simp only [hp, ↓reduceIte]
        exact h.psi_mono (reachG_of_G' hp.2)
      · simp only [hp, ↓reduceIte]
        exact Nat.le_refl _
    · simp only [hq, ↓reduceIte]
      exact hlt

end ActOK

theorem psiT_init (idx : List (Fin n)) : C.psiT idx (tinit C) ≤ C.edgesA idx * (n + 1) := psiT_le idx _

/-- **Pops, sharper.**  The pops plus the final worklist plus the final pair potential are at most the initial
worklist plus the initial pair potential. -/
theorem trun_pops_pair {idx : List (Fin n)} (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup)
    {s s' : TS n} {p a : Nat} (hI : TInv C s) (r : TRun C s p a s') :
    p + WL.cntP idx s'.wl + C.psiT idx s' ≤ WL.cntP idx s.wl + C.psiT idx s := by
  induction r with
  | nil => omega
  | @snoc s2 s3 b p a r st ih =>
    have hI1 := trun_inv hI r
    cases st with
    | skip w hw hno =>
      have := WL.cntP_erase s2.wl w idx hnd ((hidx w).mpr (hI1.wla w hw)) hw
      have h2 := psiT_idle (C := C) idx s2 (fun i => s2.wl i ∧ i ≠ w)
      try dsimp only
      omega
    | same w u hw hm hch he =>
      have := WL.cntP_erase s2.wl w idx hnd ((hidx w).mpr (hI1.wla w hw)) hw
      have h2 := psiT_idle (C := C) idx s2 (fun i => s2.wl i ∧ i ≠ w)
      try dsimp only
      omega
    | act w u hw hm hne =>
      have h1 := WL.cntP_erase s2.wl w idx hnd ((hidx w).mpr (hI1.wla w hw)) hw
      have h2 := WL.cntP_or (fun i => s2.wl i ∧ i ≠ w)
        (fun x => C.ReAdd (hangSt s2 w u) (u ≠ s2.par w) w x) idx
      have h3 := (ActOK.mk hI1 hw hm hne).psiT_drop idx
      have h4 : WL.cntP idx (C.actSt s2 w u).wl ≤
          WL.cntP idx (fun i => s2.wl i ∧ i ≠ w) +
            WL.cntP idx (fun x => C.ReAdd (hangSt s2 w u) (u ≠ s2.par w) w x) := h2
      omega

/-- **The sharper pop bound of `SGL-TREE-MEET`, with no hypothesis:** every run has at most
`|Aff| + m_A·(n+1)` pops, where `m_A` is the number of reachable edges entering affected vertices. -/
theorem tree_pops_pair {idx : List (Fin n)} (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup)
    {s' : TS n} {p a : Nat} (r : TRun C (tinit C) p a s') :
    p ≤ idx.length + C.edgesA idx * (n + 1) := by
  have h := trun_pops_pair hidx hnd tinv_init r
  have hc : WL.cntP idx (tinit C).wl = idx.length := cntP_all (fun i hi => (hidx i).mp hi)
  have h2 := psiT_init (C := C) idx
  omega

end Ctx

end

end Dec

end Dom
