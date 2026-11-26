module

public import SccReach.Proof.NuutilaRoot4

/-! X03: the early exit, the outcome of a call, the loop over the successors and the recursion. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

/-- The outcome of a call `c` entered from `st0`: its postcondition, or the early exit, which leaves a final state. -/
@[expose] def Out (P : Prob n) (st0 : NSt n) (c : Fin n) (st1 : NSt n) : Prop :=
  (st1.done = false ∧ Post P st0 c st1) ∨
    (st1.done = true ∧ Final P st1 ∧ ∀ u, P.inS u = true → st1.dsc u = true)

theorem GInv.rt_inS {P : Prob n} {st : NSt n} (g : GInv P st) {y : Fin n} (hy : st.rt y = true) :
    P.inS y = true := g.dsc_inS y (g.cr_dsc y y (g.rt_cr y hy))

/-- The final state of the early exit. -/
@[expose] def doneState (adj : Fin n → List (Fin n)) (v : Fin n) (st : NSt n) (A' rest : List (Fin n)) : NSt n :=
  { st with s := rest, rt := upd st.rt v true, comp := upd st.comp v (fun x => decide (x ∈ A' ++ [v])),
            rch := upd st.rch v (fun x => selflOf adj v st && decide (x ∈ A' ++ [v])), done := true }

section done

variable {P : Prob n} {st0 : NSt n} {v : Fin n} {st : NSt n}
variable (h : LInv P st0 v (P.adj v) st) (hlow : st.low v = v)

include h hlow

/-- The early exit: the component is the whole of `subg`. -/
theorem LInv.finalize_done {A' rest : List (Fin n)} (hdec : st.s = A' ++ v :: rest)
    (h1 : (popUntil v st.s).1 = A' ++ [v]) (h2 : (popUntil v st.s).2 = rest)
    (hlen : (A' ++ [v]).length = P.slen) :
    (finalize P.adj P.slen v st).done = true ∧ Final P (finalize P.adj P.slen v st) ∧
      ∀ u, P.inS u = true → (finalize P.adj P.slen v st).dsc u = true := by
  have hfin : finalize P.adj P.slen v st = doneState P.adj v st A' rest := by
    unfold finalize
    rw [if_pos hlow]
    simp only [h1, h2, if_pos hlen]
    rfl
  rw [hfin]
  unfold doneState
  have hmemA : ∀ x, x ∈ A' ++ [v] ↔ InA st v x := fun x => decomp_memA h.g hdec
  have hmemS : ∀ x ∈ A' ++ [v], P.inS x = true := fun x hx =>
    h.g.dsc_inS x (((h.g.s_mem x).1 ((hmemA x).1 hx).1).1)
  have hall : ∀ z, P.inS z = true → z ∈ A' ++ [v] := by
    intro z hz
    refine Classical.byContradiction fun hnz => ?_
    have hnd0 : (A' ++ [v]).Nodup := by
      have hsub : (A' ++ [v]).Sublist st.s := by
        rw [hdec]
        exact List.Sublist.append (List.Sublist.refl _) (List.singleton_sublist.2 List.mem_cons_self)
      exact List.Nodup.sublist hsub h.g.s_nodup
    have hnd : (z :: (A' ++ [v])).Nodup := List.nodup_cons.2 ⟨hnz, hnd0⟩
    have hle := nodup_len_le (z :: (A' ++ [v])) ((List.finRange n).filter P.inS) hnd (fun x hx => by
      rw [List.mem_filter]
      refine ⟨List.mem_finRange x, ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hz
      · exact hmemS x hx)
    have : ((List.finRange n).filter P.inS).length = P.slen := by
      rcases P.slen_ok with h | h
      · exact h.symm
      · exfalso
        have := nodup_len_le (A' ++ [v]) (List.finRange n) hnd0 (fun x _ => List.mem_finRange x)
        rw [List.length_finRange] at this
        omega
    simp only [List.length_cons] at hle
    omega
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    by_cases e : y = v
    · rw [e]; exact h.g.dsc_inS v h.v_dsc
    · have hy' : st.rt y = true := by simpa [upd, e] using hy
      exact h.g.rt_inS hy'
  · intro y z hy
    by_cases e : y = v
    · subst e
      show upd st.comp y (fun x => decide (x ∈ A' ++ [y])) y z = true ↔ _
      simp only [upd_same]
      rw [decide_eq_true_iff]
      constructor
      · intro hz
        exact ⟨hmemS z hz, root_scc h hlow ((hmemA z).1 hz)⟩
      · rintro ⟨_, hs⟩
        exact (hmemA z).2 (root_maximal h hlow hs)
    · have hy' : st.rt y = true := by simpa [upd, e] using hy
      have : (upd st.comp v (fun x => decide (x ∈ A' ++ [v]))) y z = st.comp y z := by simp [upd, e]
      show (upd st.comp v (fun x => decide (x ∈ A' ++ [v]))) y z = true ↔ _
      rw [this, h.g.comp_eq y hy' z, h.g.cr_scc y hy' z]
  · intro y y' hy hy' hs
    have hy1 : y = v ∨ st.rt y = true := by
      by_cases e : y = v
      · exact Or.inl e
      · exact Or.inr (by simpa [upd, e] using hy)
    have hy2 : y' = v ∨ st.rt y' = true := by
      by_cases e : y' = v
      · exact Or.inl e
      · exact Or.inr (by simpa [upd, e] using hy')
    have notrt : ∀ x, st.rt x = true → InA st v x → False := fun x hx hin => by
      have := ((h.g.s_mem x).1 hin.1).2
      rw [h.g.rt_cr x hx] at this
      exact absurd this (by simp)
    rcases hy1 with e | r
    · rcases hy2 with e' | r'
      · rw [e, e']
      · subst e
        exact (notrt y' r' (root_maximal h hlow hs)).elim
    · rcases hy2 with e' | r'
      · subst e'
        exact (notrt y r (root_maximal h hlow (Digraph.sameSCC_symm hs))).elim
      · have h3 := (h.g.cr_scc y r y').2 ⟨h.g.rt_inS r', hs⟩
        rw [h.g.rt_cr y' r'] at h3
        exact (Option.some.inj h3).symm
  · intro z hz
    refine ⟨v, by simp, ?_⟩
    show upd st.comp v (fun x => decide (x ∈ A' ++ [v])) v z = true
    simp only [upd_same]
    exact decide_eq_true (hall z hz)
  · intro y t hy
    by_cases e : y = v
    · subst e
      show upd st.rch y (fun x => selflOf P.adj y st && decide (x ∈ A' ++ [y])) y t = true ↔ _
      simp only [upd_same]
      rw [Bool.and_eq_true, decide_eq_true_iff]
      constructor
      · rintro ⟨hsl, ht⟩
        have hvv := (selfl_iff h hlow).1 hsl
        have hA := (hmemA t).1 ht
        exact Digraph.Reaches.trans_refl hvv (h.desc t hA.1 hA.2)
      · intro hr
        have hA := (hmemA t).2
        have hS := reaches_inS hr
        have ht := hall t hS
        have hvv : P.gr.Reaches y y := Digraph.Reaches.trans_refl hr (root_back h hlow ((hmemA t).1 ht))
        exact ⟨(selfl_iff h hlow).2 hvv, ht⟩
    · have hy' : st.rt y = true := by simpa [upd, e] using hy
      have : (upd st.rch v (fun x => selflOf P.adj v st && decide (x ∈ A' ++ [v]))) y = st.rch y := by
        simp [upd, e]
      show (upd st.rch v (fun x => selflOf P.adj v st && decide (x ∈ A' ++ [v]))) y t = true ↔ _
      rw [this]
      exact h.g.rch_eq y hy' t
  · intro u hu
    exact (((h.g.s_mem u).1 ((hmemA u).1 (hall u hu)).1).1)

/-- The end of the loop over the successors: the outcome of the call. -/
theorem LInv.finalize_out : Out P st0 v (finalize P.adj P.slen v st) := by
  obtain ⟨A', rest, hdec, _, h1, h2, _, _⟩ := h.root_decomp
  by_cases hlen : (A' ++ [v]).length = P.slen
  · exact Or.inr (h.finalize_done hlow hdec h1 h2 hlen)
  · have hs := h.finalize_spec hlow hdec h1 h2 hlen
    exact Or.inl ⟨hs.done, hs.post h hlow⟩

end done

theorem LInv.finalize_open {P : Prob n} {st0 : NSt n} {v : Fin n} {st : NSt n}
    (h : LInv P st0 v (P.adj v) st) (hlow : st.low v ≠ v) : Out P st0 v (finalize P.adj P.slen v st) := by
  have : finalize P.adj P.slen v st = st := by
    unfold finalize
    rw [if_neg hlow]
  rw [this]
  exact Or.inl ⟨h.g.done_false, h.post_open hlow⟩

theorem LInv.out {P : Prob n} {st0 : NSt n} {v : Fin n} {st : NSt n}
    (h : LInv P st0 v (P.adj v) st) : Out P st0 v (finalize P.adj P.slen v st) := by
  by_cases hlow : st.low v = v
  · exact h.finalize_out hlow
  · exact h.finalize_open hlow

/-! The fuel of the recursion: the number of undiscovered vertices of `subg`. -/

/-- The undiscovered members of `subg`. -/
@[expose] noncomputable def undisc (P : Prob n) (st : NSt n) : Nat :=
  VSet.card (VSet.ofPred fun u => P.inS u = true ∧ st.dsc u = false)

theorem undisc_le (P : Prob n) (st : NSt n) : undisc P st ≤ n := VSet.card_le _

theorem undisc_ext {P : Prob n} {st0 st : NSt n} (e : Ext st0 st) {v : Fin n} (hv0 : st0.dsc v = false)
    (hv : st.dsc v = true) (hS : P.inS v = true) : undisc P st + 1 ≤ undisc P st0 := by
  have := VSet.card_lt_of_ssubset (A := VSet.ofPred fun u => P.inS u = true ∧ st.dsc u = false)
    (B := VSet.ofPred fun u => P.inS u = true ∧ st0.dsc u = false) (v := v)
    (fun u hu => by
      refine ⟨hu.1, ?_⟩
      cases hh : st0.dsc u
      · rfl
      · have := (e.dsc_mono u hh).1
        rw [hu.2] at this
        exact absurd this (by simp))
    ⟨hS, hv0⟩ (fun hh => by
      have := hh.2
      rw [hv] at this
      exact absurd this (by simp))
  exact this

theorem undisc_pos {P : Prob n} {st : NSt n} {v : Fin n} (hv : st.dsc v = false) (hS : P.inS v = true) :
    1 ≤ undisc P st := by
  have := VSet.card_lt_of_ssubset (A := (∅ : VSet n))
    (B := VSet.ofPred fun u => P.inS u = true ∧ st.dsc u = false) (v := v)
    (fun u (hu : u ∈ (∅ : VSet n)) => (VSet.mem_empty.1 hu).elim) ⟨hS, hv⟩ (fun hh => VSet.mem_empty.1 hh)
  have h0 : VSet.card (∅ : VSet n) = 0 := by
    unfold VSet.card VSet.cnt
    simp
  unfold undisc
  omega

/-- The callee specification used by the loop: every call on an undiscovered member of `subg` has an outcome. -/
@[expose] def Rec (P : Prob n) (F : Nat) (rec : Fin n → NSt n → NSt n) : Prop :=
  ∀ w st, GInv P st → P.inS w = true → st.dsc w = false → undisc P st ≤ F → Out P st w (rec w st)

section loop

variable {P : Prob n} {st0 : NSt n} {v : Fin n} {F : Nat} {rec : Fin n → NSt n → NSt n}

/-- The loop over the successors preserves the invariant and ends in an outcome. -/
theorem loopW_spec (hr : Rec P F rec) (hu : undisc P st0 ≤ F + 1) :
    ∀ (L pre : List (Fin n)) (st : NSt n), LInv P st0 v pre st → pre ++ L = P.adj v →
      Out P st0 v (loopW P.adj P.inS P.slen rec v L st)
  | [], pre, st, h, hpre => by
    have : pre = P.adj v := by simpa using hpre
    subst this
    exact h.out
  | w :: L, pre, st, h, hpre => by
    have hw : w ∈ P.adj v := by
      rw [← hpre]
      exact List.mem_append_right _ List.mem_cons_self
    have hpre' : (pre ++ [w]) ++ L = P.adj v := by simpa [List.append_assoc] using hpre
    have hust : undisc P st ≤ F := by
      have := undisc_ext h.ext h.v_new h.v_dsc (h.g.dsc_inS v h.v_dsc)
      omega
    by_cases hS : P.inS w = false
    · have hl : loopW P.adj P.inS P.slen rec v (w :: L) st = loopW P.adj P.inS P.slen rec v L st := by
        simp only [loopW, if_pos hS]
      rw [hl]
      exact loopW_spec hr hu L (pre ++ [w]) st (h.skip hS) hpre'
    · have hS' : P.inS w = true := by
        cases hh : P.inS w
        · exact absurd hh hS
        · rfl
      by_cases hd : st.dsc w = false
      · have hout := hr w st h.g hS' hd hust
        have hl : loopW P.adj P.inS P.slen rec v (w :: L) st =
            (if (rec w st).done then rec w st
             else loopW P.adj P.inS P.slen rec v L (retStep v w (rec w st))) := by
          simp only [loopW, if_neg hS, if_pos hd]
        rw [hl]
        rcases hout with ⟨hdn, hp⟩ | ⟨hdn, hf, ha⟩
        · rw [hdn, if_neg (by simp)]
          rcases hp.c_cases with hc | hc
          · have : retStep v w (rec w st) = lowUpd v w (rec w st) := by
              unfold retStep; rw [hc]
            rw [this]
            exact loopW_spec hr hu L (pre ++ [w]) _ (h.tree_open hS' hw hp hc) hpre'
          · have : retStep v w (rec w st) = { rec w st with sc := w :: (rec w st).sc } := by
              unfold retStep; rw [hc]
            rw [this]
            exact loopW_spec hr hu L (pre ++ [w]) _ (h.tree_root hS' hw hp hc) hpre'
        · rw [if_pos hdn]
          exact Or.inr ⟨hdn, hf, ha⟩
      · have hd' : st.dsc w = true := by
          cases hh : st.dsc w
          · exact absurd hh hd
          · rfl
        have hl : loopW P.adj P.inS P.slen rec v (w :: L) st =
            loopW P.adj P.inS P.slen rec v L (edgeStep v w st) := by
          simp only [loopW, if_neg hS, if_neg hd]
        rw [hl]
        cases hc : st.cr w with
        | none =>
          have : edgeStep v w st = lowUpd v w st := by unfold edgeStep; rw [hc]
          rw [this]
          have hws : w ∈ st.s := (h.g.s_mem w).2 ⟨hd', hc⟩
          exact loopW_spec hr hu L (pre ++ [w]) _ (h.edge_none hS' hw hws) hpre'
        | some y =>
          by_cases hf : st.idx v < st.idx w
          · have : edgeStep v w st = st := by simp [edgeStep, hc, hf]
            rw [this]
            exact loopW_spec hr hu L (pre ++ [w]) _ (h.edge_fwd hd' hc hf) hpre'
          · have : edgeStep v w st = { st with sc := y :: st.sc } := by simp [edgeStep, hc, hf]
            rw [this]
            exact loopW_spec hr hu L (pre ++ [w]) _ (h.edge_push hS' hw hd' hc) hpre'

/-- The recursion `visit` has an outcome on every undiscovered member of `subg`, within the fuel `undisc`. -/
theorem visit_spec : ∀ (F : Nat) (v : Fin n) (st0 : NSt n), GInv P st0 → P.inS v = true → st0.dsc v = false →
    undisc P st0 ≤ F → Out P st0 v (visit P.adj P.inS P.slen F v st0)
  | 0, v, st0, _, hS, hd, hu => by
    have := undisc_pos hd hS
    omega
  | F + 1, v, st0, g, hS, hd, hu => by
    show Out P st0 v (loopW P.adj P.inS P.slen (visit P.adj P.inS P.slen F) v (P.adj v) (discover v st0))
    exact loopW_spec (st0 := st0) (v := v) (F := F)
      (fun w st g' hS' hd' hu' => visit_spec F w st g' hS' hd' hu') hu (P.adj v) [] _
      (LInv.init g v hd hS) (by simp)

end loop

end Nuutila

end

end SccReach
