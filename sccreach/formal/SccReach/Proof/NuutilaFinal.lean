module

public import SccReach.Proof.NuutilaRoot

/-! X03: the end of the loop of `v`: the postcondition of the call when `v` stays on the stack, the decomposition of the
stack at a root, and the self-loop test. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

/-- The test `is_self_loop = s[-1] != v or v in succ[v]` of the released code. -/
@[expose] def selflOf (adj : Fin n → List (Fin n)) (v : Fin n) (st : NSt n) : Bool :=
  (match st.s with | [] => true | x :: _ => decide (x ≠ v)) || decide (v ∈ adj v)

section post

variable {P : Prob n} {st0 : NSt n} {v : Fin n} {st : NSt n}

theorem LInv.complete_all (h : LInv P st0 v (P.adj v) st) : ∀ u, st.dsc u = true → st.idx v ≤ st.idx u →
    ∀ w, P.gr.Edge u w → st.dsc w = true := by
  intro u hu hle w he
  by_cases e : u = v
  · subst e; exact h.pre_dsc w he.2.2 he
  · have hne : st.idx v ≠ st.idx u := fun e' => e (h.g.idx_inj u v hu h.v_dsc e'.symm)
    exact h.complete u hu (by omega) w he

/-- The call `v` ends with `v` still on the stack. -/
theorem LInv.post_open (h : LInv P st0 v (P.adj v) st) (hlow : st.low v ≠ v) : Post P st0 v st := by
  have hcv : st.cr v = none := ((h.g.s_mem v).1 h.v_s).2
  exact
  { g := h.g
    ext := h.ext
    c_new := h.v_new
    c_dsc := h.v_dsc
    c_idx := h.idx_v
    c_ht := h.ht_v
    complete := h.complete_all
    fi_new := fun w y hcr hnew t ht => by
      left
      have hwd : st.dsc w = true := h.g.cr_dsc w y hcr
      have hne : w ≠ v := fun e => by rw [e, hcv] at hcr; exact absurd hcr (by simp)
      have hlt : st.idx v < st.idx w := by
        have h1 : st.idx v ≤ st.idx w := by rw [h.idx_v]; exact hnew
        have h2 : st.idx v ≠ st.idx w := fun e' => hne (h.g.idx_inj w v hwd h.v_dsc e'.symm)
        omega
      have := h.fi w y hcr hlt t ht
      rw [h.ht_v] at this
      exact this
    c_cases := Or.inl hcv
    root_case := fun hc => by rw [hcv] at hc; exact absurd hc (by simp)
    open_case := fun _ =>
      ⟨h.v_s, h.desc, fun x hx hle w he hp hws => h.lowb x hx hle w he (fun e => by rw [e] at he; exact he.2.2) hws,
        h.nonroot, hlow,
        fun x hx hle w he hp y hy t ht => by
          have := h.covx x hx hle w he (fun e => by rw [e] at he; exact he.2.2) y hy t ht
          rw [h.ht_v] at this
          exact this,
        fun e he => h.snd e (by rw [h.ht_v]; exact he)⟩ }

/-- The decomposition of the stack at `v`. -/
theorem LInv.root_decomp (h : LInv P st0 v (P.adj v) st) :
    ∃ A' rest, st.s = A' ++ v :: rest ∧ v ∉ A' ∧ (popUntil v st.s).1 = A' ++ [v] ∧ (popUntil v st.s).2 = rest ∧
      (∀ x ∈ A', st.idx v < st.idx x) ∧ (∀ x ∈ rest, st.idx x < st.idx v) := by
  obtain ⟨A', h1, h2, h3⟩ := popUntil_spec v st.s h.v_s
  have hs := h.g.s_sorted
  generalize hr : (popUntil v st.s).2 = rest at h3
  refine ⟨A', rest, h3, h2, h1, rfl, ?_, ?_⟩
  · rw [h3] at hs
    intro x hx
    exact (List.pairwise_append.1 hs).2.2 x hx v List.mem_cons_self
  · rw [h3] at hs
    intro x hx
    exact (List.pairwise_cons.1 (List.pairwise_append.1 hs).2.1).1 x hx

end post

section selfl

variable {P : Prob n} {st0 : NSt n} {v : Fin n} {st : NSt n}
variable (h : LInv P st0 v (P.adj v) st) (hlow : st.low v = v)

include h hlow

theorem selfl_iff : selflOf P.adj v st = true ↔ P.gr.Reaches v v := by
  obtain ⟨A', rest, hdec, hv', _, _, hA', hrest⟩ := h.root_decomp
  have hSv : P.inS v = true := h.g.dsc_inS v h.v_dsc
  constructor
  · intro hsl
    unfold selflOf at hsl
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hsl
    rcases hsl with h1 | h1
    · rw [hdec] at h1
      cases A' with
      | nil => simp at h1
      | cons x A'' =>
        simp only [List.cons_append] at h1
        have hx : InA st v x := ⟨by rw [hdec]; simp, Nat.le_of_lt (hA' x List.mem_cons_self)⟩
        have hsx := root_scc h hlow hx
        have hxv : x ≠ v := by simpa using h1
        rcases hsx with e | ⟨p1, p2⟩
        · exact absurd e.symm hxv
        · exact p1.trans p2
    · exact Digraph.Reaches.edge ⟨hSv, hSv, h1⟩
  · intro hr
    refine Classical.byContradiction fun hf => ?_
    have hf' : selflOf P.adj v st = false := by
      cases hh : selflOf P.adj v st
      · rfl
      · exact absurd hh hf
    unfold selflOf at hf'
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hf'
    obtain ⟨hf1, hf2⟩ := hf'
    have hA0 : A' = [] := by
      rw [hdec] at hf1
      cases A' with
      | nil => rfl
      | cons x A'' =>
        simp only [List.cons_append] at hf1
        have hxv : x = v := by simpa using hf1
        exact absurd (hxv ▸ List.mem_cons_self) hv'
    obtain ⟨y, hy, hyr⟩ := Digraph.reaches_iff_head.1 hr
    have hcv : st.cr v = none := ((h.g.s_mem v).1 h.v_s).2
    rcases (root_closed h hlow ⟨h.v_s, Nat.le_refl _⟩ hy).2 with h1 | h1
    · exact absurd hcv (fin_reach h.g h1 hyr)
    · have hym : y ∈ A' ++ v :: rest := by rw [← hdec]; exact h1.1
      rw [hA0] at hym
      simp only [List.nil_append, List.mem_cons] at hym
      rcases hym with e | hm
      · rw [e] at hy; exact hf2 hy.2.2
      · have := hrest y hm
        have h2 := h1.2
        omega

end selfl

end Nuutila

end

end SccReach
