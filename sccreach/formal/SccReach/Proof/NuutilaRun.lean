module

public import SccReach.Proof.NuutilaLoop

/-! X03: the outer loop of `nuutila_reach_scc` and the verified oracle: `nuutila_reach_scc` meets `Oracle.Good`. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

theorem GInv.init (P : Prob n) : GInv P (NSt.init n) where
  done_false := rfl
  dsc_inS := fun u hu => by simp [NSt.init] at hu
  idx_lt := fun u hu => by simp [NSt.init] at hu
  idx_inj := fun a b ha => by simp [NSt.init] at ha
  s_nodup := List.nodup_nil
  s_sorted := List.Pairwise.nil
  s_mem := fun u => by simp [NSt.init]
  low_mem := fun u hu => by simp [NSt.init] at hu
  low_idx := fun u hu => by simp [NSt.init] at hu
  low_reach := fun u hu => by simp [NSt.init] at hu
  cr_dsc := fun x y h => by simp [NSt.init] at h
  cr_root := fun x y h => by simp [NSt.init] at h
  rt_cr := fun y h => by simp [NSt.init] at h
  cr_scc := fun y h => by simp [NSt.init] at h
  comp_eq := fun y h => by simp [NSt.init] at h
  rch_eq := fun y h => by simp [NSt.init] at h
  fin_closed := fun x w h => by simp [NSt.init] at h
  sc_rt := fun e he => by simp [NSt.init] at he

/-- Between the calls of the outer loop: a global state with empty stacks. -/
@[expose] def RI (P : Prob n) (st : NSt n) : Prop := GInv P st ∧ st.s = [] ∧ st.sc = []

/-- The early exit: the result is final and every member of `subg` is indexed. -/
@[expose] def Dn (P : Prob n) (st : NSt n) : Prop :=
  st.done = true ∧ Final P st ∧ ∀ u, P.inS u = true → st.dsc u = true

theorem runAll_done {P : Prob n} (F : Nat) {st : NSt n} (hd : Dn P st) :
    ∀ vs : List (Fin n), runAll P.adj P.inS P.slen F vs st = st
  | [] => rfl
  | v :: vs => by
    have hc : ¬ (P.inS v = true ∧ st.dsc v = false) := fun ⟨a, b⟩ => by
      have := hd.2.2 v a
      rw [b] at this
      exact absurd this (by simp)
    simp only [runAll, if_neg hc]
    exact runAll_done F hd vs

/-- A top-level call cannot stay open. -/
theorem Post.no_open {P : Prob n} {st0 st1 : NSt n} {c : Fin n} (hp : Post P st0 c st1) (hs : st0.s = []) :
    st1.cr c ≠ none := by
  intro hc
  obtain ⟨hcs, _, _, _, hlow, _, _⟩ := hp.open_case hc
  obtain ⟨X, hX, hXn⟩ := hp.ext.s_ext
  rw [hs, List.append_nil] at hX
  have hlm := hp.g.low_mem c hcs
  have hd : st1.dsc (st1.low c) = true := ((hp.g.s_mem _).1 hlm).1
  have h1 : st0.cnt ≤ st1.idx (st1.low c) := by
    have hx : st1.low c ∈ X := by rw [← hX]; exact hlm
    exact hp.ext.new_idx _ hd (hXn _ hx)
  have h2 := hp.g.low_idx c hcs
  have h3 := hp.c_idx
  exact hlow (hp.g.idx_inj (st1.low c) c hd hp.c_dsc (by omega))

theorem Final.of_RI {P : Prob n} {st : NSt n} (g : GInv P st) (hs : st.s = [])
    (hall : ∀ u, P.inS u = true → st.dsc u = true) : Final P st := by
  refine ⟨fun y hy => g.rt_inS hy, ?_, ?_, ?_, fun y t hy => g.rch_eq y hy t⟩
  · intro y z hy
    rw [g.comp_eq y hy z, g.cr_scc y hy z]
  · intro y y' hy hy' hs'
    have h3 := (g.cr_scc y hy y').2 ⟨g.rt_inS hy', hs'⟩
    rw [g.rt_cr y' hy'] at h3
    exact (Option.some.inj h3).symm
  · intro z hz
    have hd := hall z hz
    cases hc : st.cr z with
    | none =>
      have := (g.s_mem z).2 ⟨hd, hc⟩
      rw [hs] at this
      exact absurd this (by simp)
    | some y =>
      exact ⟨y, g.cr_root z y hc, (g.comp_eq y (g.cr_root z y hc) z).2 hc⟩

/-- The outer loop. -/
theorem runAll_spec {P : Prob n} {F : Nat} (hF : n ≤ F) :
    ∀ (vs : List (Fin n)) (st : NSt n), RI P st →
      Dn P (runAll P.adj P.inS P.slen F vs st) ∨
        (RI P (runAll P.adj P.inS P.slen F vs st) ∧
          ∀ u, P.inS u = true → (u ∈ vs ∨ st.dsc u = true) → (runAll P.adj P.inS P.slen F vs st).dsc u = true)
  | [], st, hri => by
    refine Or.inr ⟨hri, fun u _ hu => ?_⟩
    rcases hu with hu | hu
    · exact absurd hu (by simp)
    · exact hu
  | v :: vs, st, hri => by
    by_cases hc : P.inS v = true ∧ st.dsc v = false
    · have hl : runAll P.adj P.inS P.slen F (v :: vs) st =
          runAll P.adj P.inS P.slen F vs (visit P.adj P.inS P.slen F v st) := by
        simp only [runAll, if_pos hc]
      rw [hl]
      have hout := visit_spec F v st hri.1 hc.1 hc.2 (Nat.le_trans (undisc_le P st) hF)
      rcases hout with ⟨hdn, hp⟩ | hD
      · have hnc := hp.no_open hri.2.1
        have hcr : (visit P.adj P.inS P.slen F v st).cr v = some v := by
          rcases hp.c_cases with h0 | h0
          · exact absurd h0 hnc
          · exact h0
        obtain ⟨hs1, hsc1⟩ := hp.root_case hcr
        have hri' : RI P (visit P.adj P.inS P.slen F v st) := ⟨hp.g, by rw [hs1, hri.2.1], by rw [hsc1, hri.2.2]⟩
        rcases runAll_spec hF vs _ hri' with hD | ⟨hr, hdsc⟩
        · exact Or.inl hD
        · refine Or.inr ⟨hr, fun u hu hm => ?_⟩
          apply hdsc u hu
          rcases hm with hm | hm
          · rcases List.mem_cons.1 hm with e | hm
            · exact Or.inr (by rw [e]; exact hp.c_dsc)
            · exact Or.inl hm
          · exact Or.inr ((hp.ext.dsc_mono u hm).1)
      · rw [runAll_done F hD vs]
        exact Or.inl hD
    · have hl : runAll P.adj P.inS P.slen F (v :: vs) st = runAll P.adj P.inS P.slen F vs st := by
        simp only [runAll, if_neg hc]
      rw [hl]
      rcases runAll_spec hF vs st hri with hD | ⟨hr, hdsc⟩
      · exact Or.inl hD
      · refine Or.inr ⟨hr, fun u hu hm => ?_⟩
        apply hdsc u hu
        rcases hm with hm | hm
        · rcases List.mem_cons.1 hm with e | hm
          · refine Or.inr ?_
            rw [e]
            cases hh : st.dsc v with
            | true => rfl
            | false =>
              have hu' : P.inS v = true := by rw [e] at hu; exact hu
              exact absurd ⟨hu', hh⟩ hc
          · exact Or.inl hm
        · exact Or.inr hm

/-- The outer loop, for any order of the keys of `succ` that lists every vertex. -/
theorem runAll_final (P : Prob n) (order : List (Fin n)) (hord : ∀ u, u ∈ order) :
    Final P (runAll P.adj P.inS P.slen (n + 1) order (NSt.init n)) := by
  rcases runAll_spec (P := P) (F := n + 1) (Nat.le_succ n) order (NSt.init n)
      ⟨GInv.init P, rfl, rfl⟩ with ⟨_, hf, _⟩ | ⟨hr, hdsc⟩
  · exact hf
  · exact Final.of_RI hr.1 hr.2.1 (fun u hu => hdsc u hu (Or.inl (hord u)))

/-- The result of `nuutila_reach_scc`. -/
theorem nuutila_final (P : Prob n) (h : P.slen = sizeOf' P.inS) : Final P (nuutila P.adj P.inS) := by
  have : nuutila P.adj P.inS = runAll P.adj P.inS P.slen (n + 1) (List.finRange n) (NSt.init n) := by
    unfold nuutila; rw [h]
  rw [this]
  exact runAll_final P _ List.mem_finRange

end Nuutila

end

end SccReach
