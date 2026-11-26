module

public import SccReach.Proof.NuutilaFinal

/-! X03: the state after a component root has been popped: `GInv` and `Post`. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

/-- `Tset` of a root is reachability. -/
theorem Tset_reach {P : Prob n} {st : NSt n} (g : GInv P st) {e t : Fin n} (he : st.rt e = true)
    (ht : Tset st e t) : P.gr.ReachesRefl e t := by
  rcases ht with h1 | h1
  · have := (g.comp_eq e he t).1 h1
    have hs := ((g.cr_scc e he t).1 this).2
    exact ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 hs).1
  · exact Or.inr ((g.rch_eq e he t).1 h1)

/-- `Tset` of roots is closed under reachability. -/
theorem GInv.Tset_trans {P : Prob n} {st : NSt n} (g : GInv P st) {e e' t : Fin n} (he : st.rt e = true)
    (he' : st.rt e' = true) (h1 : Tset st e e') (h2 : Tset st e' t) : Tset st e t := by
  have r1 := Tset_reach g he h1
  have r2 := Tset_reach g he' h2
  rcases r1 with rfl | r1
  · exact h2
  · right
    exact (g.rch_eq e he t).2 (Digraph.Reaches.trans_refl r1 r2)

theorem decomp_facts {P : Prob n} {st : NSt n} (g : GInv P st) {v : Fin n} {A' rest : List (Fin n)}
    (hdec : st.s = A' ++ v :: rest) :
    (∀ x ∈ A', st.idx v < st.idx x) ∧ (∀ x ∈ rest, st.idx x < st.idx v) ∧ v ∉ A' := by
  have hs := g.s_sorted
  have hn := g.s_nodup
  rw [hdec] at hs hn
  refine ⟨fun x hx => (List.pairwise_append.1 hs).2.2 x hx v List.mem_cons_self,
    fun x hx => (List.pairwise_cons.1 (List.pairwise_append.1 hs).2.1).1 x hx, fun hm => ?_⟩
  exact (List.nodup_append.1 hn).2.2 v hm v List.mem_cons_self rfl

structure RootSpec (P : Prob n) (st0 : NSt n) (v : Fin n) (st : NSt n) (A' rest : List (Fin n)) (st3 : NSt n) :
    Prop where
  hdec : st.s = A' ++ v :: rest
  cnt : st3.cnt = st.cnt
  dsc : st3.dsc = st.dsc
  idx : st3.idx = st.idx
  low : st3.low = st.low
  ht : st3.ht = st.ht
  done : st3.done = false
  s : st3.s = rest
  sc : st3.sc = st0.sc
  cr : ∀ x, st3.cr x = if x ∈ A' ++ [v] then some v else st.cr x
  rt : ∀ y, st3.rt y = if y = v then true else st.rt y
  comp : ∀ y z, st3.comp y z = if y = v then decide (z ∈ A' ++ [v]) else st.comp y z
  rch_ne : ∀ u, u ≠ v → st3.rch u = st.rch u
  rch_v : ∀ t, st3.rch v t = true ↔ P.gr.Reaches v t

section spec

variable {P : Prob n} {st0 : NSt n} {v : Fin n} {st : NSt n} {A' rest : List (Fin n)} {st3 : NSt n}
variable (h : LInv P st0 v (P.adj v) st) (hlow : st.low v = v) (hs : RootSpec P st0 v st A' rest st3)

include h hlow hs

theorem RootSpec.mem_A {x : Fin n} : x ∈ A' ++ [v] ↔ InA st v x := by
  obtain ⟨hA', hrest, hv'⟩ := decomp_facts h.g hs.hdec
  constructor
  · intro hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨by rw [hs.hdec]; exact List.mem_append_left _ hx, Nat.le_of_lt (hA' x hx)⟩
    · have : x = v := by simpa using hx
      rw [this]; exact ⟨h.v_s, Nat.le_refl _⟩
  · rintro ⟨hx, hle⟩
    rw [hs.hdec] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ hx
    · rcases List.mem_cons.1 hx with e | hx
      · rw [e]; simp
      · have := hrest x hx
        omega

theorem RootSpec.mem_rest {x : Fin n} : x ∈ rest ↔ x ∈ st.s ∧ st.idx x < st.idx v := by
  obtain ⟨hA', hrest, hv'⟩ := decomp_facts h.g hs.hdec
  constructor
  · intro hx
    exact ⟨by rw [hs.hdec]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx), hrest x hx⟩
  · rintro ⟨hx, hlt⟩
    rw [hs.hdec] at hx
    rcases List.mem_append.1 hx with hx | hx
    · have := hA' x hx; omega
    · rcases List.mem_cons.1 hx with e | hx
      · rw [e] at hlt; omega
      · exact hx

theorem RootSpec.cr_A {x : Fin n} (hx : InA st v x) : st3.cr x = some v := by
  rw [hs.cr x, if_pos ((hs.mem_A h hlow).2 hx)]

theorem RootSpec.cr_nA {x : Fin n} (hx : ¬ InA st v x) : st3.cr x = st.cr x := by
  rw [hs.cr x, if_neg (fun hm => hx ((hs.mem_A h hlow).1 hm))]

theorem RootSpec.fin_not_A {x : Fin n} (hx : st.cr x ≠ none) : ¬ InA st v x := by
  intro hA
  have := ((h.g.s_mem x).1 hA.1).2
  exact hx this

theorem RootSpec.cr_old {x y : Fin n} (hx : st.cr x = some y) : st3.cr x = some y := by
  rw [hs.cr_nA h hlow (hs.fin_not_A h hlow (by rw [hx]; simp))]; exact hx

theorem RootSpec.rt_ne {y : Fin n} (hy : y ≠ v) : st3.rt y = st.rt y := by
  rw [hs.rt y, if_neg hy]

theorem RootSpec.comp_ne {y : Fin n} (hy : y ≠ v) : st3.comp y = st.comp y := by
  funext z; rw [hs.comp y z, if_neg hy]

theorem RootSpec.rt_v : st3.rt v = true := by rw [hs.rt v, if_pos rfl]

theorem RootSpec.not_rt_v : st.rt v = false := by
  cases hh : st.rt v with
  | false => rfl
  | true =>
    have := h.g.rt_cr v hh
    have hcv : st.cr v = none := ((h.g.s_mem v).1 h.v_s).2
    rw [hcv] at this; exact absurd this (by simp)

theorem RootSpec.ginv : GInv P st3 := by
  obtain ⟨hA', hrest, hv'⟩ := decomp_facts h.g hs.hdec
  have hcv : st.cr v = none := ((h.g.s_mem v).1 h.v_s).2
  have mA := fun x => hs.mem_A h hlow (x := x)
  have mR := fun x => hs.mem_rest h hlow (x := x)
  -- a finished vertex of the old state
  have finnA : ∀ x y, st.cr x = some y → ¬ InA st v x := fun x y hx =>
    hs.fin_not_A h hlow (by rw [hx]; simp)
  -- `cr3 w = some y` for y ≠ v comes from the old state
  have cr3_old : ∀ w y, y ≠ v → (st3.cr w = some y ↔ st.cr w = some y) := by
    intro w y hy
    constructor
    · intro hw
      by_cases hA : InA st v w
      · rw [hs.cr_A h hlow hA] at hw
        exact absurd (Option.some.inj hw).symm hy
      · rw [hs.cr_nA h hlow hA] at hw; exact hw
    · intro hw; exact hs.cr_old h hlow hw
  have cr3_v : ∀ w, st3.cr w = some v ↔ InA st v w := by
    intro w
    constructor
    · intro hw
      by_cases hA : InA st v w
      · exact hA
      · rw [hs.cr_nA h hlow hA] at hw
        have hr : st.rt v = true := h.g.cr_root w v hw
        rw [RootSpec.not_rt_v h hlow hs] at hr
        exact absurd hr (by simp)
    · intro hA; exact hs.cr_A h hlow hA
  have cr3_none : ∀ w, st3.cr w = none ↔ (¬ InA st v w ∧ st.cr w = none) := by
    intro w
    by_cases hA : InA st v w
    · rw [hs.cr_A h hlow hA]
      simp [hA]
    · rw [hs.cr_nA h hlow hA]
      simp [hA]
  exact
  { done_false := hs.done
    dsc_inS := fun u hu => h.g.dsc_inS u (by rw [hs.dsc] at hu; exact hu)
    idx_lt := fun u hu => by
      rw [hs.dsc] at hu; rw [hs.idx, hs.cnt]; exact h.g.idx_lt u hu
    idx_inj := fun a b ha hb hab => by
      rw [hs.dsc] at ha hb; rw [hs.idx] at hab; exact h.g.idx_inj a b ha hb hab
    s_nodup := by
      have hn := h.g.s_nodup
      rw [hs.hdec] at hn
      rw [hs.s]
      exact (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).2
    s_sorted := by
      have hso := h.g.s_sorted
      rw [hs.hdec] at hso
      rw [hs.s, hs.idx]
      exact (List.pairwise_cons.1 (List.pairwise_append.1 hso).2.1).2
    s_mem := fun u => by
      rw [hs.s, hs.dsc, cr3_none u, mR u, h.g.s_mem u]
      constructor
      · rintro ⟨⟨hd, hc⟩, hlt⟩
        exact ⟨hd, fun hA => absurd hA.2 (by omega), hc⟩
      · rintro ⟨hd, hnA, hc⟩
        have hus := (h.g.s_mem u).2 ⟨hd, hc⟩
        exact ⟨⟨hd, hc⟩, Nat.lt_of_not_le (fun hle => hnA ⟨hus, hle⟩)⟩
    low_mem := fun u hu => by
      have hu' : u ∈ rest := by rw [← hs.s]; exact hu
      have hus := (mR u).1 hu'
      rw [hs.low, hs.s]
      exact (mR _).2 ⟨h.g.low_mem u hus.1, Nat.lt_of_le_of_lt (h.g.low_idx u hus.1) hus.2⟩
    low_idx := fun u hu => by
      have hu' : u ∈ rest := by rw [← hs.s]; exact hu
      have hus := (mR u).1 hu'
      rw [hs.idx, hs.low]
      exact h.g.low_idx u hus.1
    low_reach := fun u hu => by
      have hu' : u ∈ rest := by rw [← hs.s]; exact hu
      have hus := (mR u).1 hu'
      rw [hs.low]
      exact h.g.low_reach u hus.1
    cr_dsc := fun x y hxy => by
      rw [hs.dsc]
      by_cases hA : InA st v x
      · exact ((h.g.s_mem x).1 hA.1).1
      · rw [hs.cr_nA h hlow hA] at hxy
        exact h.g.cr_dsc x y hxy
    cr_root := fun x y hxy => by
      by_cases hA : InA st v x
      · rw [hs.cr_A h hlow hA] at hxy
        have : v = y := Option.some.inj hxy
        rw [← this]; exact RootSpec.rt_v h hlow hs
      · rw [hs.cr_nA h hlow hA] at hxy
        have hr := h.g.cr_root x y hxy
        by_cases e : y = v
        · rw [e]; exact RootSpec.rt_v h hlow hs
        · rw [hs.rt_ne h hlow e]; exact hr
    rt_cr := fun y hy => by
      by_cases e : y = v
      · rw [e]; exact hs.cr_A h hlow ⟨h.v_s, Nat.le_refl _⟩
      · rw [hs.rt_ne h hlow e] at hy
        exact hs.cr_old h hlow (h.g.rt_cr y hy)
    cr_scc := fun y hy z => by
      by_cases e : y = v
      · rw [e, cr3_v z]
        constructor
        · intro hA
          exact ⟨h.g.dsc_inS z ((h.g.s_mem z).1 hA.1).1, root_scc h hlow hA⟩
        · intro hz
          exact root_maximal h hlow hz.2
      · rw [hs.rt_ne h hlow e] at hy
        rw [cr3_old z y e]
        exact h.g.cr_scc y hy z
    comp_eq := fun y hy z => by
      by_cases e : y = v
      · rw [e, hs.comp v z, if_pos rfl, cr3_v z]
        simp only [decide_eq_true_eq]
        exact mA z
      · rw [hs.rt_ne h hlow e] at hy
        rw [hs.comp y z, if_neg e, cr3_old z y e]
        exact h.g.comp_eq y hy z
    rch_eq := fun y hy t => by
      by_cases e : y = v
      · rw [e]; exact hs.rch_v t
      · rw [hs.rt_ne h hlow e] at hy
        rw [hs.rch_ne y e]
        exact h.g.rch_eq y hy t
    fin_closed := fun x w hx he => by
      intro hnone
      have hn := (cr3_none w).1 hnone
      by_cases hA : InA st v x
      · rcases (root_closed h hlow hA he).2 with h1 | h1
        · exact h1 hn.2
        · exact hn.1 h1
      · rw [hs.cr_nA h hlow hA] at hx
        exact h.g.fin_closed x w hx he hn.2
    sc_rt := fun e he => by
      rw [hs.sc] at he
      obtain ⟨Y, hY⟩ := h.ext.sc_ext
      have he' : e ∈ st.sc := by rw [hY]; exact List.mem_append_right _ he
      have hr := h.g.sc_rt e he'
      by_cases e' : e = v
      · rw [e']; exact RootSpec.rt_v h hlow hs
      · rw [hs.rt_ne h hlow e']; exact hr }

end spec

end Nuutila

end

end SccReach
