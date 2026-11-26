module

public import SccReach.Proof.NuutilaInv

/-! X03: field lemmas of the steps, list lemmas for `seg`, and the algebra of `Ext`. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

section fields

variable (v w : Fin n) (st : NSt n)

@[simp] theorem discover_cnt : (discover v st).cnt = st.cnt + 1 := rfl
@[simp] theorem discover_dsc : (discover v st).dsc = upd st.dsc v true := rfl
@[simp] theorem discover_idx : (discover v st).idx = upd st.idx v st.cnt := rfl
@[simp] theorem discover_low : (discover v st).low = upd st.low v v := rfl
@[simp] theorem discover_ht : (discover v st).ht = upd st.ht v st.sc.length := rfl
@[simp] theorem discover_s : (discover v st).s = v :: st.s := rfl
@[simp] theorem discover_sc : (discover v st).sc = st.sc := rfl
@[simp] theorem discover_cr : (discover v st).cr = st.cr := rfl
@[simp] theorem discover_rt : (discover v st).rt = st.rt := rfl
@[simp] theorem discover_comp : (discover v st).comp = st.comp := rfl
@[simp] theorem discover_rch : (discover v st).rch = st.rch := rfl
@[simp] theorem discover_done : (discover v st).done = st.done := rfl

@[simp] theorem lowUpd_cnt : (lowUpd v w st).cnt = st.cnt := by unfold lowUpd; split <;> rfl
@[simp] theorem lowUpd_dsc : (lowUpd v w st).dsc = st.dsc := by unfold lowUpd; split <;> rfl
@[simp] theorem lowUpd_idx : (lowUpd v w st).idx = st.idx := by unfold lowUpd; split <;> rfl
@[simp] theorem lowUpd_ht : (lowUpd v w st).ht = st.ht := by unfold lowUpd; split <;> rfl
@[simp] theorem lowUpd_s : (lowUpd v w st).s = st.s := by unfold lowUpd; split <;> rfl
@[simp] theorem lowUpd_sc : (lowUpd v w st).sc = st.sc := by unfold lowUpd; split <;> rfl
@[simp] theorem lowUpd_cr : (lowUpd v w st).cr = st.cr := by unfold lowUpd; split <;> rfl
@[simp] theorem lowUpd_rt : (lowUpd v w st).rt = st.rt := by unfold lowUpd; split <;> rfl
@[simp] theorem lowUpd_comp : (lowUpd v w st).comp = st.comp := by unfold lowUpd; split <;> rfl
@[simp] theorem lowUpd_rch : (lowUpd v w st).rch = st.rch := by unfold lowUpd; split <;> rfl
@[simp] theorem lowUpd_done : (lowUpd v w st).done = st.done := by unfold lowUpd; split <;> rfl

theorem lowUpd_low_ne {u : Fin n} (h : u ≠ v) : (lowUpd v w st).low u = st.low u := by
  unfold lowUpd; split
  · exact upd_ne _ _ h
  · rfl

/-- After `lowUpd v w`, `lowlink[v]` is the lower of the two (by index). -/
theorem lowUpd_low_v : st.idx ((lowUpd v w st).low v) ≤ st.idx (st.low v) ∧
    st.idx ((lowUpd v w st).low v) ≤ st.idx (st.low w) ∧
    ((lowUpd v w st).low v = st.low v ∨ (lowUpd v w st).low v = st.low w) := by
  unfold lowUpd; split
  · rename_i h
    simp only [upd_same]
    exact ⟨Nat.le_of_lt h, Nat.le_refl _, by simp⟩
  · rename_i h
    exact ⟨Nat.le_refl _, Nat.le_of_not_lt h, Or.inl rfl⟩

end fields

section seglemmas

variable {sc Y : List (Fin n)} {h : Nat}

theorem seg_append (hh : h ≤ sc.length) : seg (Y ++ sc) h = Y ++ seg sc h := by
  unfold seg
  rw [List.length_append, List.take_append]
  have h1 : Y.length + sc.length - h ≥ Y.length := by omega
  have h2 : List.take (Y.length + sc.length - h) Y = Y := List.take_of_length_le h1
  rw [h2]
  congr 2
  omega

theorem seg_cons (y : Fin n) (hh : h ≤ sc.length) : seg (y :: sc) h = y :: seg sc h := by
  have := seg_append (Y := [y]) (sc := sc) hh
  simpa using this

theorem seg_self (sc : List (Fin n)) : seg sc sc.length = [] := by
  unfold seg; simp

theorem seg_zero_of_le {sc : List (Fin n)} {h : Nat} (hh : sc.length ≤ h) : seg sc h = [] := by
  unfold seg
  have : sc.length - h = 0 := by omega
  rw [this]; rfl

theorem mem_seg_of_mem_append {Y sc : List (Fin n)} {h : Nat} (hh : h ≤ sc.length) {e : Fin n}
    (he : e ∈ seg sc h) : e ∈ seg (Y ++ sc) h := by
  rw [seg_append hh]; exact List.mem_append_right _ he

theorem seg_length (sc : List (Fin n)) (h : Nat) : (seg sc h).length = sc.length - h := by
  unfold seg
  rw [List.length_take]
  omega

end seglemmas

end Nuutila

end

end SccReach
