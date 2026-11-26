module

public import Dom.Decremental.System

/-! The true solution is a fixed point (round D07, part 4).

`Tgt` assigns to every affected child its true dominator set in the graph after the deletion.  The key
facts: the term of every reachable predecessor evaluated at `Tgt` is its true dominator set (`ext_tgt`, from
`dom_sub` and `dom_static`), hence `Fo Tgt = Tgt` (`fo_tgt`, from the dataflow equation `dom_eq`). -/

namespace Dom

namespace Dec

public section

variable {n : Nat}

/-- `none` read as the full set. -/
@[expose] def toSet : Option (Fin n → Prop) → Fin n → Prop
  | none => fun _ => True
  | some s => s

/-- A child of `z` is not the root. -/
theorem kid_ne_root {G : Graph n} {r z c : Fin n} (h : IDom G r z c) : c ≠ r := by
  intro hc
  have hzr : z = r := dom_root_eq (hc ▸ h.2.1)
  exact h.1 (hzr.trans hc.symm)

namespace Ctx

variable {C : Ctx n}

/-- The true dominator sets after the deletion. -/
@[expose] def Tgt (C : Ctx n) : Fin n → Option (Fin n → Prop) := fun w => some (fun d => Dom C.G' C.r d w)

theorem reachG_of_G' {q : Fin n} (h : Reach C.G' C.r q) : Reach C.G C.r q := by
  obtain ⟨k, p⟩ := h
  exact ⟨k, p.graph_mono (fun _ _ e => C.hsub _ _ e)⟩

theorem reachG'_of_G {q : Fin n} (h : Reach C.G C.r q) : Reach C.G' C.r q := C.hreach q h

theorem top_none_ns {q : Fin n} (h : C.top q = none) :
    ∀ c, C.Aff c → IDom C.G C.r C.z c → ¬ Dom C.G C.r c q := by
  intro c ha _ hd
  have := (C.top_spec q c).mpr ⟨ha, hd⟩
  rw [h] at this
  cases this

theorem top_root : C.top C.r = none := by
  cases h : C.top C.r with
  | none => rfl
  | some c =>
    exfalso
    have hh := (C.top_spec _ c).mp h
    exact kid_ne_root (C.hAff c hh.1) (dom_root_eq hh.2)

theorem res_tgt (q : Fin n) : C.Res C.Tgt q := by
  unfold Ctx.Res
  cases C.top q with
  | none => trivial
  | some c => exact Option.some_ne_none _

/-- **The term of a predecessor, at the true solution, is its true dominator set.** -/
theorem ext_tgt {q d : Fin n} (hq : Reach C.G' C.r q) : C.Ext C.Tgt q d ↔ Dom C.G' C.r d q := by
  unfold Ctx.Ext
  cases hqt : C.top q with
  | none =>
    exact (C.hstatic q d (reachG_of_G' hq) (top_none_ns hqt)).symm
  | some c =>
    obtain ⟨hAc, hcq⟩ := (C.top_spec q c).mp hqt
    have hk := C.hAff c hAc
    have hs := C.hblock c q d hk hcq hq
    dsimp only
    rw [hs]
    constructor
    · rintro (h | ⟨s, hs', hsd⟩)
      · exact Or.inr h
      · have := Option.some.inj hs'
        subst this
        exact Or.inl hsd
    · rintro (h | h)
      · exact Or.inr ⟨_, rfl, h⟩
      · exact Or.inl h

/-- **`Tgt` is a fixed point of the equation operator.** -/
theorem fo_tgt {w : Fin n} (hw : C.Aff w) : C.Fo C.Tgt w = C.Tgt w := by
  have hk := C.hAff w hw
  have hrw : Reach C.G' C.r w := reachG'_of_G hk.2.1.reach
  have hwr : w ≠ C.r := kid_ne_root hk
  obtain ⟨q0, e0, hq0⟩ := exists_pred hrw hwr
  have hex : ∃ q, C.Pred w q ∧ C.Res C.Tgt q := ⟨q0, ⟨e0, hq0⟩, res_tgt q0⟩
  unfold Ctx.Fo
  simp only [hex, ↓reduceIte]
  unfold Ctx.Tgt
  congr 1
  funext d
  apply propext
  constructor
  · rintro (rfl | h)
    · exact dom_self hrw
    · exact (dom_eq hwr hrw).mpr (Or.inr fun p e hp =>
        (ext_tgt hp).mp (h p ⟨e, hp⟩ (res_tgt p)))
  · intro h
    rcases (dom_eq hwr hrw).mp h with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr fun q hq _ => (ext_tgt hq.2).mpr (h2 q hq.1 hq.2)

end Ctx

end

end Dec

end Dom
