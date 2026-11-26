module

public import Dom.Basic.Dominance

/-! The dominator dataflow equations (round D07, part 2).

For `v ≠ r`: `d` dominates `v` iff `d = v` or `d` dominates every reachable predecessor of `v`
(`dom_eq`): the dominator sets are a fixed point of
`Dom(v) = {v} ∪ ⋂_{p ∈ pred v, reachable} Dom(p)`, `Dom(r) = {r}`.

Conversely any assignment `val` that is *consistent* with the equations (`val r ⊆ {r}` and
`val v ⊆ {v} ∪ ⋂ val p`) lies below the true dominators (`val_le_dom`): the dominators are the
**greatest** fixed point.  Together these are the correctness core of every iterative variant. -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r d v w : Fin n}

/-- **Fixed-point equation.** -/
theorem dom_eq (hv : v ≠ r) (hr : Reach G r v) :
    Dom G r d v ↔ d = v ∨ ∀ p, G p v → Reach G r p → Dom G r d p := by
  constructor
  · intro h
    by_cases hdv : d = v
    · exact Or.inl hdv
    · refine Or.inr fun p e hp => ⟨hp, fun ⟨k, q⟩ => h.2 ⟨k + 1, PthL.step q e (Ne.symm hdv)⟩⟩
  · intro h
    rcases h with rfl | h
    · exact dom_self hr
    · refine ⟨hr, fun ⟨k, q⟩ => ?_⟩
      cases q with
      | refl _ => exact hv rfl
      | step q' e s =>
        rename_i p0 _
        exact (h p0 e ⟨_, q'.mono fun _ _ => trivial⟩).2 ⟨_, q'⟩

/-- The dominators of the root. -/
theorem dom_root_iff (hr : Reach G r v) : Dom G r d r ↔ d = r := by
  constructor
  · intro h
    by_cases hd : d = r
    · exact hd
    · exact absurd ⟨0, PthL.refl (Ne.symm hd)⟩ h.2
  · intro h; subst h; exact dom_self ⟨0, PthL.refl trivial⟩

/-- Only the root dominates the root. -/
theorem dom_root_eq (h : Dom G r d r) : d = r := (dom_root_iff h.1).mp h

/-- A reachable vertex other than the root has a reachable predecessor. -/
theorem exists_pred (h : Reach G r v) (hv : v ≠ r) : ∃ q, G q v ∧ Reach G r q := by
  obtain ⟨k, p⟩ := h
  cases p with
  | refl _ => exact absurd rfl hv
  | step p' e s =>
    rename_i q0 _
    exact ⟨q0, e, _, p'.mono fun _ _ => trivial⟩

/-- **Greatest fixed point.**  An assignment consistent with the dataflow equations lies below the true
dominators of every reachable vertex. -/
theorem val_le_dom (val : Fin n → Fin n → Prop)
    (hroot : ∀ d, val r d → d = r)
    (hstep : ∀ v, v ≠ r → Reach G r v → ∀ d, val v d → d = v ∨ ∀ p, G p v → Reach G r p → val p d)
    (hv : Reach G r v) (hd : val v d) : Dom G r d v := by
  refine ⟨hv, fun ⟨k, q⟩ => ?_⟩
  have key : ∀ k (w : Fin n), PthL G (fun t => t ≠ d) r w k → val w d → False := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro w q hw
      cases q with
      | refl s => exact s (hroot _ hw).symm
      | step q' e s =>
        rename_i p0 k0
        by_cases hwr : w = r
        · subst hwr; exact s (hroot _ hw).symm
        · have hrw : Reach G r w := ⟨_, (PthL.step q' e s).mono fun _ _ => trivial⟩
          rcases hstep w hwr hrw d hw with h | h
          · exact s h.symm
          · exact ih k0 (by omega) p0 q' (h p0 e ⟨_, q'.mono fun _ _ => trivial⟩)
  exact key k v q hd

end

end Dom
