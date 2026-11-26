module

public import Dom.Decremental.Solution

/-! `SGL-ORIG` is correct, terminates and has a polynomial pop bound (round D07, part 6).

`initSt`: every affected value is unresolved (`None`) and every affected node is on the worklist
(`changes = domAffected`).  The loop of `METHOD_SGL_ORIGINAL` pops any node, recomputes, and on a change
re-adds every other affected node (`origRd`).

* `orig_correct` -- every run that empties the worklist leaves exactly the true post-deletion dominator
  sets in the affected children (and, by `Solution`, none of them unresolved);
* `orig_total` -- such a run always exists (termination for every pop order);
* `orig_pops_le` -- every run performs at most `m (n+1)(m+1) + m` pops, `m` the number of affected nodes. -/

namespace Dom

namespace Dec

public section

variable {n : Nat}

/-- The initial state: all affected values unresolved, all affected nodes on the worklist. -/
@[expose] def initSt (idx : List (Fin n)) : WL.St (Fin n) (Option (Fin n → Prop)) :=
  ⟨fun _ => none, fun i => i ∈ idx⟩

theorem init_good (C : Ctx n) (idx : List (Fin n)) : WL.Good Le C.Fo idx (initSt idx) :=
  ⟨fun _ _ => Le.none_right _, fun _ hi hn => absurd hi hn, fun _ h => h⟩

theorem cntP_all {l : List (Fin n)} {P : Fin n → Prop} (h : ∀ i ∈ l, P i) :
    WL.cntP l P = l.length := by
  induction l with
  | nil => simp [WL.cntP]
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    simp only [WL.cntP, List.length_cons]
    simp [h1, h2]

theorem phi_init (idx : List (Fin n)) :
    WL.phi rk idx (initSt idx).val = idx.length * (n + 1) := by
  unfold WL.phi
  induction idx with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : (l.map fun i => rk ((initSt (a :: l)).val i)) = l.map fun i => rk ((initSt l).val i) := rfl
    rw [this, ih]
    show n + 1 + l.length * (n + 1) = (l.length + 1) * (n + 1)
    rw [Nat.add_mul]
    omega

theorem pot_init (idx : List (Fin n)) :
    WL.pot rk idx.length idx (initSt idx) = idx.length * (n + 1) * (idx.length + 1) + idx.length := by
  unfold WL.pot
  rw [phi_init, show WL.cntP idx (initSt idx).wl = idx.length from cntP_all (fun _ h => h)]

namespace Ctx

variable (C : Ctx n)

/-- **`SGL-ORIG` correctness.**  Every run that empties the worklist computes the true dominators of the
affected children. -/
theorem orig_correct (idx : List (Fin n)) (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup)
    {p c : Nat} {s' : WL.St (Fin n) (Option (Fin n → Prop))}
    (r : WL.Run Le C.Fo idx (origRd idx) (initSt idx) p c s') (he : ∀ i, ¬ s'.wl i) :
    ∀ w, C.Aff w → ∃ S, s'.val w = some S ∧ ∀ d, S d ↔ Dom C.G' C.r d w := by
  have S := orig_sys C idx hidx hnd
  have good := WL.good_run S (init_good C idx) r
  have hT : ∀ i ∈ idx, Le (C.Tgt i) (C.Fo C.Tgt i) := by
    intro i hi
    rw [Ctx.fo_tgt ((hidx i).mp hi)]
    exact Le.refl _
  have above := WL.above_run S C.Tgt hT (fun _ _ => Le.none_right _) r
  have fp := WL.fixed_of_empty good he
  intro w hw
  exact Ctx.fixed_eq_tgt (fun c hc => fp.1 c ((hidx c).mpr hc)) (fun c hc => fp.2 c ((hidx c).mpr hc))
    (fun c hc => above c ((hidx c).mpr hc)) hw

/-- **`SGL-ORIG` terminates for every pop order:** some run empties the worklist. -/
theorem orig_total (idx : List (Fin n)) (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup) :
    ∃ p c s', WL.Run Le C.Fo idx (origRd idx) (initSt idx) p c s' ∧ ∀ i, ¬ s'.wl i :=
  WL.exists_terminal (orig_sys C idx hidx hnd) _ (initSt idx) (init_good C idx) rfl

/-- **`SGL-ORIG` cost.**  Every run performs at most `m (n+1)(m+1) + m` pops. -/
theorem orig_pops_le (idx : List (Fin n)) (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup)
    {p c : Nat} {s' : WL.St (Fin n) (Option (Fin n → Prop))}
    (r : WL.Run Le C.Fo idx (origRd idx) (initSt idx) p c s') :
    p ≤ idx.length * (n + 1) * (idx.length + 1) + idx.length := by
  have := WL.run_bound (orig_sys C idx hidx hnd) (init_good C idx) r
  rwa [pot_init] at this

end Ctx

end

end Dec

end Dom
