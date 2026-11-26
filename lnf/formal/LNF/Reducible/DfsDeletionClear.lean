module

public import LNF.Reducible.DfsDeletionSemantics

public section

/-! The graph-frame clearing loop `for x in succ[u]: remove_edge(u, x)` mutates the list it iterates,
    so exactly the elements at even positions are removed: the survivors are the odd-indexed
    children (`keepAlt`).  Characterization used by the stale-pointer / final-tree arguments. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

/-- the odd-indexed elements -/
def keepAlt : List W → List W
  | [] => []
  | [_] => []
  | _ :: y :: l => y :: keepAlt l

omit [DecidableEq W] in
theorem keepAlt_length (l : List W) : (keepAlt l).length ≤ l.length := by
  induction l using keepAlt.induct with
  | case1 => simp [keepAlt]
  | case2 _ => simp [keepAlt]
  | case3 x y l ih => simp only [keepAlt, List.length_cons]; omega

theorem succ_removeEdge_self (c : Cfg W) (T : TreeS W) (u x : W) (hu : u ≠ c.root) :
    (removeEdge c T u x).succ u = (T.succ u).erase x := by
  unfold removeEdge upd
  simp [hu]

/-- the survivors of the clearing loop are the odd-indexed children -/
theorem clearLoop_succ (c : Cfg W) (u : W) (hu : u ≠ c.root) :
    ∀ (k : Nat) (P R : List W) (T : TreeS W), T.succ u = P ++ R → (P ++ R).Nodup → R.length ≤ k →
      (clearLoop c u k P.length T).succ u = P ++ keepAlt R := by
  intro k
  induction k with
  | zero =>
    intro P R T h hn hk
    have : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    unfold clearLoop
    simp [keepAlt, h]
  | succ k ih =>
    intro P R T h hn hk
    unfold clearLoop
    cases R with
    | nil =>
      have : (T.succ u)[P.length]? = none := by
        rw [h]; simp
      rw [this]; simp [keepAlt, h]
    | cons x R' =>
      have hx : (T.succ u)[P.length]? = some x := by
        rw [h]; simp
      rw [hx]
      simp only
      have hnp : x ∉ P := by
        intro hm
        have := List.nodup_append.mp hn
        exact this.2.2 x hm x List.mem_cons_self rfl
      have herase : (P ++ x :: R').erase x = P ++ R' := by
        rw [List.erase_append_right _ hnp]; simp
      have hs : (removeEdge c T u x).succ u = P ++ R' := by
        rw [succ_removeEdge_self c T u x hu, h, herase]
      cases R' with
      | nil =>
        have e : (clearLoop c u k (P.length + 1) (removeEdge c T u x)) = removeEdge c T u x := by
          cases k with
          | zero => rfl
          | succ k =>
            unfold clearLoop
            have : ((removeEdge c T u x).succ u)[P.length + 1]? = none := by
              rw [hs]; simp
            rw [this]
        rw [e, hs]; simp [keepAlt]
      | cons y R'' =>
        have hP : P ++ y :: R'' = (P ++ [y]) ++ R'' := by simp
        have hn' : ((P ++ [y]) ++ R'').Nodup := by
          rw [← hP]
          have : (P ++ x :: y :: R'').Nodup := hn
          exact (List.nodup_append.mpr (by
            have h1 := List.nodup_append.mp this
            have h2 := List.nodup_cons.mp h1.2.1
            refine ⟨h1.1, h2.2, ?_⟩
            intro a ha b hb
            have := h1.2.2 a ha b (List.mem_cons_of_mem _ hb)
            exact this))
        have := ih (P ++ [y]) R'' (removeEdge c T u x) (by rw [hs]; exact hP) hn'
          (by simp at hk; omega)
        have hl : (P ++ [y]).length = P.length + 1 := by simp
        rw [hl] at this
        rw [this]
        simp [keepAlt]

theorem clearLoop_succ_all (c : Cfg W) (u : W) (hu : u ≠ c.root) (T : TreeS W) (hn : (T.succ u).Nodup)
    (k : Nat) (hk : (T.succ u).length ≤ k) :
    (clearLoop c u k 0 T).succ u = keepAlt (T.succ u) := by
  have := clearLoop_succ c u hu k [] (T.succ u) T (by simp) (by simpa using hn) hk
  simpa using this

/-- entering a pending `vc` vertex leaves it with the odd-indexed old children -/
theorem dEnter_succ_self (c : Cfg W) (u : W) (s : DS W) (hu : u ≠ c.root) (hv : u ∈ s.vc)
    (hn : (s.tr.succ u).Nodup) : (dEnter c u s).2.tr.succ u = keepAlt (s.tr.succ u) := by
  unfold dEnter
  have h1 : s.ci0 ≤ s.pre u ∨ u ∈ s.vc := Or.inr hv
  simp [h1, hv]
  exact clearLoop_succ_all c u hu s.tr hn _ (Nat.le_refl _)

end LNF.Reducible.DfsDel
