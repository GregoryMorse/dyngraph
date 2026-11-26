module

import LNF.Reducible.DfsDeletionPigeon
import LNF.Reducible.DfsDeletionDense

public section

/-! The event map of the log: a pre stamp is the old event `a w`, a post stamp the old event `b w`.
    On a duplicate-free log it is injective, so any filtered part of the log whose events lie in
    `[lo, hi)` has at most `hi - lo` entries. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u}

def evOf (a b : W → Nat) (e : W × Bool) : Nat := if e.2 then b e.1 else a e.1

theorem evOf_inj (a b : W → Nat) (ainj : ∀ v w, a v = a w → v = w)
    (binj : ∀ v w, b v = b w → v = w) (hX : ∀ v w, a v ≠ b w) (e f : W × Bool)
    (h : evOf a b e = evOf a b f) : e = f := by
  obtain ⟨v, bv⟩ := e
  obtain ⟨w, bw⟩ := f
  cases bv <;> cases bw <;> simp only [evOf, Bool.false_eq_true, if_false, if_true] at h
  · rw [ainj v w h]
  · exact absurd h (hX v w)
  · exact absurd h.symm (hX w v)
  · rw [binj v w h]

theorem log_count (a b : W → Nat) (ainj : ∀ v w, a v = a w → v = w)
    (binj : ∀ v w, b v = b w → v = w) (hX : ∀ v w, a v ≠ b w) (lg : List (W × Bool))
    (hn : lg.Nodup) (P : W × Bool → Bool) (lo hi : Nat)
    (hr : ∀ e, e ∈ lg → P e = true → lo ≤ evOf a b e ∧ evOf a b e < hi) :
    (lg.filter P).length ≤ hi - lo := by
  have h1 : (lg.filter P).Nodup := hn.filter P
  have h2 : ((lg.filter P).map (evOf a b)).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun {x y} hxy hfe =>
      hxy (evOf_inj a b ainj binj hX x y hfe)) h1)
  have h3 := nodup_length_le _ lo hi h2 (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨he1, he2⟩ := List.mem_filter.mp he
    exact hr e he1 he2)
  simpa using h3

end LNF.Reducible.DfsDel
