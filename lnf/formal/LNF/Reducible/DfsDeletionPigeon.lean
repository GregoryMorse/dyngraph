module

/-! Pigeonhole for the event accounting: a duplicate-free list of naturals inside `[lo, hi)` has at
    most `hi - lo` elements. -/


public section
set_option autoImplicit false

namespace LNF.Reducible.DfsDel

theorem nodup_length_aux (n : Nat) :
    ∀ (lo : Nat) (l : List Nat), l.Nodup → (∀ x, x ∈ l → lo ≤ x ∧ x < lo + n) → l.length ≤ n := by
  induction n with
  | zero =>
    intro lo l _ hr
    cases l with
    | nil => simp
    | cons a t => have := hr a (List.mem_cons_self ..); omega
  | succ n ih =>
    intro lo l hn hr
    by_cases hm : lo ∈ l
    · have hl := List.length_erase_of_mem hm
      have h2 := ih (lo + 1) (l.erase lo) (hn.erase lo) (fun x hx => by
        have hx' := List.mem_of_mem_erase hx
        have hne : x ≠ lo := ((List.Nodup.mem_erase_iff hn).mp hx).1
        have := hr x hx'
        omega)
      have : 0 < l.length := List.length_pos_of_mem hm
      omega
    · have h2 := ih (lo + 1) l hn (fun x hx => by
        have := hr x hx
        have hne : x ≠ lo := fun e => hm (e ▸ hx)
        omega)
      omega

theorem nodup_length_le (l : List Nat) (lo hi : Nat) (hn : l.Nodup)
    (hr : ∀ x, x ∈ l → lo ≤ x ∧ x < hi) : l.length ≤ hi - lo :=
  nodup_length_aux (hi - lo) lo l hn (fun x hx => by have := hr x hx; omega)

end LNF.Reducible.DfsDel
