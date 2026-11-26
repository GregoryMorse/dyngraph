module

public import LNF.Reducible.DfsDeletionBook

public section

/-! Graph chains: entering a pending `vc` vertex `u` removes it from `vc`, so nested graph-frame
    calls strictly decrease `|vc|`; depth fuel `n >= |vc|` therefore suffices for a graph chain. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem dEnter_vc_len (c : Cfg W) (u : W) (s : DS W) (h : u ∈ s.vc) :
    (dEnter c u s).2.vc.length < s.vc.length := by
  have e : (dEnter c u s).2.vc = s.vc.filter (fun w => decide (w ≠ u)) := by
    unfold dEnter
    by_cases h1 : s.ci0 ≤ s.pre u <;> simp [h1, h]
  rw [e]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨u, h, by simp⟩

end LNF.Reducible.DfsDel
