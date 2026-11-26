module

public import LNF.Reducible.DfsDeletionInsPos

public section

/-! The child list of the chosen parent after a relocation: `t` is placed first when the anchor is `p`
    itself, otherwise directly behind the anchor `rev(ev - 1)`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

@[expose] def relocBase (c : Cfg W) (T : TreeS W) (t : W) : TreeS W :=
  match T.pred t with
  | none => T
  | some q => removeEdge c T q t

theorem locateNext_kids_p (c : Cfg W) (s : DS W) (ev : Nat) (p : W) (k : Nat) (t : W)
    (hm : minCand c (cand c s) = some (ev, p, k, t)) :
    kidsOf c (locateNext c s).tr p =
      if s.rev (ev - 1) = p then t :: kidsOf c (relocBase c s.tr t) p
      else insAfter (kidsOf c (relocBase c s.tr t) p) (s.rev (ev - 1)) t := by
  unfold locateNext
  rw [hm]
  simp only
  by_cases hv : s.rev (ev - 1) = p
  · simp only [hv, if_true, kidsOf_addEdgeFirst]
    rfl
  · simp only [hv, if_false, kidsOf_addEdgeAfter]
    rfl

end LNF.Reducible.DfsDel
