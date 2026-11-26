module

public import LNF.Reducible.DfsDeletionWalkP
public import LNF.Reducible.DfsDeletionOld

public section

/-! The walk's input assumptions (`WHyp`: the legal old state restricted to what the walk reads) and the
    two structural side conditions of `walkW_proj`: kids of non-`C` vertices other than `y` are outside
    `C`, and every pruned old kid list is the kids before `[a y, b y]` followed by the kids after it. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

/-- old-state facts the walk relies on (`C = T(y)` given as its preorder list `cl`) -/
structure WHyp (c : Cfg W) (I : WIn W) : Prop where
  old : OldD c I.T0 I.a I.b
  cl_iff : ∀ z, z ∈ I.cl ↔ Desc I.a I.b c.y z
  cl_sorted : I.cl.Pairwise (fun v w => I.a v < I.a w)
  y_root : c.y ≠ c.root
  /-- entries and exits never share a time -/
  abne : ∀ v w, I.a v ≠ I.b w
  /-- the old numbering has no forward-cross edge (edges of the new graph are old edges) -/
  nofwd : ∀ u v, v ∈ c.gsucc u → ¬ I.b u < I.a v
  /-- old tree edges other than `(x,y)` are edges of the new graph -/
  tree_edges : ∀ q k, k ∈ kidsOf c I.T0 q → q ≠ c.root → k ≠ c.y → k ∈ c.gsucc q

theorem inCW_iff (c : Cfg W) (I : WIn W) (H : WHyp c I) (z : W) :
    inCW I z = true ↔ Desc I.a I.b c.y z := by
  unfold inCW; rw [decide_eq_true_iff]; exact H.cl_iff z

/-- kids of a non-`C` vertex, other than `y`, are not in `C` -/
theorem kid_notC (c : Cfg W) (I : WIn W) (H : WHyp c I) (q : W) (hq : inCW I q = false)
    (k : W) (hk : k ∈ kidsOf c I.T0 q) (hky : k ≠ c.y) : inCW I k = false := by
  cases hc : inCW I k with
  | false => rfl
  | true =>
    have hd := (inCW_iff c I H k).mp hc
    have hp := H.old.twf.pred q k hk
    have := H.old.inner k q c.y hp (Ne.symm hky) hd.1 hd.2
    have hq' : inCW I q = true := (inCW_iff c I H q).mpr this
    rw [hq] at hq'; exact absurd hq' (by simp)

/-- a non-`C` vertex other than `y` starts before `a y` or after `b y` -/
theorem notC_split (c : Cfg W) (I : WIn W) (H : WHyp c I) (k : W) (hk : inCW I k = false) :
    I.a k < I.a c.y ∨ I.b c.y < I.a k := by
  have hnd : ¬ Desc I.a I.b c.y k := by
    intro hd; have := (inCW_iff c I H k).mpr hd; rw [hk] at this; exact absurd this (by simp)
  have hab := H.old.ab k
  have hay := H.old.ab c.y
  rcases H.old.lam k c.y with h | h | h | h
  · -- k contains y
    by_cases he : I.a k = I.a c.y
    · have := H.old.ainj _ _ he
      subst this
      exact absurd ⟨Nat.le_refl _, Nat.le_refl _⟩ hnd
    · left; omega
  · exact absurd ⟨h.1, h.2⟩ hnd
  · left; omega
  · right; omega

/-- a list sorted by `a` whose elements lie below `t` or above `t'` (`t <= t'`) splits at the gap -/
theorem filter_gap (a : W → Nat) (t t' : Nat) (htt : t ≤ t') :
    ∀ (l : List W), l.Pairwise (fun v w => a v < a w) → (∀ v ∈ l, a v < t ∨ t' < a v) →
      l.filter (fun k => decide (a k < t)) ++ l.filter (fun k => decide (t' < a k)) = l := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons v l ih =>
    intro hs hv
    have hs' := List.pairwise_cons.mp hs
    rcases hv v List.mem_cons_self with h | h
    · have h2 : ¬ t' < a v := by omega
      simp only [List.filter_cons, h, h2, decide_true, decide_false, if_true, Bool.false_eq_true, if_false,
        List.cons_append]
      rw [ih hs'.2 (fun w hw => hv w (List.mem_cons_of_mem _ hw))]
    · have h2 : ¬ a v < t := by omega
      have hp : l.filter (fun k => decide (a k < t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro w hw
        have := hs'.1 w hw
        simp; omega
      have hq : l.filter (fun k => decide (t' < a k)) = l := by
        rw [List.filter_eq_self]
        intro w hw
        have := hs'.1 w hw
        simp; omega
      simp only [List.filter_cons, h, h2, decide_true, decide_false, if_true, Bool.false_eq_true, if_false,
        hp, hq, List.nil_append]

/-- the split side condition of `walkW_proj` holds at every non-`C` vertex -/
theorem splitOK_of (c : Cfg W) (I : WIn W) (H : WHyp c I) (q : W) (hq : inCW I q = false) :
    SplitOK c I q := by
  unfold SplitOK kidsBefore kidsAfter
  apply filter_gap I.a (I.a c.y) (I.b c.y) (Nat.le_of_lt (H.old.ab c.y))
  · exact List.Pairwise.filter _ (H.old.sorted q)
  · intro v hv
    have hv' := List.mem_filter.mp hv
    exact notC_split c I H v (kid_notC c I H q hq v hv'.1 (by simpa using hv'.2))

/-- `walkW_proj` under the old-state hypotheses -/
theorem walkW_proj_of (c : Cfg W) (I : WIn W) (H : WHyp c I) (nb n : Nat) (q : W) (M : List W)
    (hq : inCW I q = false) :
    (walkW c I nb n q M).1.filter (notCEv I) = ptour c I n q :=
  walkW_proj c I nb (fun q hq k hk hky => kid_notC c I H q hq k hk hky) (fun q hq => splitOK_of c I H q hq)
    n q M hq

end LNF.Reducible.DfsDel
