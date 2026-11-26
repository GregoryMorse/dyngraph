module

public import LNF.Reducible.DfsDeletionWalk

public section

/-! The `P`-skeleton of the oracle walk (`DFS_DELETION_PROOF.md` W2): blocks emit only `C`-events, so
    deleting the `C`-events from `walkW q` leaves `ptour q`, the old Euler tour of `q` with the subtree
    of `y` pruned (kids in old order).  Hypotheses: `q` and its pruned old descendants are outside `C`,
    and every pruned kid list splits into the kids before `[a y, b y]` followed by the kids after it. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

/-- concatenate `rec` over a list -/
@[expose] def catL (rec : W → List (W × Bool)) : List W → List (W × Bool)
  | [] => []
  | v :: l => rec v ++ catL rec l

/-- the old Euler tour of `q` with `y` (and so `T(y)`) pruned; kids in old list order -/
@[expose] def ptour (c : Cfg W) (I : WIn W) : Nat → W → List (W × Bool)
  | 0, _ => []
  | n + 1, q => (q, false) :: (catL (ptour c I n) ((kidsOf c I.T0 q).filter (fun k => decide (k ≠ c.y))) ++ [(q, true)])

/-- `C`-membership test on events -/
@[expose] def notCEv (I : WIn W) (e : W × Bool) : Bool := !(inCW I e.1)

theorem catL_append (rec : W → List (W × Bool)) (l1 l2 : List W) :
    catL rec (l1 ++ l2) = catL rec l1 ++ catL rec l2 := by
  induction l1 with
  | nil => rfl
  | cons v l ih => simp only [List.cons_append, catL, ih, List.append_assoc]

/-- events of the graph-search loop over `blockW` are `C`-events -/
theorem blockW_events (c : Cfg W) (inC : W → Bool) :
    ∀ (n : Nat) (z : W) (M : List W), ∀ e ∈ (blockW c inC n z M).1, e.1 = z ∨ inC e.1 = true := by
  intro n
  induction n with
  | zero => intro z M e he; simp [blockW] at he
  | succ n ih =>
    intro z M e he
    have key : ∀ (l M' : List W), ∀ e ∈ (blkL inC (blockW c inC n) l M').1, inC e.1 = true := by
      intro l
      induction l with
      | nil => intro M' e he; simp [blkL] at he
      | cons v l ihl =>
        intro M' e he
        unfold blkL at he
        split at he
        · rename_i hc
          rcases List.mem_append.mp he with h | h
          · rcases ih v M' e h with h1 | h1
            · rw [h1]; exact hc.1
            · exact h1
          · exact ihl _ e h
        · exact ihl M' e he
    simp only [blockW] at he
    rcases List.mem_cons.mp he with h | h
    · left; rw [h]
    · rcases List.mem_append.mp h with h | h
      · right; exact key _ _ e h
      · left; simp at h; rw [h]

theorem blkL_events (c : Cfg W) (inC : W → Bool) (nb : Nat) :
    ∀ (l M : List W), ∀ e ∈ (blkL inC (blockW c inC nb) l M).1, inC e.1 = true := by
  intro l
  induction l with
  | nil => intro M e he; simp [blkL] at he
  | cons v l ihl =>
    intro M e he
    unfold blkL at he
    split at he
    · rename_i hc
      rcases List.mem_append.mp he with h | h
      · rcases blockW_events c inC nb v M e h with h1 | h1
        · rw [h1]; exact hc.1
        · exact h1
      · exact ihl _ e h
    · exact ihl M e he

theorem filter_blkL (c : Cfg W) (I : WIn W) (nb : Nat) (l M : List W) :
    (blkL (inCW I) (blockW c (inCW I) nb) l M).1.filter (notCEv I) = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he
  have := blkL_events c (inCW I) nb l M e he
  simp [notCEv, this]

/-- the pruned-kid split: before-kids followed by after-kids are all the kids but `y`, in order -/
@[expose] def SplitOK (c : Cfg W) (I : WIn W) (q : W) : Prop :=
  kidsBefore c I q ++ kidsAfter c I q = (kidsOf c I.T0 q).filter (fun k => decide (k ≠ c.y))

/-- `P`-projection of the walk: the old tour with `T(y)` pruned -/
theorem walkW_proj (c : Cfg W) (I : WIn W) (nb : Nat)
    (hP : ∀ q, inCW I q = false → ∀ k ∈ kidsOf c I.T0 q, k ≠ c.y → inCW I k = false)
    (hS : ∀ q, inCW I q = false → SplitOK c I q) :
    ∀ (n : Nat) (q : W) (M : List W), inCW I q = false →
      (walkW c I nb n q M).1.filter (notCEv I) = ptour c I n q := by
  intro n
  induction n with
  | zero => intro q M _; rfl
  | succ n ih =>
    intro q M hq
    have hseq : ∀ (l : List W), (∀ k ∈ l, inCW I k = false) → ∀ (M' : List W),
        (seqL (walkW c I nb n) l M').1.filter (notCEv I) = catL (ptour c I n) l := by
      intro l
      induction l with
      | nil => intro _ M'; rfl
      | cons v l ihl =>
        intro hl M'
        simp only [seqL, catL, List.filter_append]
        rw [ih v M' (hl v List.mem_cons_self), ihl (fun k hk => hl k (List.mem_cons_of_mem _ hk))]
    have hkb : ∀ k ∈ kidsBefore c I q, inCW I k = false := by
      intro k hk
      have hk' : k ∈ (kidsOf c I.T0 q).filter (fun k => decide (k ≠ c.y)) := (List.mem_filter.mp hk).1
      have := List.mem_filter.mp hk'
      exact hP q hq k this.1 (by simpa using this.2)
    have hka : ∀ k ∈ kidsAfter c I q, inCW I k = false := by
      intro k hk
      have hk' : k ∈ (kidsOf c I.T0 q).filter (fun k => decide (k ≠ c.y)) := (List.mem_filter.mp hk).1
      have := List.mem_filter.mp hk'
      exact hP q hq k this.1 (by simpa using this.2)
    have hq' : notCEv I (q, false) = true := by simp [notCEv, hq]
    have hq'' : notCEv I (q, true) = true := by simp [notCEv, hq]
    simp only [walkW, ptour, List.filter_cons, List.filter_append, List.filter_nil, hq', hq'', if_true,
      hseq _ hkb, hseq _ hka, filter_blkL]
    rw [← hS q hq, catL_append]
    simp

end LNF.Reducible.DfsDel
