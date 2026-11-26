module
public import RecordedSubtree

@[expose] public section

/-! Every recorded pop has its own selected vertex as its direct left
child. This shape is derived from the recording operations and survives
history equivalence; it is not an input assumption about a certificate. -/
namespace DynamicLexBFS.PopValidity
open History
variable {α : Type}

def Valid : Tree α → Prop
  | .cell _ | .done _ _ => True
  | .branch (.pop v) t _ l r => l = .done v t ∧ Valid r
  | .branch .root _ _ l r | .branch (.hit _) _ _ l r => Valid l ∧ Valid r

theorem refine_valid (p : α) (t : Nat) (A : α → Bool) (h : Tree α)
    (hv : Valid h) : Valid (refine p t A h) := by
  induction h with
  | cell C =>
    by_cases he : C.filter A = [] <;> simp [refine, MemberLists.record, embed, he, Valid]
  | done v s => trivial
  | branch k s cache l r ihl ihr =>
    cases k with
    | root => exact ⟨ihl hv.1, ihr hv.2⟩
    | hit v => exact ⟨ihl hv.1, ihr hv.2⟩
    | pop v =>
      obtain ⟨hl, hr⟩ := hv
      simp only [refine, Valid, hl]
      exact ⟨True.intro, ihr hr⟩

theorem pop_valid [DecidableEq α] (v : α) (t : Nat) (h : Tree α)
    (hv : Valid h) : Valid (pop v t h) := by
  induction h with
  | cell C => simp only [pop]; split <;> (try split) <;> simp [Valid]
  | done w s => trivial
  | branch k s cache l r ihl ihr =>
    cases k with
    | root => exact ⟨ihl hv.1, ihr hv.2⟩
    | hit w => exact ⟨ihl hv.1, ihr hv.2⟩
    | pop w =>
      obtain ⟨hl, hr⟩ := hv
      simp only [pop, Valid, hl]
      exact ⟨True.intro, ihr hr⟩

theorem step_valid [DecidableEq α] (E : α → α → Bool) (v : α) (t : Nat)
    (h : Tree α) (hv : Valid h) : Valid (step E v t h) :=
  refine_valid v t (E v) _ (pop_valid v t h hv)

theorem run_valid [DecidableEq α] (E : α → α → Bool) (t : Nat) (vs : List α)
    (h : Tree α) (hv : Valid h) : Valid (run E t vs h) := by
  induction vs generalizing t h with
  | nil => exact hv
  | cons v vs ih => exact ih (t+1) _ (step_valid E v t h hv)

theorem initial_valid [DecidableEq α] (r : α) (V : List α) : Valid (Size.initial r V) := by
  unfold Size.initial
  split <;> simp [Valid]

theorem equiv_valid (h h' : Tree α) (he : Equiv h h') (hv : Valid h) : Valid h' := by
  induction he with
  | cell hp => trivial
  | done v t => trivial
  | @branch k t cache l l' r r' hl hr ihl ihr =>
    cases k with
    | root => exact ⟨ihl hv.1, ihr hv.2⟩
    | hit v => exact ⟨ihl hv.1, ihr hv.2⟩
    | pop v =>
      obtain ⟨heq, hv'⟩ := hv
      subst l
      cases hl
      exact ⟨rfl, ihr hv'⟩

theorem stored_valid [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (stored : Tree α)
    (he : Equiv stored (run E 1 order (Size.initial r V))) : Valid stored :=
  equiv_valid _ stored he.symm (run_valid E 1 order _ (initial_valid r V))

theorem subtree_valid (sub h : Tree α) (hs : RecordedSubtree.IsSubtree sub h)
    (hv : Valid h) : Valid sub := by
  induction hs with
  | here => exact hv
  | @left l r k t cache hs ih =>
    cases k with
    | root => exact ih hv.1
    | hit v => exact ih hv.1
    | pop v => exact ih (hv.1 ▸ True.intro)
  | right k t cache hs ih =>
    cases k with
    | root => exact ih hv.2
    | hit v => exact ih hv.2
    | pop v => exact ih hv.2

end DynamicLexBFS.PopValidity
