module
public import CertificateIndex

@[expose] public section

/-! Subtree occurrences are preserved while replay subdivides live cells.
The relation is connected to the actual indexed certificate enumeration. -/
namespace DynamicLexBFS.RecordedSubtree
open History CertificateIndex
variable {α : Type}

inductive IsSubtree : Tree α → Tree α → Prop where
  | here (h : Tree α) : IsSubtree h h
  | left {sub l r : Tree α} (k : Kind α) (t : Nat) (cache : List α) :
      IsSubtree sub l → IsSubtree sub (.branch k t cache l r)
  | right {sub l r : Tree α} (k : Kind α) (t : Nat) (cache : List α) :
      IsSubtree sub r → IsSubtree sub (.branch k t cache l r)

theorem indexed (sub h : Tree α) (hs : IsSubtree sub h) (i p born : Nat) :
    ∃ nd ∈ enumerate h i p born, nd.subtree = sub := by
  induction hs generalizing i p born with
  | here =>
    refine ⟨⟨i, p, born, sub⟩, ?_, rfl⟩
    cases sub <;> simp [enumerate]
  | @left l r k t cache hs ih =>
    obtain ⟨nd, hm, he⟩ := ih (i+1) i t
    exact ⟨nd, List.mem_cons.mpr (Or.inr (List.mem_append_left _ hm)), he⟩
  | @right l r k t cache hs ih =>
    obtain ⟨nd, hm, he⟩ := ih (i+1+Size.nodes l) i t
    exact ⟨nd, List.mem_cons.mpr (Or.inr (List.mem_append_right _ hm)), he⟩

theorem fringe_cell (h : Tree α) (C : List α) (hc : C ∈ fringe h) :
    IsSubtree (.cell C) h := by
  induction h with
  | cell D =>
    by_cases hd : D = []
    · simp [fringe, hd] at hc
    · have he : C = D := by simpa [fringe, hd] using hc
      subst C
      exact .here _
  | done v t => simp [fringe] at hc
  | branch k t cache l r ihl ihr =>
    rcases List.mem_append.mp hc with hl | hr
    · exact .left k t cache (ihl hl)
    · exact .right k t cache (ihr hr)

theorem refine_subtree (p : α) (t : Nat) (A : α → Bool) (sub h : Tree α)
    (hs : IsSubtree sub h) : IsSubtree (refine p t A sub) (refine p t A h) := by
  induction hs with
  | here => exact .here _
  | left k s cache _ ih => exact .left k s cache ih
  | right k s cache _ ih => exact .right k s cache ih

theorem pop_subtree [DecidableEq α] (v : α) (t : Nat) (sub h : Tree α)
    (hs : IsSubtree sub h) : IsSubtree (pop v t sub) (pop v t h) := by
  induction hs with
  | here => exact .here _
  | left k s cache _ ih => exact .left k s cache ih
  | right k s cache _ ih => exact .right k s cache ih

theorem step_subtree [DecidableEq α] (E : α → α → Bool) (v : α) (t : Nat)
    (sub h : Tree α) (hs : IsSubtree sub h) :
    IsSubtree (step E v t sub) (step E v t h) :=
  refine_subtree v t (E v) _ _ (pop_subtree v t sub h hs)

theorem run_subtree [DecidableEq α] (E : α → α → Bool) (t : Nat) (vs : List α)
    (sub h : Tree α) (hs : IsSubtree sub h) :
    IsSubtree (run E t vs sub) (run E t vs h) := by
  induction vs generalizing t sub h with
  | nil => exact hs
  | cons v vs ih => exact ih (t+1) _ _ (step_subtree E v t sub h hs)

theorem equiv_subtree (sub h h' : Tree α) (hs : IsSubtree sub h) (he : Equiv h h') :
    ∃ sub', IsSubtree sub' h' ∧ Equiv sub sub' := by
  induction hs generalizing h' with
  | here => exact ⟨h', .here h', he⟩
  | left k t cache _ ih =>
    cases he with
    | branch hl hr =>
      obtain ⟨sub', hs', he'⟩ := ih _ hl
      exact ⟨sub', .left k t cache hs', he'⟩
  | right k t cache _ ih =>
    cases he with
    | branch hl hr =>
      obtain ⟨sub', hs', he'⟩ := ih _ hr
      exact ⟨sub', .right k t cache hs', he'⟩

theorem run_done [DecidableEq α] (E : α → α → Bool) (t : Nat) (vs : List α)
    (v : α) (s : Nat) : run E t vs (.done v s) = .done v s := by
  induction vs generalizing t with
  | nil => rfl
  | cons _ _ ih => simpa only [run, step, pop, refine] using ih (t+1)

theorem run_branch [DecidableEq α] (E : α → α → Bool) (t : Nat) (vs : List α)
    (k : Kind α) (s : Nat) (cache : List α) (l r : Tree α) :
    run E t vs (.branch k s cache l r) =
      .branch k s cache (run E t vs l) (run E t vs r) := by
  induction vs generalizing t l r with
  | nil => rfl
  | cons v vs ih =>
    simpa only [run, step, pop, refine] using
      ih (t+1) (step E v t l) (step E v t r)

end DynamicLexBFS.RecordedSubtree
