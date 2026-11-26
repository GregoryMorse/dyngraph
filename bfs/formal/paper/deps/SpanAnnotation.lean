module
public import SliceMarkBound

@[expose] public section

namespace DynamicLexBFS.SpanAnnotation

open History CertificateIntervals

/-- A certificate node with the half-open interval of its selected leaves.
    The source field retains the original node. -/
inductive SpanTree (α : Type) where
  | leaf (source : Tree α) (lower upper : Nat)
  | fork (source : Tree α) (lower upper : Nat) (left right : SpanTree α)

def source : SpanTree α → Tree α
  | .leaf h _ _ => h
  | .fork h _ _ _ _ => h

def lower : SpanTree α → Nat
  | .leaf _ lo _ => lo
  | .fork _ lo _ _ _ => lo

def upper : SpanTree α → Nat
  | .leaf _ _ hi => hi
  | .fork _ _ hi _ _ => hi

structure Result (α : Type) where
  tree : SpanTree α
  visits : Nat

/-- One inspection and one annotated node per certificate node. The next
    position is read from the left result; no selected-leaf list is built. -/
def annotate : Tree α → Nat → Result α
  | whole@(.cell _), start => ⟨.leaf whole start start, 1⟩
  | whole@(.done _ _), start => ⟨.leaf whole start (start + 1), 1⟩
  | whole@(.branch _ _ _ l r), start =>
      let left := annotate l start
      let right := annotate r (upper left.tree)
      ⟨.fork whole start (upper right.tree) left.tree right.tree,
        1 + left.visits + right.visits⟩

/-- Structural correspondence, including the successive child boundaries. -/
inductive Decorates : Tree α → Nat → SpanTree α → Prop where
  | cell : Decorates (.cell C) lo (.leaf (.cell C) lo lo)
  | done : Decorates (.done v t) lo (.leaf (.done v t) lo (lo + 1))
  | branch (hl : Decorates l lo left)
      (hr : Decorates r (upper left) right) :
      Decorates (.branch k t cache l r) lo
        (.fork (.branch k t cache l r) lo (upper right) left right)

theorem annotate_correct (h : Tree α) (start : Nat) :
    Decorates h start (annotate h start).tree := by
  induction h generalizing start with
  | cell C => exact Decorates.cell
  | done v t => exact Decorates.done
  | branch k t cache l r ihl ihr =>
      exact Decorates.branch (ihl start) (ihr _)

theorem decorates_source (hd : Decorates h start ann) :
    source ann = h := by
  cases hd <;> rfl

theorem decorates_lower (hd : Decorates h start ann) :
    lower ann = start := by
  cases hd <;> rfl

theorem decorates_upper (hd : Decorates h start ann) :
    upper ann = start + (project false h).length := by
  induction hd with
  | cell => simp [upper, project]
  | done => simp [upper, project]
  | branch hl hr ihl ihr =>
      simp only [upper, project, List.length_append] at ihl ihr ⊢
      omega

theorem annotate_interval (h : Tree α) (start : Nat) :
    source (annotate h start).tree = h ∧
    lower (annotate h start).tree = start ∧
    upper (annotate h start).tree = start + (project false h).length := by
  have hd := annotate_correct h start
  exact ⟨decorates_source hd, decorates_lower hd, decorates_upper hd⟩

theorem annotate_visits (h : Tree α) (start : Nat) :
    (annotate h start).visits = Size.nodes h := by
  induction h generalizing start with
  | cell C => rfl
  | done v t => rfl
  | branch k t cache l r ihl ihr =>
      simp [annotate, Size.nodes, ihl, ihr, Nat.add_assoc]

end DynamicLexBFS.SpanAnnotation
