module
public import SpanAnnotation

@[expose] public section

namespace DynamicLexBFS.SpanLocations

open History CertificateIntervals SpanAnnotation
variable {α : Type}

inductive Descendant (sub : SpanTree α) : SpanTree α → Prop where
  | here : Descendant sub sub
  | left : Descendant sub l → Descendant sub (.fork h lo hi l r)
  | right : Descendant sub r → Descendant sub (.fork h lo hi l r)

def Located (whole : List α) (start : Nat) (ann : SpanTree α) : Prop :=
  ∃ before after, whole = before ++ project false (source ann) ++ after ∧
    lower ann = start + before.length ∧
    upper ann = lower ann + (project false (source ann)).length

theorem root_located (hd : Decorates h start ann) :
    Located (project false h) start ann := by
  refine ⟨[], [], ?_, ?_, ?_⟩
  · simp [decorates_source hd]
  · exact decorates_lower hd
  · rw [decorates_source hd, decorates_lower hd]
    exact decorates_upper hd

theorem nested_located (hd : Decorates h start ann)
    (hs : Descendant sub ann) : Located (project false h) start sub := by
  induction hd generalizing sub with
  | cell =>
      cases hs
      exact root_located Decorates.cell
  | done =>
      cases hs
      exact root_located Decorates.done
  | @branch l lo left r right k t cache hl hr ihl ihr =>
      cases hs with
      | here => exact root_located (Decorates.branch hl hr)
      | left hs =>
          obtain ⟨before, after, hp, hlo, hhi⟩ := ihl hs
          refine ⟨before, after ++ project false r, ?_, hlo, hhi⟩
          simp only [project, hp, List.append_assoc]
      | right hs =>
          obtain ⟨before, after, hp, hlo, hhi⟩ := ihr hs
          refine ⟨project false l ++ before, after, ?_, ?_, hhi⟩
          · simp only [project, hp, List.append_assoc]
          · simp only [List.length_append]
            rw [hlo, decorates_upper hl]
            omega

theorem annotate_located (h : Tree α) (start : Nat) (sub : SpanTree α)
    (hs : Descendant sub (annotate h start).tree) :
    Located (project false h) start sub := by
  exact nested_located (annotate_correct h start) hs

theorem located_slice (hl : Located whole 0 ann) :
    (whole.drop (lower ann)).take (upper ann - lower ann) =
      project false (source ann) := by
  obtain ⟨before, after, hp, hlo, hhi⟩ := hl
  simp only [Nat.zero_add] at hlo
  rw [hp, hhi, hlo]
  simp [List.append_assoc]

theorem recorded_interval [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 order (Size.initial r V))
    (he : Equiv stored (run E 1 order (Size.initial r V)))
    (ann : SpanTree α) (hs : Descendant ann (annotate stored 0).tree) :
    (order.drop (lower ann)).take (upper ann - lower ann) =
      project false (source ann) := by
  have hi := located_slice (annotate_located stored 0 ann hs)
  rw [(stored_orders E r V order stored hr hn hv he).1] at hi
  exact hi

end DynamicLexBFS.SpanLocations
