module
public import PaperCachedRepair

@[expose] public section

/-! S02.correct/S02.termination / LEX:thm:correct and mixed_sequences.
Finite graph support is graph well-formedness, not a runtime cost contract.
It derives isolation of fresh labels and closure after genuine graph edits. -/
namespace DynamicLexBFS.PaperGraphSupport
open Completion
variable {α : Type} [DecidableEq α]

def Support (E : α → α → Bool) (V : List α) : Prop :=
  ∀ u v, E u v = true → u ∈ V ∧ v ∈ V

omit [DecidableEq α] in
theorem support_closed (E : α → α → Bool) (V : List α) (hs : Support E V) : Closed E V := by
  intro u _ v he
  exact (hs u v he).2

omit [DecidableEq α] in
theorem support_mono (E : α → α → Bool) (V W : List α) (hs : Support E V) (hw : V ⊆ W) : Support E W := by
  intro u v he
  exact ⟨hw (hs u v he).1,hw (hs u v he).2⟩

omit [DecidableEq α] in
theorem fresh_isolated (E : α → α → Bool) (V : List α) (v : α) (hs : Support E V) (hv : v ∉ V) :
    ∀ w, E v w = false ∧ E w v = false := by
  intro w
  constructor
  · cases he : E v w with
    | false => rfl
    | true => exact False.elim (hv (hs v w he).1)
  · cases he : E w v with
    | false => rfl
    | true => exact False.elim (hv (hs w v he).2)

def includeVertex (V : List α) (v : α) : List α := if v ∈ V then V else V ++ [v]

theorem include_subset (V : List α) (v : α) : V ⊆ includeVertex V v := by
  unfold includeVertex
  split
  · exact fun _ h => h
  · exact fun _ h => List.mem_append_left _ h

theorem include_member (V : List α) (v : α) : v ∈ includeVertex V v := by
  unfold includeVertex
  split
  next hv => exact hv
  next => exact List.mem_append_right _ (List.mem_singleton_self _)

theorem include_unique (V : List α) (v : α) (hn : V.Nodup) : (includeVertex V v).Nodup := by
  unfold includeVertex
  split
  · exact hn
  next hv =>
    apply List.nodup_append.mpr
    refine ⟨hn,by simp,?_⟩
    intro a ha b hb hab
    exact hv ((hab.trans (List.mem_singleton.mp hb)) ▸ ha)

theorem support_after (ins : Bool) (E : α → α → Bool) (x y : α) (V W : List α)
    (hs : Support E V) (hw : V ⊆ W) (hxy : ins = true → x ∈ W ∧ y ∈ W) :
    Support (Dynamic.update ins E x y) W := by
  intro u v he
  by_cases hu : u = x
  · subst u
    by_cases hv : v = y
    · subst v
      have hi : ins = true := by simpa only [Dynamic.update,ite_true,Dynamic.changed] using he
      exact hxy hi
    · have ho : E x v = true := by simpa only [Dynamic.update,ite_true,Dynamic.changed,ite_eq_right hv] using he
      exact ⟨hw (hs x v ho).1,hw (hs x v ho).2⟩
  · have ho : E u v = true := by simpa only [Dynamic.update,ite_eq_right hu] using he
    exact ⟨hw (hs u v ho).1,hw (hs u v ho).2⟩

omit [DecidableEq α] in
theorem changed_endpoints (ins : Bool) (E : α → α → Bool) (x y : α) (V : List α)
    (hs : Support E V) (hxy : ins = true → x ∈ V ∧ y ∈ V) (ha : E x y = !ins) : x ∈ V ∧ y ∈ V := by
  cases ins with
  | true => exact hxy rfl
  | false => exact hs x y ha

end DynamicLexBFS.PaperGraphSupport
