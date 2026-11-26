module
public import ForestSound
public import SpanLocations

@[expose] public section

namespace DynamicLexBFS.ForestRange
open History CertificateIntervals SpanAnnotation GenericForest SpanForest
variable {α β γ : Type}

/-- Node intervals cover successive positions in forest preorder. -/
def Range (start finish : Nat) : Forest β → Prop
  | .empty => finish = start
  | .node _ lo hi children siblings =>
      lo = start ∧ Range (lo + 1) hi children ∧ Range hi finish siblings

theorem width (f : Forest β) (start finish : Nat) (hf : Range start finish f) :
    finish = start + nodes f := by
  induction f generalizing start finish with
  | empty => exact hf
  | node m lo hi children siblings ihc ihs =>
      have hc := ihc (lo + 1) hi hf.2.1
      have hs := ihs hi finish hf.2.2
      have hl := hf.1
      simp only [nodes]
      omega

theorem mapped (g : β → γ) (f : Forest β) (start finish : Nat)
    (hf : Range start finish f) : Range start finish (GenericForest.map g f) := by
  induction f generalizing start finish with
  | empty => exact hf
  | node m lo hi children siblings ihc ihs =>
      exact ⟨hf.1, ihc (lo + 1) hi hf.2.1, ihs hi finish hf.2.2⟩

theorem collect_range (hd : Decorates h start ann) (hv : PopValidity.Valid h)
    (tail : MarkForest α) (finish : Nat) (ht : Range (upper ann) finish tail) :
    Range start finish (collect ann tail).forest := by
  induction hd generalizing tail finish with
  | cell => exact ht
  | done => exact ⟨rfl, rfl, ht⟩
  | @branch l lo left r right k t cache hl hr ihl ihr =>
      cases k with
      | root => exact ihl hv.1 _ finish (ihr hv.2 tail finish ht)
      | hit v => exact ihl hv.1 _ finish (ihr hv.2 tail finish ht)
      | pop v =>
          have he : upper left = lo + 1 := by
            simpa [hv.1, project] using decorates_upper hl
          refine ⟨rfl, ?_, ht⟩
          rw [← he]
          exact ihr hv.2 .empty (upper right) rfl

theorem annotate_collect_range (h : Tree α) (hv : PopValidity.Valid h) (start : Nat) :
    Range start (upper (annotate h start).tree)
      (collect (annotate h start).tree .empty).forest :=
  collect_range (annotate_correct h start) hv .empty _ rfl

end DynamicLexBFS.ForestRange
