module
public import ChildrenEdit

@[expose] public section

/-! Reverse-order detachment and forward-order attachment of the actual
suffix. Tail-first recursion performs detachment without scanning siblings. -/
namespace DynamicLexBFS.ChildrenRun
open ChildrenLists
variable {α : Type} [DecidableEq α]

def detach (parents : α → Option α) : Store α → List α → Store α × Nat
  | heap, [] => (heap,0)
  | heap, v :: vs =>
    let rest := detach parents heap vs
    let cut := ChildrenEdit.detach rest.1 parents v
    (cut.1,rest.2+cut.2+1)

def attach (parents : α → Option α) : Store α → List α → Store α × Nat
  | heap, [] => (heap,0)
  | heap, v :: vs =>
    let added := ChildrenEdit.attach heap parents v
    let rest := attach parents added.1 vs
    (rest.1,added.2+rest.2+1)

theorem detach_correct_cost (heap : Store α) (parents : α → Option α) (pre suffix : List α)
    (hm : Model heap parents (pre ++ suffix)) :
    Model (detach parents heap suffix).1 parents pre ∧ (detach parents heap suffix).2 ≤ 6*suffix.length := by
  induction suffix generalizing pre heap with
  | nil => simpa only [detach,List.append_nil,List.length_nil,Nat.mul_zero,Nat.le_refl,and_true] using hm
  | cons v vs ih =>
    have hm' : Model heap parents ((pre ++ [v]) ++ vs) := by
      simpa only [List.append_assoc,List.singleton_append] using hm
    have ht := ih heap (pre ++ [v]) hm'
    have hc := ChildrenEdit.detach_correct_cost (detach parents heap vs).1 parents pre v ht.1
    refine ⟨hc.1,?_⟩
    have htail := ht.2
    have hcut := hc.2
    simp only [detach,List.length_cons]
    omega

theorem attach_correct_cost (heap : Store α) (parents : α → Option α) (pre suffix : List α)
    (hm : Model heap parents pre) (hn : (pre ++ suffix).Nodup) :
    Model (attach parents heap suffix).1 parents (pre ++ suffix) ∧
      (attach parents heap suffix).2 ≤ 7*suffix.length := by
  induction suffix generalizing pre heap with
  | nil => simpa only [attach,List.append_nil,List.length_nil,Nat.mul_zero,Nat.le_refl,and_true] using hm
  | cons v vs ih =>
    have hn' : ((pre ++ [v]) ++ vs).Nodup := by
      simpa only [List.append_assoc,List.singleton_append] using hn
    have ha := ChildrenEdit.attach_correct_cost heap parents pre v hm (List.nodup_append.mp hn').1
    have ht := ih (ChildrenEdit.attach heap parents v).1 (pre ++ [v]) ha.1 hn'
    refine ⟨?_,?_⟩
    · simpa only [attach,List.append_assoc,List.singleton_append] using ht.1
    · have hadded := ha.2
      have htail := ht.2
      simp only [attach,List.length_cons]
      omega

end DynamicLexBFS.ChildrenRun
