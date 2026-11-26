module
public import Size

@[expose] public section

namespace DynamicLexBFS.TreeGather
open History
variable {α : Type}

def append (xs tail : List α) : List α × Nat :=
  match xs with
  | [] => (tail,1)
  | v :: vs =>
      let out := append vs tail
      (v :: out.1,out.2+2)

theorem append_correct_cost (xs tail : List α) :
    (append xs tail).1=xs++tail ∧ (append xs tail).2=2*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    refine ⟨?_,?_⟩
    · simp only [append,ih.1,List.cons_append]
    · simp only [append,ih.2,List.length_cons]
      omega

def collect : Tree α → List α → List α × Nat
  | .cell C,tail =>
      let out := append C tail
      (out.1,out.2+1)
  | .done v _,tail => (v :: tail,2)
  | .branch _ _ _ l r,tail =>
      let right := collect r tail
      let left := collect l right.1
      (left.1,left.2+right.2+1)

theorem collect_correct_cost (h : Tree α) (tail : List α) :
    (collect h tail).1=vertices h++tail ∧
      (collect h tail).2 ≤ 3*(Size.nodes h+(vertices h).length) := by
  induction h generalizing tail with
  | cell C =>
    have ha := append_correct_cost C tail
    refine ⟨ha.1,?_⟩
    change (append C tail).2+1 ≤ 3*(1+C.length)
    omega
  | done v t => simp [collect,vertices,Size.nodes]
  | branch k t cache l r ihl ihr =>
    have hr := ihr tail
    have hl := ihl (collect r tail).1
    refine ⟨?_,?_⟩
    · change (collect l (collect r tail).1).1=(vertices l++vertices r)++tail
      rw [hl.1,hr.1,List.append_assoc]
    · simp only [collect,Size.nodes,vertices,List.length_append]
      have hb := hl.2
      have hc := hr.2
      omega

end DynamicLexBFS.TreeGather
