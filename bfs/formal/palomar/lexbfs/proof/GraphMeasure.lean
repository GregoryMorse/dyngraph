module
public import NamedReplay

@[expose] public section

namespace DynamicLexBFS.GraphMeasure
variable {α : Type}

def count : List α → Nat × Nat
  | [] => (0,1)
  | _ :: vs =>
      let tail := count vs
      (tail.1+1,tail.2+2)

theorem count_correct_cost (vs : List α) :
    count vs = (vs.length,2*vs.length+1) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [count,ih]
    simp only [List.length_cons]
    apply Prod.ext
    · rfl
    · omega

def measure (succ : α → List α) : List α → (Nat × Nat) × Nat
  | [] => ((0,0),1)
  | v :: vs =>
      let tail := measure succ vs
      let row := count (succ v)
      ((tail.1.1+1,row.1+tail.1.2),tail.2+row.2+3)

theorem measure_correct_cost (succ : α → List α) (V : List α) :
    measure succ V = ((V.length,NamedReplay.rowWork succ V),
      2*NamedReplay.rowWork succ V+4*V.length+1) := by
  induction V with
  | nil => rfl
  | cons v vs ih =>
    rw [measure,ih,count_correct_cost]
    simp only [NamedReplay.rowWork,List.map_cons,List.sum_cons,List.length_cons]
    apply Prod.ext
    · rfl
    · omega

end DynamicLexBFS.GraphMeasure
