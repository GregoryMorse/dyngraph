module
public import CandidatePopulate

@[expose] public section

/-! Accumulator traversals copy candidate identities and residual cell
members once each. The concatenating definitions are specifications. -/
namespace DynamicLexBFS.CandidateCollect
open CandidateTree History
variable {α : Type}

def prepend : List α → List α → List α × Nat
  | [],tail => (tail,1)
  | v::vs,tail =>
      let rest := prepend vs tail
      (v::rest.1,rest.2+1)

def idsFrom : View α → List Nat → List Nat × Nat
  | .cell i _,tail | .done i _ _,tail => (i::tail,1)
  | .branch i _ _ _ l r,tail =>
      let right := idsFrom r tail
      let left := idsFrom l right.1
      (i::left.1,right.2+left.2+1)

def residual : View α → List α
  | .cell _ C => C
  | .done _ _ _ => []
  | .branch _ _ _ _ l r => residual l++residual r

def residualFrom : View α → List α → List α × Nat
  | .cell _ C,tail => prepend C tail
  | .done _ _ _,tail => (tail,1)
  | .branch _ _ _ _ l r,tail =>
      let right := residualFrom r tail
      let left := residualFrom l right.1
      (left.1,right.2+left.2+1)

theorem prepend_correct (A tail : List α) : (prepend A tail).1=A++tail := by
  induction A with
  | nil => rfl
  | cons v vs ih => simpa only [prepend,List.cons_append] using congrArg (List.cons v) ih

theorem prepend_charge (A tail : List α) : (prepend A tail).2=A.length+1 := by
  induction A with
  | nil => rfl
  | cons v vs ih => simp only [prepend,List.length_cons,ih]

theorem idsFrom_correct (h : View α) (tail : List Nat) :
    (idsFrom h tail).1=ids h++tail := by
  induction h generalizing tail with
  | cell i C => rfl
  | done i v t => rfl
  | branch i k t cache l r ihl ihr =>
    simp only [idsFrom,ids,ihl,ihr,List.cons_append,List.append_assoc]

theorem idsFrom_charge (h : View α) (tail : List Nat) :
    (idsFrom h tail).2=Size.nodes (forget h) := by
  induction h generalizing tail with
  | cell i C => rfl
  | done i v t => rfl
  | branch i k t cache l r ihl ihr =>
    simp only [idsFrom,forget,Size.nodes,ihl,ihr]
    omega

theorem residualFrom_correct (h : View α) (tail : List α) :
    (residualFrom h tail).1=residual h++tail := by
  induction h generalizing tail with
  | cell i C => exact prepend_correct C tail
  | done i v t => rfl
  | branch i k t cache l r ihl ihr =>
    simp only [residualFrom,residual,ihl,ihr,List.append_assoc]

theorem residualFrom_charge (h : View α) (tail : List α) :
    (residualFrom h tail).2=Size.nodes (forget h)+(residual h).length := by
  induction h generalizing tail with
  | cell i C => simpa only [residualFrom,residual,forget,Size.nodes,Nat.add_comm] using prepend_charge C tail
  | done i v t => rfl
  | branch i k t cache l r ihl ihr =>
    simp only [residualFrom,residual,forget,Size.nodes,ihl,ihr,List.length_append]
    omega

theorem residual_length (h : View α) :
    (residual h).length ≤ (vertices (forget h)).length := by
  induction h with
  | cell i C => exact Nat.le_refl _
  | done i v t => exact Nat.zero_le _
  | branch i k t cache l r ihl ihr =>
    simp only [residual,forget,vertices,List.length_append]
    omega

theorem residual_charge (h : View α) :
    (residualFrom h []).2 ≤ 2*TreeCompare.weight (forget h) := by
  rw [residualFrom_charge]
  have hl := residual_length h
  have hp := StoredSize.payload_bound (forget h)
  omega

end DynamicLexBFS.CandidateCollect
