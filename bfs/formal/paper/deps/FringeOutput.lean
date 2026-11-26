module
public import TreeGather

@[expose] public section

/-! A single specified-time query. The accumulator avoids repeated
concatenation of cell lists; each collapsed subtree is collected once.
The bound includes the stored member payloads as well as node records. -/
namespace DynamicLexBFS.FringeOutput
open History
variable {α : Type}

def collect (T : Nat) : Tree α → List (List α) → List (List α) × Nat
  | .cell C,tail => (if C=[] then tail else C :: tail,2)
  | .done v t,tail => (if T<t then [v] :: tail else tail,3)
  | self@(.branch _ t _ l r),tail =>
      if T<t then
        let members := TreeGather.collect self []
        (if members.1=[] then tail else members.1 :: tail,members.2+3)
      else
        let right := collect T r tail
        let left := collect T l right.1
        (left.1,left.2+right.2+2)

theorem collect_correct (T : Nat) (h : Tree α) (tail : List (List α)) :
    (collect T h tail).1=fringe (cut T h)++tail := by
  induction h generalizing tail with
  | cell C =>
    by_cases hc : C=[] <;> simp [collect,cut,fringe,hc]
  | done v t =>
    by_cases ht : T<t <;> simp [collect,cut,fringe,ht]
  | branch k t cache l r ihl ihr =>
    by_cases ht : T<t
    · have hm := (TreeGather.collect_correct_cost (.branch k t cache l r) []).1
      simp only [vertices,List.append_nil] at hm
      simp only [collect,ite_eq_left ht,hm,cut,fringe]
      split <;> simp
    · simp only [collect,ite_eq_right ht,cut,fringe,ihl,ihr,List.append_assoc]

theorem collect_charge (T : Nat) (h : Tree α) (tail : List (List α)) :
    (collect T h tail).2 ≤ 6*(Size.nodes h+(vertices h).length) := by
  induction h generalizing tail with
  | cell C => simp only [collect,Size.nodes,vertices]; omega
  | done v t => simp [collect,Size.nodes,vertices]
  | branch k t cache l r ihl ihr =>
    by_cases ht : T<t
    · have hm := (TreeGather.collect_correct_cost (.branch k t cache l r) []).2
      simp only [Size.nodes,vertices,List.length_append] at hm
      simp only [collect,ite_eq_left ht,Size.nodes,vertices,List.length_append]
      omega
    · have hr := ihr tail
      have hl := ihl (collect T r tail).1
      simp only [collect,ite_eq_right ht,Size.nodes,vertices,List.length_append]
      omega

def query (T : Nat) (h : Tree α) : List (List α) × Nat := collect T h []

theorem query_correct_cost (T : Nat) (h : Tree α) :
    (query T h).1=fringe (cut T h) ∧
      (query T h).2 ≤ 6*(Size.nodes h+(vertices h).length) := by
  exact ⟨by simpa only [query,List.append_nil] using collect_correct T h [],
    collect_charge T h []⟩

end DynamicLexBFS.FringeOutput
