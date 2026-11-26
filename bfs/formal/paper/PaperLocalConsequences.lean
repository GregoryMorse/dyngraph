module
public import Instability
public import RootedLabels

@[expose] public section

/-! Direct consequences used in the manuscript's output-change and
boundary discussions. Positions return none outside the order. -/
namespace DynamicLexBFS.PaperLocalConsequences

open Completion History

private theorem retained_index (pre left right : List Nat) (v : Nat) (inPrefix : v ∈ pre) :
    (pre ++ left).idxOf? v = (pre ++ right).idxOf? v := by
  induction pre with
  | nil => simp at inPrefix
  | cons a as ih =>
    rw [List.mem_cons] at inPrefix
    simp only [List.cons_append,List.idxOf?_cons]
    rcases inPrefix with same | later
    · subst a
      simp
    · rw [ih later]

theorem prefix_change_bound (V pre left right : List Nat)
    (vertices : V.Nodup) (unique : pre.Nodup) (included : pre ⊆ V) :
    (V.filter (fun v => (pre ++ left).idxOf? v != (pre ++ right).idxOf? v)).length ≤ V.length-pre.length := by
  let changes := V.filter (fun v => (pre ++ left).idxOf? v != (pre ++ right).idxOf? v)
  have all : (pre ++ changes).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨unique,vertices.filter _,?_⟩
    intro v kept w moved equal
    subst w
    have disagree := (List.mem_filter.mp moved).2
    simp [retained_index pre left right v kept] at disagree
  have inside : pre ++ changes ⊆ V := by
    intro v found
    rcases List.mem_append.mp found with kept | moved
    · exact included kept
    · exact (List.mem_filter.mp moved).1
  have size := all.length_le_of_subset inside
  change changes.length ≤ V.length-pre.length
  simp only [List.length_append] at size
  omega

theorem deletion_creates_proper_split :
    let old : Nat → Nat → Bool := fun x y => x==0 && (y==1 || y==2)
    let edited := Dynamic.update false old 0 2
    fringe (pop 0 1 (Size.initial 0 [0,1,2])) = [[1,2]] ∧
    MemberLists.record [1,2] (old 0) = .split [1,2] [] ∧
    MemberLists.record [1,2] (edited 0) = .split [1] [2] := by decide

theorem first_arc_deletion (n : Nat) (hn : 2 ≤ n) :
    Instability.path n 0 1 = true ∧
    RootedOrder (Dynamic.update false (Instability.path n) 0 1) 0 (List.range n) [0] := by
  let edited := Dynamic.update false (Instability.path n) 0 1
  have rootOnly (v : Nat) : Reachable edited 0 v ↔ v=0 := by
    constructor
    · intro hit
      induction hit with
      | root => rfl
      | @step u w reached edge origin =>
        subst u
        change (if w=1 then false else Instability.path n 0 w)=true at edge
        by_cases one : w=1
        · simp [one] at edge
        · simp [one,Instability.path] at edge
          omega
    · rintro rfl
      exact .root
  refine ⟨by simp [Instability.path]; omega, rfl, by simp, ?_, ?_⟩
  · intro v
    simpa only [List.mem_singleton] using rootOnly v
  · exact ⟨RootedLabels.initial_front 0 _,Or.inl rfl,True.intro⟩

theorem first_arc_attains_ceiling (n : Nat) (hn : 2 ≤ n) :
    ((List.range n).filter (fun v => (List.range n).idxOf? v != ([0] : List Nat).idxOf? v)).length = n-1 := by
  let tail := List.range' 1 (n-1)
  let moves := fun v => (List.range n).idxOf? v != ([0] : List Nat).idxOf? v
  have cells : List.range n = 0 :: tail := by
    cases n with
    | zero => omega
    | succ k => simp [tail,List.range_eq_range',List.range'_succ]
  have kept : moves 0=false := by
    have h := retained_index [0] tail [] 0 (by simp)
    simp only [List.singleton_append,List.append_nil,← cells] at h
    simp [moves,h]
  have changed : tail.filter moves = tail := by
    apply List.filter_eq_self.mpr
    intro v member
    have nonzero : v≠0 := by
      change v ∈ List.range' 1 (n-1) at member
      rw [Partition.mem_unit_range] at member
      omega
    have present : v ∈ List.range n := by rw [cells]; exact List.mem_cons_of_mem _ member
    have left : (List.range n).idxOf? v ≠ none :=
      fun missing => (List.idxOf?_eq_none_iff.mp missing) present
    have right : ([0] : List Nat).idxOf? v = none :=
      List.idxOf?_eq_none_iff.mpr (by simpa using nonzero)
    change ((List.range n).idxOf? v != ([0] : List Nat).idxOf? v) = true
    rw [right]
    exact bne_iff_ne.mpr left
  change ((List.range n).filter moves).length = n-1
  rw [cells]
  simp only [List.filter_cons,kept,Bool.false_eq_true,ite_false,changed,tail,List.length_range']

end DynamicLexBFS.PaperLocalConsequences
