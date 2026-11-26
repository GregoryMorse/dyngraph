module
public import StarWalk
public import StarCount

@[expose] public section

namespace DynamicLexBFS.StarWalkCost
open History CertificateIndex StarTree StarWalk StarCount

structure Batch where
  answers : List Nat
  visits : Nat

def independent (F : MemoWalk.Forest) : List Nat → Batch
  | [] => ⟨[],0⟩
  | x :: xs =>
      let head := plain F x
      let tail := independent F xs
      ⟨head.answer :: tail.answers,head.visits+tail.visits⟩

theorem independent_answers (F : MemoWalk.Forest) (ids : List Nat) :
    (independent F ids).answers = ids.map (MemoWalk.target F) := by
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    simp only [independent, List.map_cons, plain_answer, ih]

theorem independent_visits (F : MemoWalk.Forest) (ids : List Nat) :
    (independent F ids).visits = (ids.map (fun i => (plain F i).visits)).sum := by
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    simp only [independent, List.map_cons, List.sum_cons, ih]

theorem same_ancestor_answers (h : Tree Nat) (T : Nat) (ids : List Nat) :
    (independent (forest h T) ids).answers =
      (MemoWalk.batch (forest h T) ids (fun _ => none)).answers := by
  have hm := certificate_walk_bound h T ids
  exact (independent_answers _ ids).trans hm.1.symm

theorem predicted_length (d : Nat) (L : List Nat) : (predicted d L).length = L.length := by
  induction L generalizing d with
  | nil => rfl
  | cons v vs ih =>
    cases vs with
    | nil => rfl
    | cons w ws =>
      change (predicted (d+1) (w :: ws)).length+1 = (w :: ws).length+1
      exact congrArg (fun z => z+1) (ih (d+1))

theorem predicted_sum (L : List Nat) (d : Nat) (hn : L ≠ []) :
    (predicted d L).sum = L.length*d + triangular (L.length-1) + (L.length-1) := by
  induction L generalizing d with
  | nil => exact False.elim (hn rfl)
  | cons v vs ih =>
    cases vs with
    | nil => simp [predicted, triangular_zero]
    | cons w ws =>
      have hi := ih (d+1) (by simp)
      change d+1+(predicted (d+1) (w :: ws)).sum = _
      rw [hi]
      simp only [List.length_cons, Nat.add_sub_cancel, triangular_succ,
        Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega

theorem actual_start_count (m : Nat) :
    (starts (StarGraph.certificate (m+2)) 1 0 0).length = m+1 := by
  have he := congrArg List.length (actual_profile m)
  simpa only [profile, List.length_map, predicted_length, leaves, List.length_range'] using he

theorem actual_walk_cost (m : Nat) :
    (independent (forest (StarGraph.certificate (m+2)) 1)
      (starts (StarGraph.certificate (m+2)) 1 0 0)).visits = triangular (m+1)+m := by
  rw [independent_visits]
  change (profile (StarGraph.certificate (m+2))
    (starts (StarGraph.certificate (m+2)) 1 0 0)).sum = _
  rw [actual_profile, predicted_sum (leaves m) 1 (by simp [leaves])]
  simp only [leaves, List.length_range', Nat.mul_one, Nat.add_sub_cancel, triangular_succ]
  omega

theorem actual_walk_twice (m : Nat) :
    2*(independent (forest (StarGraph.certificate (m+2)) 1)
      (starts (StarGraph.certificate (m+2)) 1 0 0)).visits =
      (m+1)*(m+2)+2*m := by
  rw [actual_walk_cost, Nat.mul_add, twice_triangular]

theorem actual_walk_div (m : Nat) :
    (independent (forest (StarGraph.certificate (m+2)) 1)
      (starts (StarGraph.certificate (m+2)) 1 0 0)).visits =
      (m+2)*(m+1)/2+m := by
  rw [actual_walk_cost, triangular_div]
  rw [Nat.mul_comm (m+1) (m+1+1)]

theorem actual_walk_quadratic (m : Nat) :
    (m+2)*(m+2) ≤ 4*(independent (forest (StarGraph.certificate (m+2)) 1)
      (starts (StarGraph.certificate (m+2)) 1 0 0)).visits ∧
    (independent (forest (StarGraph.certificate (m+2)) 1)
      (starts (StarGraph.certificate (m+2)) 1 0 0)).visits ≤ (m+2)*(m+2) := by
  have he := actual_walk_twice m
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at he ⊢
  constructor <;> omega

theorem actual_memoized_linear (m : Nat) :
    (MemoWalk.batch (forest (StarGraph.certificate (m+2)) 1)
      (starts (StarGraph.certificate (m+2)) 1 0 0) (fun _ => none)).visits ≤ 3*m+1 := by
  have hb := (certificate_walk_bound (StarGraph.certificate (m+2)) 1
    (starts (StarGraph.certificate (m+2)) 1 0 0)).2
  rw [actual_start_count, certificate_later_events] at hb
  omega

theorem all_sizes_exact (n : Nat) (hn : 2 ≤ n) :
    (independent (forest (StarGraph.certificate n) 1)
      (starts (StarGraph.certificate n) 1 0 0)).visits = n*(n-1)/2+(n-2) := by
  have he : n = (n-2)+2 := by omega
  have hn1 : (n-2)+1 = n-1 := by omega
  have hb := actual_walk_div (n-2)
  rw [← he, hn1] at hb
  exact hb

theorem all_sizes_bounds (n : Nat) (hn : 2 ≤ n) :
    n*n ≤ 4*(independent (forest (StarGraph.certificate n) 1)
      (starts (StarGraph.certificate n) 1 0 0)).visits ∧
    (independent (forest (StarGraph.certificate n) 1)
      (starts (StarGraph.certificate n) 1 0 0)).visits ≤ n*n := by
  have he : n = (n-2)+2 := by omega
  have hb := actual_walk_quadratic (n-2)
  rw [← he] at hb
  exact hb

theorem star_separation (m : Nat) :
    (independent (forest (StarGraph.certificate (m+2)) 1)
      (starts (StarGraph.certificate (m+2)) 1 0 0)).answers =
      (MemoWalk.batch (forest (StarGraph.certificate (m+2)) 1)
        (starts (StarGraph.certificate (m+2)) 1 0 0) (fun _ => none)).answers ∧
    (m+2)*(m+2) ≤ 4*(independent (forest (StarGraph.certificate (m+2)) 1)
      (starts (StarGraph.certificate (m+2)) 1 0 0)).visits ∧
    (independent (forest (StarGraph.certificate (m+2)) 1)
      (starts (StarGraph.certificate (m+2)) 1 0 0)).visits ≤ (m+2)*(m+2) ∧
    (MemoWalk.batch (forest (StarGraph.certificate (m+2)) 1)
      (starts (StarGraph.certificate (m+2)) 1 0 0) (fun _ => none)).visits ≤ 3*m+1 := by
  exact ⟨same_ancestor_answers _ 1 _,(actual_walk_quadratic m).1,
    (actual_walk_quadratic m).2,actual_memoized_linear m⟩

theorem all_sizes_memoized_linear (n : Nat) (hn : 2 ≤ n) :
    (MemoWalk.batch (forest (StarGraph.certificate n) 1)
      (starts (StarGraph.certificate n) 1 0 0) (fun _ => none)).visits ≤ 3*n-5 := by
  have he : n = (n-2)+2 := by omega
  have hb := actual_memoized_linear (n-2)
  rw [← he] at hb
  omega

end DynamicLexBFS.StarWalkCost
