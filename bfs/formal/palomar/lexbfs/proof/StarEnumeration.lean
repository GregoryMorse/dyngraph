module
public import StarCount

@[expose] public section

namespace DynamicLexBFS.StarEnumeration
open StarGraph StarCount GenericForest ForestFamily
variable {α : Type}

structure CopyResult (α : Type) where
  values : List α
  visits : Nat
  writes : Nat

def copy : List α → CopyResult α
  | [] => ⟨[],1,0⟩
  | v :: vs =>
      let tail := copy vs
      ⟨v :: tail.values, 1 + tail.visits, 1 + tail.writes⟩

structure Result (α : Type) where
  groups : List (List α)
  visits : Nat
  memberWrites : Nat
  groupWrites : Nat

def program : List α → Result α
  | [] => ⟨[],1,0,0⟩
  | v :: vs =>
      let head := copy (v :: vs)
      let tail := program vs
      ⟨head.values :: tail.groups, 1 + head.visits + tail.visits,
        head.writes + tail.memberWrites, 1 + tail.groupWrites⟩

def charge (out : Result α) : Nat := out.visits + out.memberWrites + out.groupWrites

def mass : List α → Nat
  | [] => 0
  | _ :: vs => vs.length + 1 + mass vs

theorem copy_fields (L : List α) :
    (copy L).values = L ∧ (copy L).visits = L.length+1 ∧ (copy L).writes = L.length := by
  induction L with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v vs ih =>
    change v :: (copy vs).values = v :: vs ∧
      1 + (copy vs).visits = (v :: vs).length + 1 ∧
      1 + (copy vs).writes = (v :: vs).length
    rw [ih.1, ih.2.1, ih.2.2]
    simp only [List.length_cons]
    refine ⟨True.intro,?_,?_⟩ <;> omega

theorem program_groups (L : List α) :
    (program L).groups = (List.range L.length).map (fun k => L.drop k) := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    simp only [program, (copy_fields (v :: vs)).1, ih, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      List.drop_zero, List.drop_succ_cons]

theorem mass_length (L : List α) : mass L = triangular L.length := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    simp only [mass, List.length_cons, triangular_succ, ih]
    omega

theorem program_counts (L : List α) :
    (program L).visits = mass L + 2*L.length+1 ∧
    (program L).memberWrites = mass L ∧ (program L).groupWrites = L.length := by
  induction L with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v vs ih =>
    have hc := copy_fields (v :: vs)
    change 1 + (copy (v :: vs)).visits + (program vs).visits =
        mass (v :: vs) + 2*(v :: vs).length+1 ∧
      (copy (v :: vs)).writes + (program vs).memberWrites = mass (v :: vs) ∧
      1 + (program vs).groupWrites = (v :: vs).length
    rw [hc.2.1,hc.2.2,ih.1,ih.2.1,ih.2.2]
    simp only [mass, List.length_cons]
    refine ⟨?_,True.intro,?_⟩ <;> omega

theorem charge_exact (L : List α) :
    charge (program L) = 2*triangular L.length + 3*L.length + 1 := by
  have hc := program_counts L
  simp only [charge, hc.1, hc.2.1, hc.2.2, mass_length]
  omega

theorem materialized_exact (n : Nat) (hn : 0 < n) :
    materialized n = (List.range n).map (fun v => (order n).drop v) := by
  unfold materialized
  rw [List.map_congr_left (fun q hq => node_contents n hn q hq)]
  have he := congrArg (List.map (fun v => (order n).drop v)) (actual_projection n hn).1.1
  simpa only [List.map_map, Function.comp_def, order] using he

theorem actual_program (n : Nat) (hn : 0 < n) :
    (program (order n)).groups = materialized n := by
  rw [program_groups, materialized_exact n hn]
  simp only [order, List.length_range]

theorem actual_charge (n : Nat) : charge (program (order n)) = n*n + 4*n + 1 := by
  rw [charge_exact]
  simp only [order, List.length_range, twice_triangular, Nat.mul_add, Nat.mul_one]
  omega

theorem quadratic_charge (n : Nat) (hn : 0 < n) :
    n*n ≤ charge (program (order n)) ∧ charge (program (order n)) ≤ 6*(n*n) := by
  have hs : n ≤ n*n := by
    have hh := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
    simpa using hh
  have hp : 1 ≤ n*n := by omega
  rw [actual_charge]
  omega

theorem enumeration_correct_cost (n : Nat) (hn : 0 < n) :
    (program (order n)).groups = materialized n ∧
    (program (order n)).memberWrites = n*(n+1)/2 ∧
    charge (program (order n)) = n*n + 4*n + 1 ∧
    n*n ≤ charge (program (order n)) ∧ charge (program (order n)) ≤ 6*(n*n) := by
  have hw := (program_counts (order n)).2.1
  simp only [mass_length, order, List.length_range, triangular_div] at hw
  exact ⟨actual_program n hn,hw,actual_charge n,
    (quadratic_charge n hn).1,(quadratic_charge n hn).2⟩

end DynamicLexBFS.StarEnumeration
