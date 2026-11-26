module
public import StandaloneLabeledCfgInitialModels

@[expose] public section

/-! The rank of the actual two-stage standalone schedule. It places the
marked rows before their W cell, interleaves B/D by k, and orders A by total
size, capacity and k before its S/R exports. -/
namespace ReducibleFlow.Formal

def standaloneCfgWidth (bound : Nat) : Nat :=
  (bound + 1) * (bound + 1) + 2 * bound + 2

def standaloneCfgRank (bound : Nat) : LabeledTableAddress → Nat
  | .strong v => (3 * v + 1) * standaloneCfgWidth bound
  | .blocks v k => (3 * v + 2) * standaloneCfgWidth bound + 2 * k
  | .acyclic v k => (3 * v + 2) * standaloneCfgWidth bound + 2 * k + 1
  | .markedReachable _ vu vm k => 3 * (vu + vm + 1) * standaloneCfgWidth bound + vm * (bound + 1) + k
  | .reachable capacity vu k => 3 * (bound + 1) * standaloneCfgWidth bound +
      3 * (vu + capacity) * standaloneCfgWidth bound + capacity * (bound + 1) + k
  | .source n => 3 * (bound + 1) * standaloneCfgWidth bound + (3 * n + 1) * standaloneCfgWidth bound
  | .rooted n => 3 * (bound + 1) * standaloneCfgWidth bound + (3 * n + 2) * standaloneCfgWidth bound
  | _ => 0

theorem standalone_cfg_width_positive (bound : Nat) : 0 < standaloneCfgWidth bound := by
  unfold standaloneCfgWidth
  omega

theorem standalone_cfg_pair_slot_bound (bound a k : Nat) (aBound : a ≤ bound) (kBound : k ≤ bound) :
    a * (bound + 1) + k < standaloneCfgWidth bound := by
  have product := Nat.mul_le_mul_right (bound + 1) aBound
  simp only [standaloneCfgWidth, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at *
  omega

theorem standalone_cfg_block_slot_bound (bound k : Nat) (bounded : k ≤ bound) :
    2 * k + 1 < standaloneCfgWidth bound := by
  unfold standaloneCfgWidth
  omega

theorem standalone_cfg_range_flatmap_order (count : Nat) (body : Nat → List LabeledTableAddress)
    (rank : LabeledTableAddress → Nat)
    (inside : ∀ i, i < count → (body i).Pairwise (fun a b => rank a ≤ rank b))
    (between : ∀ i j, i < j → j < count → ∀ a, a ∈ body i → ∀ b, b ∈ body j → rank a ≤ rank b) :
    ((List.range count).flatMap body).Pairwise (fun a b => rank a ≤ rank b) := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply List.pairwise_append.mpr
    refine ⟨ih (fun i lower => inside i (by omega))
      (fun i j smaller upper => between i j smaller (by omega)), inside n (by omega), ?_⟩
    intro a member b last
    obtain ⟨i, lower, atIndex⟩ := List.mem_flatMap.mp member
    exact between i n (List.mem_range.mp lower) (by omega) a atIndex b last

theorem standalone_cfg_range_map_order (count : Nat) (cell : Nat → LabeledTableAddress)
    (rank : LabeledTableAddress → Nat)
    (ordered : ∀ i j, i < j → j < count → rank (cell i) ≤ rank (cell j)) :
    ((List.range count).map cell).Pairwise (fun a b => rank a ≤ rank b) := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil]
    apply List.pairwise_append.mpr
    refine ⟨ih (fun i j before upper => ordered i j before (by omega)), by simp, ?_⟩
    intro a member b last
    obtain ⟨i, lower, same⟩ := List.mem_map.mp member
    have sameLast : b = cell n := by simpa only [List.mem_singleton] using last
    subst a
    subst b
    exact ordered i n (List.mem_range.mp lower) (by omega)

theorem standalone_cfg_core_row_window (bound v : Nat) (bounded : v ≤ bound)
    (address : LabeledTableAddress) (member : address ∈ standaloneCfgCoreRow v) :
    3 * v * standaloneCfgWidth bound ≤ standaloneCfgRank bound address ∧
      standaloneCfgRank bound address < 3 * (v + 1) * standaloneCfgWidth bound := by
  rw [standaloneCfgCoreRow, List.mem_append] at member
  have width := standalone_cfg_width_positive bound
  rcases member with first | last
  · by_cases small : v < 2
    · simp only [ite_eq_left small, List.not_mem_nil] at first
    · rw [ite_eq_right small, List.mem_append] at first
      rcases first with marked | strong
      · obtain ⟨m, mBound, atRow⟩ := List.mem_flatMap.mp marked
        obtain ⟨k, kBound, same⟩ := List.mem_map.mp atRow
        subst address
        have mSmall := List.mem_range.mp mBound
        have kSmall := List.mem_range.mp kBound
        have total : v - 1 - m + m + 1 = v := by omega
        have slot := standalone_cfg_pair_slot_bound bound m k (by omega) (by omega)
        simp only [standaloneCfgRank]
        rw [total]
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at slot ⊢
        omega
      · have same : address = .strong v := by simpa only [List.mem_singleton] using strong
        subst address
        simp only [standaloneCfgRank, Nat.mul_add, Nat.add_mul, Nat.mul_one]
        omega
  · obtain ⟨i, iBound, atPair⟩ := List.mem_flatMap.mp last
    have small := List.mem_range.mp iBound
    have slot := standalone_cfg_block_slot_bound bound (i + 1) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atPair
    rcases atPair with same | same <;> subst address <;>
      simp only [standaloneCfgRank, Nat.mul_add, Nat.add_mul, Nat.mul_one] <;> omega

theorem standalone_cfg_output_row_window (bound n : Nat) (bounded : n ≤ bound)
    (address : LabeledTableAddress) (member : address ∈ standaloneCfgOutputRow n) :
    3 * (bound + 1) * standaloneCfgWidth bound + 3 * n * standaloneCfgWidth bound ≤ standaloneCfgRank bound address ∧
      standaloneCfgRank bound address <
        3 * (bound + 1) * standaloneCfgWidth bound + 3 * (n + 1) * standaloneCfgWidth bound := by
  rw [standaloneCfgOutputRow, List.mem_append] at member
  have width := standalone_cfg_width_positive bound
  rcases member with first | last
  · obtain ⟨i, iBound, atRow⟩ := List.mem_flatMap.mp first
    obtain ⟨k, kBound, same⟩ := List.mem_map.mp atRow
    subst address
    have iSmall := List.mem_range.mp iBound
    have kSmall := List.mem_range.mp kBound
    have total : n - (i + 1) + (i + 1) = n := by omega
    have slot := standalone_cfg_pair_slot_bound bound (i + 1) k (by omega) (by omega)
    simp only [standaloneCfgRank]
    rw [total]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at slot ⊢
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
    rcases last with same | same <;> subst address <;>
      simp only [standaloneCfgRank, Nat.mul_add, Nat.add_mul, Nat.mul_one] <;> omega

end ReducibleFlow.Formal

