module
public import StarGraph

@[expose] public section

namespace DynamicLexBFS.StarCount
open StarGraph GenericForest ForestFamily
open History Completion

def triangular (n : Nat) : Nat := ((List.range n).map (fun v => n-v)).sum

def materialized (n : Nat) : List (List Nat) :=
  (family (projection n)).map (contents id)

def outputSize (n : Nat) : Nat := (materialized n).flatten.length

theorem sum_increase (n : Nat) (L : List Nat) (hL : ∀ v ∈ L, v ≤ n) :
    (L.map (fun v => n+1-v)).sum = (L.map (fun v => n-v)).sum + L.length := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    have hv := hL v List.mem_cons_self
    have ht := ih (fun w hw => hL w (List.mem_cons_of_mem v hw))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ht]
    omega

theorem triangular_zero : triangular 0 = 0 := rfl

theorem triangular_succ (n : Nat) : triangular (n+1) = triangular n + n + 1 := by
  have hs := sum_increase n (List.range n) (fun v hv => Nat.le_of_lt (List.mem_range.mp hv))
  simp only [List.length_range] at hs
  unfold triangular
  rw [List.range_succ, List.map_append, List.sum_append_nat, hs]
  simp

theorem twice_triangular (n : Nat) : 2 * triangular n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangular_succ]
    have he : n * (n+1) + 2*n + 2 = (n+1) * (n+2) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    change 2 * (triangular n+n+1) = (n+1)*(n+2)
    rw [← he]
    omega

theorem triangular_div (n : Nat) : triangular n = n*(n+1)/2 := by
  have he := twice_triangular n
  omega

theorem triangular_bounds (n : Nat) (hn : 0 < n) :
    n*n ≤ 2 * triangular n ∧ triangular n ≤ n*n := by
  have he := twice_triangular n
  have hs : n ≤ n*n := by
    have hh := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
    simpa using hh
  simp only [Nat.mul_add, Nat.mul_one] at he
  omega

theorem member_sizes (n : Nat) (hn : 0 < n) :
    (materialized n).map List.length = (List.range n).map (fun v => n-v) := by
  unfold materialized
  simp only [List.map_map]
  change (family (projection n)).map (fun q => (contents id q).length) = _
  rw [List.map_congr_left (fun q hq => StarGraph.node_length n hn q hq)]
  have he := congrArg (List.map (fun v => n-v)) (actual_projection n hn).1.1
  simpa only [List.map_map, Function.comp_def, StarGraph.order] using he

theorem output_exact (n : Nat) (hn : 0 < n) : outputSize n = triangular n := by
  unfold outputSize
  rw [List.length_flatten, member_sizes n hn]
  rfl

theorem twice_output (n : Nat) (hn : 0 < n) : 2 * outputSize n = n*(n+1) := by
  rw [output_exact n hn]
  exact twice_triangular n

theorem output_div (n : Nat) (hn : 0 < n) : outputSize n = n*(n+1)/2 := by
  rw [output_exact n hn]
  exact triangular_div n

theorem output_quadratic (n : Nat) (hn : 0 < n) :
    n*n ≤ 2 * outputSize n ∧ outputSize n ≤ n*n := by
  rw [output_exact n hn]
  exact triangular_bounds n hn

theorem materialized_slices (n : Nat) (hn : 0 < n) :
    (family (projection n)).map Node.mark = List.range n ∧
    (materialized n).map List.length = (List.range n).map (fun v => n-v) ∧
    (materialized n).flatten.length = n*(n+1)/2 ∧
    n*n ≤ 2 * (materialized n).flatten.length ∧
    (materialized n).flatten.length ≤ n*n := by
  exact ⟨(actual_projection n hn).1.1, member_sizes n hn,
    output_div n hn, (output_quadratic n hn).1, (output_quadratic n hn).2⟩


theorem sum_bound (L : List Nat) (k : Nat) (hL : ∀ v ∈ L, v ≤ k) :
    L.sum ≤ k * L.length := by
  induction L with
  | nil => simp
  | cons v vs ih =>
    have hv := hL v List.mem_cons_self
    have ht := ih (fun w hw => hL w (List.mem_cons_of_mem v hw))
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem generic_member_bound {α : Type} (f : Forest α) (hn : (entries f).Nodup) :
    ((family f).map (contents id)).flatten.length ≤ (entries f).length * (entries f).length := by
  have hsize : ∀ q ∈ family f, (contents id q).length ≤ (entries f).length := by
    intro q hq
    have hc := contents_nodup id f (by simpa [GenericForest.labels] using hn) q hq
    have he := hc.length_le_of_subset (contents_subset id f q hq)
    simpa [GenericForest.labels] using he
  have hlen : (family f).length = (entries f).length := by
    have he := congrArg List.length (family_marks f)
    simpa only [List.length_map] using he
  calc
    ((family f).map (contents id)).flatten.length =
        ((family f).map (fun q => (contents id q).length)).sum := by
      simp only [List.length_flatten, List.map_map, Function.comp_def]
    _ ≤ (entries f).length * ((family f).map (fun q => (contents id q).length)).length := by
      apply sum_bound
      intro v hv
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
      exact hsize q hq
    _ = (entries f).length * (entries f).length := by rw [List.length_map, hlen]


theorem recorded_member_bound {α : Type} [DecidableEq α]
    (E : α → α → Bool) (r : α) (V order : List α) (h : Tree α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V)
    (ho : RootedOrder E r V order)
    (he : Equiv h (History.run E 1 order (Size.initial r V))) :
    ((family (ProjectionProgram.project r h)).map (contents id)).flatten.length ≤
      V.length * V.length := by
  have hl := ProjectionCorrect.stored_order E r V order h hr hn ho he
  have hb := generic_member_bound (ProjectionProgram.project r h) (by rw [hl]; exact ho.2.1)
  rw [hl] at hb
  have hs : order.length ≤ V.length := ho.2.1.length_le_of_subset (by
    intro v hv
    exact reachable_in E r V hc hr v ((ho.2.2.1 v).mpr hv))
  exact Nat.le_trans hb (Nat.mul_le_mul hs hs)

end DynamicLexBFS.StarCount
