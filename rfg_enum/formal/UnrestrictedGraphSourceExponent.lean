module
public import UnrestrictedGraphCycleArithmetic

@[expose] public section

/-! The actual earlier-index sum in _graph_ci, rather than an assumed
equivalence between two loop orientations. zipIdx supplies every a and
take a supplies exactly the source's indices b < a. -/
namespace ReducibleFlow.Formal

def unrestrictedGraphSourceLower (parts : List Nat) : Nat :=
  (parts.zipIdx.map (fun entry =>
    ((parts.take entry.snd).map (fun earlier => Nat.gcd entry.fst earlier)).sum)).sum

def unrestrictedGraphSourceExponent (loops : Bool) (parts : List Nat) : Nat :=
  2 * unrestrictedGraphSourceLower parts + parts.sum - (if loops then 0 else parts.length)

theorem unrestricted_cycle_sum_add {A : Type} (values : List A) (first second : A → Nat) :
    (values.map (fun a => first a + second a)).sum =
      (values.map first).sum + (values.map second).sum := by
  induction values with
  | nil => rfl
  | cons a values ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem unrestricted_graph_source_lower_cons (a : Nat) (parts : List Nat) :
    unrestrictedGraphSourceLower (a :: parts) =
      (parts.map (fun b => Nat.gcd a b)).sum + unrestrictedGraphSourceLower parts := by
  unfold unrestrictedGraphSourceLower
  rw [List.zipIdx_cons, List.map_cons, List.sum_cons]
  simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]
  rw [List.zipIdx_succ, List.map_map]
  change (parts.zipIdx.map (fun entry =>
    (((a :: parts).take (entry.snd + 1)).map (fun earlier => Nat.gcd entry.fst earlier)).sum)).sum = _
  simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
  rw [unrestricted_cycle_sum_add]
  have first : (parts.zipIdx.map (fun entry => Nat.gcd entry.fst a)).sum =
      (parts.map (fun b => Nat.gcd a b)).sum := by
    have values := List.zipIdx_map_fst 0 parts
    have mapped := congrArg (fun word => (word.map (fun b => Nat.gcd b a)).sum) values
    rw [List.map_map] at mapped
    exact mapped.trans (congrArg List.sum (List.map_congr_left (fun b _ => Nat.gcd_comm b a)))
  rw [first]

theorem unrestricted_graph_source_lower_model (parts : List Nat) :
    unrestrictedGraphSourceLower parts = unrestrictedCycleLowerCross parts := by
  induction parts with
  | nil => rfl
  | cons a parts ih =>
    rw [unrestricted_graph_source_lower_cons, ih]
    rfl

theorem unrestricted_graph_source_exponent_model (loops : Bool) (parts : List Nat) :
    unrestrictedGraphSourceExponent loops parts = unrestrictedGraphCycleExponent loops parts := by
  unfold unrestrictedGraphSourceExponent unrestrictedGraphCycleExponent
  rw [unrestricted_graph_source_lower_model]

end ReducibleFlow.Formal

