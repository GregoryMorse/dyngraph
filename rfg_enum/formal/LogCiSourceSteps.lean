module
public import MobiusSourceTrial
public import PrimitiveLogSourceExecution

@[expose] public section

/-! The actual _log_ci divisor loop and full sorted dilated-key writes.
The arithmetic Mobius cancellation/count inversion is not assumed here. -/
namespace ReducibleFlow.Formal

def logCiSourceFactor (n d : Nat) : Int := nativeSignedFactorialDilationFactor (mobiusSource d) n d

def logCiSourceEntry (d : Nat) (factor : Int) (entry : List Nat × Int) : List Nat × Int :=
  (sortedMassList (entry.fst.map (fun x => x * d)), factor * entry.snd)

def logCiSourceSteps (primitive : List GgfWordTable) (n : Nat) : GgfWordTable :=
  (List.finRange n).flatMap (fun index =>
    let d := index.val + 1
    if n % d = 0 then
      let factor := logCiSourceFactor n d
      if factor = 0 then []
      else (primitive.getD (n / d) []).map (logCiSourceEntry d factor)
    else [])

def logCiSourceLevel (primitive : List GgfWordTable) (n : Nat) : GgfWordTable :=
  ggfDictionaryAccumulate (logCiSourceSteps primitive n) []

def logCiSourceCoefficient (primitive : List GgfWordTable) (n : Nat) (key : List Nat) : Int :=
  IntPrefixSum n (fun index =>
    let d := index + 1
    if n % d = 0 then
      ((primitive.getD (n / d) []).map (fun entry =>
        if sortedMassList (entry.fst.map (fun x => x * d)) = key then
          logCiSourceFactor n d * entry.snd else 0)).sum
    else 0)

theorem log_ci_source_steps_complete_weight (primitive : List GgfWordTable) (n : Nat) (key : List Nat) :
    weightedTableLookup (logCiSourceSteps primitive n) key = logCiSourceCoefficient primitive n key := by
  unfold weightedTableLookup weightedTableObservation logCiSourceSteps logCiSourceCoefficient IntPrefixSum
  rw [flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro index _
  dsimp only
  by_cases divides : n % (index.val + 1) = 0
  · rw [ite_eq_left divides, ite_eq_left divides]
    by_cases zero : logCiSourceFactor n (index.val + 1) = 0
    · rw [ite_eq_left zero]
      simp only [List.map_nil, List.sum_nil, zero, Int.zero_mul, ite_self]
      induction primitive.getD (n / (index.val + 1)) [] with
      | nil => rfl
      | cons entry tail ih => simpa only [List.map_cons, List.sum_cons, Int.zero_add] using ih
    · rw [ite_eq_right zero, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro entry _
      by_cases hit : sortedMassList (entry.fst.map (fun x => x * (index.val + 1))) = key
      · simp only [Function.comp_def, logCiSourceEntry, hit, ite_eq_left, Int.mul_one]
      · simp only [Function.comp_def, logCiSourceEntry, hit, ite_false, Int.mul_zero]
  · rw [ite_eq_right divides, ite_eq_right divides]
    rfl

theorem log_ci_source_level_unique (primitive : List GgfWordTable) (n : Nat) :
    ((logCiSourceLevel primitive n).map Prod.fst).Nodup :=
  ggf_dictionary_accumulate_unique _ [] (by simp)

theorem log_ci_source_level_complete_lookup (primitive : List GgfWordTable) (n : Nat) (key : List Nat) :
    ggfDictionaryLookup (logCiSourceLevel primitive n) key = logCiSourceCoefficient primitive n key := by
  rw [ggf_dictionary_lookup_model _ key (log_ci_source_level_unique primitive n)]
  have observation := ggf_dictionary_accumulate_observation (logCiSourceSteps primitive n) []
    (fun word => if word = key then 1 else 0)
  change weightedTableLookup (logCiSourceLevel primitive n) key =
    0 + weightedTableLookup (logCiSourceSteps primitive n) key at observation
  rw [observation, Int.zero_add, log_ci_source_steps_complete_weight]

theorem log_ci_source_divisor_read_bounds (n : Nat) (index : Fin n)
    (divides : n % (index.val + 1) = 0) :
    0 < index.val + 1 ∧ index.val + 1 ≤ n ∧ 0 < n / (index.val + 1) ∧ n / (index.val + 1) ≤ n := by
  have bounded := index.isLt
  have product := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero divides)
  have quotient := Nat.div_le_self n (index.val + 1)
  have positive : 0 < n / (index.val + 1) := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.zero_mul] at product
    omega
  omega

theorem log_ci_source_factor_exact (n : Nat) (index : Fin n)
    (divides : n % (index.val + 1) = 0) :
    logCiSourceFactor n (index.val + 1) =
      mobiusSource (index.val + 1) * (nativeFactorialDilationFactor n (index.val + 1) : Int) := by
  have bounds := log_ci_source_divisor_read_bounds n index divides
  have product : (index.val + 1) * (n / (index.val + 1)) = n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero divides)
  have exactFactor := native_signed_factorial_dilation_exact (mobiusSource (index.val + 1))
    (index.val + 1) (n / (index.val + 1)) bounds.1 bounds.2.2.1
  rw [product] at exactFactor
  exact exactFactor

end ReducibleFlow.Formal

