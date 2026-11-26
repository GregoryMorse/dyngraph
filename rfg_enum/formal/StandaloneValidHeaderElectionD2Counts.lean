module
public import StandaloneValidHeaderElectionB2History
public import SignedColoredAcyclicArithmetic
public import StandaloneLabeledCfgOperatorModels

@[expose] public section

/-! Exact D2 source loop ranges and FULL signed inventory recurrence.
Above-bound profiles remain included; source low-vp terms vanish from
actual colored-partition support, not an added algorithmic guard. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderElectionD2Indices (key : StandaloneValidHeaderElectionB2Key) : List StandaloneValidHeaderElectionB2Key :=
  (List.range (key.snd.fst + 1)).flatMap (fun kup =>
    (List.range (key.snd.snd + 1)).flatMap (fun kmp =>
      if kup + kmp = 0 then [] else
      (List.range' (kup + kmp) (key.fst + 1 - (kup + kmp))).map (fun vp => (vp, kup, kmp))))

theorem standalone_valid_header_election_d2_actual_indices (key selected : StandaloneValidHeaderElectionB2Key)
    (member : selected ∈ standaloneValidHeaderElectionD2Indices key) :
    selected.snd.fst ≤ key.snd.fst ∧ selected.snd.snd ≤ key.snd.snd ∧
      0 < selected.snd.fst + selected.snd.snd ∧ selected.snd.fst + selected.snd.snd ≤ selected.fst ∧
        selected.fst ≤ key.fst ∧ key.fst - selected.fst < key.fst := by
  obtain ⟨a, first, member⟩ := List.mem_flatMap.mp member
  obtain ⟨b, second, member⟩ := List.mem_flatMap.mp member
  by_cases empty : a + b = 0
  · rw [ite_eq_left empty] at member
    cases member
  · rw [ite_eq_right empty] at member
    obtain ⟨s, within, same⟩ := List.mem_map.mp member
    subst selected
    have ab := List.mem_range.mp first
    have bb := List.mem_range.mp second
    have sb := List.mem_range'.mp within
    dsimp only
    omega

theorem standalone_valid_header_election_d2_above_bound_term (ordinary correction : Nat → Int)
    (n s ku km a b : Nat) (large : n < ku + km) (first : a ≤ ku) (second : b ≤ km) (within : s ≤ n) :
    signedColoredSourceRecurrenceTerm ordinary correction n s ku km a b = 0 := by
  by_cases tooMany : s < a + b
  · exact signed_colored_source_too_many_blocks_term ordinary correction n s ku km a b tooMany
  · have remaining : n - s < (ku - a) + (km - b) := by omega
    rw [signedColoredSourceRecurrenceTerm,
      signed_colored_acyclic_inventory_number_above_bound ordinary correction (n - s) (ku - a) (km - b) remaining,
      Int.mul_zero]

theorem standalone_valid_header_election_d2_full_profile_recurrence (ordinary correction : Nat → Int)
    (n ku km : Nat) (positive : 0 < n) :
    SignedColoredAcyclicInventoryNumber ordinary correction n ku km =
      IntPrefixSum (ku + 1) (fun a => IntPrefixSum (km + 1) (fun b =>
        IntPrefixSum (n + 1) (fun s => signedColoredSourceRecurrenceTerm ordinary correction n s ku km a b))) := by
  by_cases large : n < ku + km
  · rw [signed_colored_acyclic_inventory_number_above_bound ordinary correction n ku km large]
    symm
    refine (int_prefix_sum_congr _ _ (fun _ => 0) ?_).trans (sum_map_zero_integer _)
    intro a bounded
    refine (int_prefix_sum_congr _ _ (fun _ => 0) ?_).trans (sum_map_zero_integer _)
    intro b boundedB
    refine (int_prefix_sum_congr _ _ (fun _ => 0) ?_).trans (sum_map_zero_integer _)
    intro s boundedS
    exact standalone_valid_header_election_d2_above_bound_term ordinary correction n s ku km a b large (by omega) (by omega) (by omega)
  · exact signed_colored_source_recurrence_all_sizes ordinary correction n ku km positive (by omega) (by omega)

theorem standalone_valid_header_election_d2_source_sign (kp : Nat) (positive : 0 < kp) :
    (if kp % 2 = 1 then (1 : Int) else -1) = nonemptySourceSign kp := by
  rw [nonemptySourceSign, ite_eq_right (show kp ≠ 0 by omega), standalone_cfg_source_sign]

theorem standalone_valid_header_election_d2_vp_sum (ordinary correction : Nat → Int)
    (n ku km a b : Nat) :
    ((List.range' (a + b) (n + 1 - (a + b))).map
      (fun s => signedColoredSourceRecurrenceTerm ordinary correction n s ku km a b)).sum =
      IntPrefixSum (n + 1) (fun s => signedColoredSourceRecurrenceTerm ordinary correction n s ku km a b) := by
  by_cases within : a + b ≤ n + 1
  · have split := int_prefix_sum_split (a + b) (n + 1 - (a + b))
      (fun s => signedColoredSourceRecurrenceTerm ordinary correction n s ku km a b)
    rw [show a + b + (n + 1 - (a + b)) = n + 1 by omega] at split
    have zeros : IntPrefixSum (a + b) (fun s => signedColoredSourceRecurrenceTerm ordinary correction n s ku km a b) = 0 :=
      (int_prefix_sum_congr _ _ (fun _ => 0) (fun s bounded =>
        signed_colored_source_too_many_blocks_term ordinary correction n s ku km a b bounded)).trans (sum_map_zero_integer _)
    rw [zeros, Int.zero_add, standalone_cfg_prefix_as_range (n + 1 - (a + b))
      (fun i => signedColoredSourceRecurrenceTerm ordinary correction n (a + b + i) ku km a b)] at split
    rw [List.range'_eq_map_range, List.map_map]
    exact split.symm
  · have empty : n + 1 - (a + b) = 0 := by omega
    rw [empty, List.range'_zero, List.map_nil, List.sum_nil]
    symm
    exact (int_prefix_sum_congr _ _ (fun _ => 0) (fun s bounded =>
      signed_colored_source_too_many_blocks_term ordinary correction n s ku km a b (by omega))).trans (sum_map_zero_integer _)

theorem standalone_valid_header_election_d2_index_sum (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (positive : 0 < key.fst) :
    ((standaloneValidHeaderElectionD2Indices key).map (fun selected =>
      signedColoredSourceRecurrenceTerm ordinary correction key.fst selected.fst key.snd.fst key.snd.snd selected.snd.fst selected.snd.snd)).sum =
        SignedColoredAcyclicInventoryNumber ordinary correction key.fst key.snd.fst key.snd.snd := by
  have flattenSum (input : List Nat) (branch : Nat → List Int) :
      (input.flatMap branch).sum = (input.map (fun i => (branch i).sum)).sum := by
    induction input with
    | nil => rfl
    | cons head tail ih => rw [List.flatMap_cons, List.sum_append, ih]; rfl

  rw [standalone_valid_header_election_d2_full_profile_recurrence ordinary correction _ _ _ positive,
    standalone_cfg_prefix_as_range]
  unfold standaloneValidHeaderElectionD2Indices
  rw [List.map_flatMap, flattenSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [standalone_cfg_prefix_as_range, List.map_flatMap, flattenSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  by_cases empty : a + b = 0
  · rw [ite_eq_left empty, List.map_nil, List.sum_nil]
    have first : a = 0 := by omega
    have second : b = 0 := by omega
    rw [first, second]
    symm
    exact (int_prefix_sum_congr _ _ (fun _ => 0) (fun s _ =>
      signed_colored_source_no_source_term ordinary correction _ s _ _)).trans (sum_map_zero_integer _)
  · rw [ite_eq_right empty, List.map_map]
    exact standalone_valid_header_election_d2_vp_sum ordinary correction key.fst key.snd.fst key.snd.snd a b

end ReducibleFlow.Formal

