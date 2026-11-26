module
public import StandaloneValidHeaderSharedHistory

@[expose] public section

/-! Literal strong-SOME mode body and strong-TWO wrapper over ACTUAL
shared cached kernels. Public SOME n=0 unit is distinct from raw [] error;
TWO n<2 retains ValueError(n) payload. Public SOME own cache is separate. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_unit_word_sorted (n : Nat) : sortedMassList (List.replicate n 1) = List.replicate n 1 :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm a b)
    (sorted_mass_list_ordered _) (List.pairwise_replicate.mpr (Or.inr (Nat.le_refl _))) (sorted_mass_list_permutation _)

noncomputable def standaloneValidHeaderStrongSomePublicValue (n : Nat) : Int :=
  if n = 0 then 1 else (SomewhereStrongNumber n : Int)

def standaloneValidHeaderStrongSomeBody (n : Nat) (caches : StandaloneValidHeaderSharedCaches) :
    Option Int × StandaloneValidHeaderSharedCaches :=
  if n = 0 then (some 1, caches) else standaloneValidHeaderSharedSomeQuery (List.replicate n 1) caches

theorem standalone_valid_header_strong_some_body_models (n : Nat) (caches : StandaloneValidHeaderSharedCaches)
    (models : StandaloneValidHeaderSharedModels caches) :
    (standaloneValidHeaderStrongSomeBody n caches).fst = some (standaloneValidHeaderStrongSomePublicValue n) ∧
      StandaloneValidHeaderSharedModels (standaloneValidHeaderStrongSomeBody n caches).snd := by
  by_cases zero : n = 0
  · rw [standaloneValidHeaderStrongSomeBody, standaloneValidHeaderStrongSomePublicValue, ite_eq_left zero, ite_eq_left zero]
    exact ⟨rfl, models⟩
  · have result := standalone_valid_header_shared_some_query_models (List.replicate n 1)
      (by rw [List.length_replicate]; omega) (standalone_valid_header_unit_word_sorted n) caches models
    have unit := executable_unit_header_count n
    rw [executable_header_mass_exact] at unit
    rw [standaloneValidHeaderStrongSomeBody, standaloneValidHeaderStrongSomePublicValue, ite_eq_right zero, ite_eq_right zero]
    exact ⟨result.1.trans (congrArg (fun value : Nat => some (value : Int)) unit), result.2⟩

theorem standalone_valid_header_strong_some_body_literal_positive (n : Nat) (positive : 0 < n)
    (caches : StandaloneValidHeaderSharedCaches) (models : StandaloneValidHeaderSharedModels caches) :
    (standaloneValidHeaderStrongSomeBody n caches).fst = some (SomewhereStrongNumber n : Int) := by
  have result := (standalone_valid_header_strong_some_body_models n caches models).1
  rw [standaloneValidHeaderStrongSomePublicValue, ite_eq_right (by omega)] at result
  exact result

theorem standalone_valid_header_strong_some_body_empty_unit (caches : StandaloneValidHeaderSharedCaches) :
    standaloneValidHeaderStrongSomeBody 0 caches = (some 1, caches) := rfl

def standaloneValidHeaderStrongTwoBody (n : Nat) (caches : StandaloneValidHeaderSharedCaches) :
    Except Nat (Option Int) × StandaloneValidHeaderSharedCaches :=
  if n < 2 then (.error n, caches) else
    let result := standaloneValidHeaderSharedTwoQuery (1, 1, List.replicate (n - 2) 1) caches
    (.ok result.fst, result.snd)

theorem standalone_valid_header_strong_two_body_error (n : Nat) (small : n < 2) (caches : StandaloneValidHeaderSharedCaches) :
    standaloneValidHeaderStrongTwoBody n caches = (.error n, caches) := by
  rw [standaloneValidHeaderStrongTwoBody, ite_eq_left small]

theorem standalone_valid_header_strong_two_body_models (n : Nat) (size : 2 ≤ n)
    (caches : StandaloneValidHeaderSharedCaches) (models : StandaloneValidHeaderSharedModels caches) :
    (standaloneValidHeaderStrongTwoBody n caches).fst = .ok (some (RootMomentNumber n 2 : Int)) ∧
      StandaloneValidHeaderSharedModels (standaloneValidHeaderStrongTwoBody n caches).snd := by
  have result := standalone_valid_header_shared_two_query_models (1, 1, List.replicate (n - 2) 1)
    (by change 0 < (1 : Nat); decide) (Nat.le_refl _) (standalone_valid_header_unit_word_sorted _) caches models
  have unit := root_moment_two_unit_mass n size
  rw [canonicalTwoHeaderMass, ite_eq_left (Nat.le_refl (1 : Nat)), standalone_valid_header_unit_word_sorted] at unit
  rw [standaloneValidHeaderStrongTwoBody, ite_eq_right (by omega)]
  exact ⟨congrArg Except.ok (result.1.trans (congrArg (fun value : Nat => some (value : Int)) unit.symm)), result.2⟩

theorem standalone_valid_header_strong_some_body_extends (n : Nat) (caches : StandaloneValidHeaderSharedCaches) :
    StandaloneValidHeaderSharedExtends caches (standaloneValidHeaderStrongSomeBody n caches).snd := by
  unfold standaloneValidHeaderStrongSomeBody
  split
  · exact standalone_valid_header_shared_extends_refl caches
  · exact standalone_valid_header_shared_some_extends _ caches

theorem standalone_valid_header_strong_two_body_extends (n : Nat) (caches : StandaloneValidHeaderSharedCaches) :
    StandaloneValidHeaderSharedExtends caches (standaloneValidHeaderStrongTwoBody n caches).snd := by
  unfold standaloneValidHeaderStrongTwoBody
  split
  · exact standalone_valid_header_shared_extends_refl caches
  · exact standalone_valid_header_shared_two_extends _ caches

end ReducibleFlow.Formal

