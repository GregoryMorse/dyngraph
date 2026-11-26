module
public import LevelRecursiveAssemblyPlainCoefficientBridge
public import PrueferWordSums

@[expose] public section

/-! A complete executable plain-key loop. Its bounds follow from the
entire finite assembly carrier, not from sampling graphs or parent sizes. -/
namespace ReducibleFlow.Formal

universe u w

theorem weighted_tag_grouping_nat {A : Type u} {B : Type w} [DecidableEq B]
    (population : List A) (tags : FiniteListing B) (tag : A → B) (weight : A → Nat) (value : B → Nat) :
    (population.map (fun a => weight a * value (tag a))).sum =
    (tags.elements.map (fun b => (population.map (fun a => if tag a = b then weight a else 0)).sum * value b)).sum := by
  have each : ∀ a, weight a * value (tag a) =
      (tags.elements.map (fun b => if tag a = b then weight a * value b else 0)).sum := by
    intro a
    have masks : (fun b => if tag a = b then weight a * value b else 0) =
        (fun b => if b = tag a then weight a * value (tag a) else 0) := by
      funext b
      by_cases same : tag a = b
      · subst b
        rfl
      · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]
    rw [masks]
    exact (sum_map_single_weight tags.nodup (tag a) (tags.complete _) _).symm
  refine (congrArg List.sum (List.map_congr_left (fun a _ => each a))).trans
    ((sum_map_exchange population tags.elements _).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  have factors : (fun a => if tag a = b then weight a * value b else 0) =
      (fun a => (if tag a = b then weight a else 0) * value b) := by
    funext a
    by_cases same : tag a = b <;> simp only [same, ite_true, ite_false, Nat.zero_mul]
  rw [factors, sum_map_mul_right_nat]

abbrev LevelAssemblyFinitePlainKey (cones frees : Nat) := Fin (cones + frees + 1) × Fin (frees + 1) × Bool

def levelAssemblyFinitePlainKeyListing (cones frees : Nat) : FiniteListing (LevelAssemblyFinitePlainKey cones frees) :=
  productListing (finListing (cones + frees + 1)) (productListing (finListing (frees + 1)) boolListing)

def levelAssemblyFinitePlainKeyValue {cones frees : Nat} (key : LevelAssemblyFinitePlainKey cones frees) : Nat × Nat × Bool :=
  (key.1.val, key.2.1.val, key.2.2)

open Classical

theorem level_assembly_plain_key_degree_bound {cones frees : Nat}
    (data : LevelAssemblyData (Fin cones) (Fin frees)) (ret : Option (Fin frees)) :
    (levelAssemblyPlainKey (finListing cones) (finListing frees) data ret).1 ≤ cones + frees := by
  have bound := selection_size_bound (sumListing (finListing cones) (finListing frees)).elements data.direct
  simpa only [levelAssemblyPlainKey, sumListing, List.length_append, List.length_map, fin_listing_length] using bound

theorem level_assembly_plain_key_return_bound {cones frees : Nat}
    (data : LevelAssemblyData (Fin cones) (Fin frees)) (ret : Option (Fin frees)) :
    (levelAssemblyPlainKey (finListing cones) (finListing frees) data ret).2.1 ≤ frees := by
  cases ret with
  | none => exact Nat.zero_le frees
  | some r =>
      have bound := selection_size_bound (finListing frees).elements (fun f => data.freeEdges f (.inr r))
      rw [fin_listing_length] at bound
      exact bound

noncomputable def levelAssemblyFinitePlainKeyOfData {cones frees : Nat}
    (data : LevelAssemblyData (Fin cones) (Fin frees)) (ret : Option (Fin frees)) : LevelAssemblyFinitePlainKey cones frees :=
  (⟨(levelAssemblyPlainKey (finListing cones) (finListing frees) data ret).1,
      Nat.lt_succ_of_le (level_assembly_plain_key_degree_bound data ret)⟩,
    ⟨(levelAssemblyPlainKey (finListing cones) (finListing frees) data ret).2.1,
      Nat.lt_succ_of_le (level_assembly_plain_key_return_bound data ret)⟩,
    (levelAssemblyPlainKey (finListing cones) (finListing frees) data ret).2.2)

theorem level_assembly_finite_plain_key_value_of_data {cones frees : Nat}
    (data : LevelAssemblyData (Fin cones) (Fin frees)) (ret : Option (Fin frees)) :
    levelAssemblyFinitePlainKeyValue (levelAssemblyFinitePlainKeyOfData data ret) =
      levelAssemblyPlainKey (finListing cones) (finListing frees) data ret := rfl

theorem level_assembly_finite_plain_key_value_injective {cones frees : Nat}
    (first second : LevelAssemblyFinitePlainKey cones frees)
    (same : levelAssemblyFinitePlainKeyValue first = levelAssemblyFinitePlainKeyValue second) : first = second := by
  apply Prod.ext
  · apply Fin.ext
    exact congrArg (fun key : Nat × Nat × Bool => key.1) same
  · apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun key : Nat × Nat × Bool => key.2.1) same
    · exact congrArg (fun key : Nat × Nat × Bool => key.2.2) same

theorem level_assembly_finite_plain_key_eq_iff {cones frees : Nat}
    (data : LevelAssemblyData (Fin cones) (Fin frees)) (ret : Option (Fin frees))
    (key : LevelAssemblyFinitePlainKey cones frees) :
    levelAssemblyFinitePlainKeyOfData data ret = key ↔
      levelAssemblyPlainKey (finListing cones) (finListing frees) data ret = levelAssemblyFinitePlainKeyValue key := by
  constructor
  · intro same
    exact congrArg levelAssemblyFinitePlainKeyValue same
  · intro same
    exact level_assembly_finite_plain_key_value_injective _ _ same

end ReducibleFlow.Formal

