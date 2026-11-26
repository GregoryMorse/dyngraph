module
public import ExecutableMassAssemblies
public import MassBaseCases

@[expose] public section

namespace ReducibleFlow.Formal

def executableMassCycleTerm (weights : List Nat) : Int :=
  AlternatingSign (weights.length + 1) *
    ((Factorial (weights.length - 1) * (weights.map (fun w => 2 ^ w - 1)).prod : Nat) : Int)

def compactHeaderMassFuel : Nat → List Nat → Int
  | 0, _ => 0
  | _ + 1, [] => 0
  | _ + 1, [_] => 1
  | fuel + 1, head :: next :: tail =>
    let weights := head :: next :: tail
    executableMassCycleTerm weights +
      ((compactMassAssemblies weights).map (fun term => term.snd *
        (if term.fst.length < weights.length then
          AlternatingSign (weights.length - term.fst.length + 1) * compactHeaderMassFuel fuel term.fst
        else 0))).sum

def compactHeaderMass (weights : List Nat) : Nat :=
  (compactHeaderMassFuel weights.length weights).toNat

theorem list_header_mass_empty : listHeaderMass [] = 0 := by
  classical
  have empty : ∀ graph : SomewhereStrongGraph (Fin 0), False := by
    intro graph
    obtain ⟨root, _⟩ := graph.property
    exact Fin.elim0 root
  have listing := finite_listing_empty (somewhereStrongGraphListing (finListing 0)) empty
  unfold listHeaderMass
  simp only [List.length_nil]
  unfold unpointedHeaderMass
  rw [listing]
  rfl

theorem list_header_mass_singleton (w : Nat) : listHeaderMass [w] = 1 :=
  singleton_header_mass (finListing 1) (fin_listing_length 1) _

theorem list_mass_assembly_value_bounded (weights : List Nat) (first second : List Nat → Int)
    (same : ∀ state, state.length ≤ weights.length → first state = second state) :
    listMassAssemblySum weights first = listMassAssemblySum weights second := by
  unfold listMassAssemblySum massAssemblySum
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  apply congrArg (fun n => partitionKernelCoefficient _ partition _ vector * n)
  apply same
  unfold partitionSortedMassState
  rw [sorted_mass_list_length, List.length_map]
  exact Nat.le_trans (partition_block_count_bound (finListing weights.length) partition)
    (by rw [fin_listing_length]; exact Nat.le_refl _)

theorem list_header_mass_assembly_recurrence (weights : List Nat) (size : 2 ≤ weights.length) :
    (listHeaderMass weights : Int) = executableMassCycleTerm weights +
      listMassAssemblySum weights (inverseAssemblyValue weights.length) := by
  let vertices := finListing weights.length
  let mass : Fin weights.length → Nat := fun i => weights[i.val]'i.isLt
  let anchor : Fin weights.length := ⟨0, by omega⟩
  have recurrence := assembled_inverse_mass_recurrence vertices anchor mass (by rw [fin_listing_length]; exact size)
  rw [mass_assembly_list_state, indexed_mass_values, fin_listing_length] at recurrence
  have capacities : vertices.elements.map (fun i => 2 ^ mass i - 1) = weights.map (fun w => 2 ^ w - 1) := by
    have mapped := congrArg (List.map (fun w => 2 ^ w - 1)) (indexed_mass_values weights)
    rw [List.map_map] at mapped
    exact mapped
  rw [capacities] at recurrence
  exact recurrence

set_option maxHeartbeats 1200000 in
/-- The executable signed recurrence computes the actual weighted
valid-header graph count for every mass tuple, with no precomputed counts. -/
theorem compact_header_mass_fuel_exact (fuel : Nat) (weights : List Nat)
    (enough : weights.length ≤ fuel) : compactHeaderMassFuel fuel weights = (listHeaderMass weights : Int) := by
  induction fuel generalizing weights with
  | zero =>
    have empty : weights = [] := List.length_eq_zero_iff.mp (by omega)
    subst weights
    rw [compactHeaderMassFuel, list_header_mass_empty]
    rfl
  | succ fuel ih =>
    cases weights with
    | nil => rw [compactHeaderMassFuel, list_header_mass_empty]; rfl
    | cons head tail =>
      cases tail with
      | nil => rw [compactHeaderMassFuel, list_header_mass_singleton]; rfl
      | cons next rest =>
        let weights := head :: next :: rest
        have size : 2 ≤ weights.length := by simp [weights]
        have evaluations :
            listMassAssemblySum weights (fun state =>
              if state.length < weights.length then
                AlternatingSign (weights.length - state.length + 1) * compactHeaderMassFuel fuel state else 0) =
              listMassAssemblySum weights (inverseAssemblyValue weights.length) := by
          apply list_mass_assembly_value_bounded
          intro state bounded
          unfold inverseAssemblyValue
          by_cases smaller : state.length < weights.length
          · have different : state.length ≠ weights.length := by omega
            have stateFuel : state.length ≤ fuel := by
              change weights.length ≤ fuel + 1 at enough
              omega
            rw [if_pos smaller, if_neg different, ih state stateFuel]
          · have equal : state.length = weights.length := by omega
            rw [if_neg smaller, if_pos equal]
        change executableMassCycleTerm weights +
          ((compactMassAssemblies weights).map (fun term => term.snd *
            (if term.fst.length < weights.length then
              AlternatingSign (weights.length - term.fst.length + 1) * compactHeaderMassFuel fuel term.fst
            else 0))).sum = _
        rw [executable_mass_assemblies_exact weights (fun state =>
          if state.length < weights.length then
            AlternatingSign (weights.length - state.length + 1) * compactHeaderMassFuel fuel state else 0), evaluations]
        exact (list_header_mass_assembly_recurrence weights size).symm

theorem executable_header_mass_exact (weights : List Nat) : compactHeaderMass weights = listHeaderMass weights := by
  unfold compactHeaderMass
  rw [compact_header_mass_fuel_exact weights.length weights (Nat.le_refl _), Int.toNat_natCast]

theorem executable_header_mass_nonnegative (fuel : Nat) (weights : List Nat) (enough : weights.length ≤ fuel) :
    0 ≤ compactHeaderMassFuel fuel weights := by
  rw [compact_header_mass_fuel_exact fuel weights enough]
  exact Int.natCast_nonneg _

theorem executable_unit_header_count (n : Nat) :
    compactHeaderMass (List.replicate n 1) = SomewhereStrongNumber n := by
  rw [executable_header_mass_exact]
  have state := header_mass_list_state (finListing n) (fun _ => 1)
  change unpointedHeaderMass (finListing n) (fun _ => 2 ^ (1 : Nat) - 1) =
    listHeaderMass ((finListing n).elements.map (Function.const (Fin n) 1)) at state
  rw [List.map_const, fin_listing_length] at state
  exact state.symm.trans (unit_input_existential_count n)

end ReducibleFlow.Formal

