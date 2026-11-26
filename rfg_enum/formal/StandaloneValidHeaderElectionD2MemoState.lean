module
public import StandaloneValidHeaderElectionD2Row

@[expose] public section

/-! Literal BOTH initial dictionaries and D2 own stores preserve the
mandatory empty-unit seed. Source zero-vertex misses have nonzero color
profiles; no artificial empty-cache model supplies the empty value. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderElectionD2Initial : StandaloneValidHeaderElectionD2Caches :=
  (standaloneValidHeaderElectionB2Initial, standaloneValidHeaderElectionB2Initial)

theorem standalone_valid_header_election_d2_initial_models (ordinary correction : Nat → Int) :
    StandaloneValidHeaderElectionD2Models ordinary correction standaloneValidHeaderElectionD2Initial := by
  have correct : (1 : Int) = standaloneValidHeaderElectionD2Value ordinary correction (0, 0, 0) := by
    rw [standaloneValidHeaderElectionD2Value, signed_colored_acyclic_inventory_number_zero, ite_eq_left ⟨rfl, rfl⟩]
  exact ⟨⟨standalone_valid_header_scalar_store_models _ [] (standalone_valid_header_scalar_empty_models _) (0, 0, 0) 1 correct, rfl⟩,
    standalone_valid_header_election_b2_initial_models ordinary correction⟩

theorem standalone_valid_header_election_d2_store_models (ordinary correction : Nat → Int)
    (caches : StandaloneValidHeaderElectionD2Caches) (models : StandaloneValidHeaderElectionD2Models ordinary correction caches)
    (key : StandaloneValidHeaderElectionB2Key) (value : Int)
    (correct : value = standaloneValidHeaderElectionD2Value ordinary correction key) :
    StandaloneValidHeaderElectionD2Models ordinary correction
      (standaloneValidHeaderScalarStore key value caches.fst, caches.snd) := by
  have counted := standalone_valid_header_scalar_store_models _ _ models.1.1 key value correct
  have present : (0, 0, 0) ∈ caches.fst.map Prod.fst := by
    obtain ⟨before, after, shape, _⟩ := List.lookup_eq_some_iff.mp models.1.2
    apply List.mem_map.mpr
    refine ⟨((0, 0, 0), (1 : Int)), ?_, rfl⟩
    rw [shape]
    simp
  have kept := standalone_valid_header_scalar_store_keeps_key caches.fst key (0, 0, 0) value present
  constructor
  · constructor
    · exact counted
    · cases found : (standaloneValidHeaderScalarStore key value caches.fst).lookup (0, 0, 0) with
      | some result =>
        have named := standalone_valid_header_scalar_lookup _ _ counted (0, 0, 0) result found
        rw [standaloneValidHeaderElectionD2Value, signed_colored_acyclic_inventory_number_zero, ite_eq_left ⟨rfl, rfl⟩] at named
        exact congrArg some named
      | none =>
        obtain ⟨entry, inside, same⟩ := List.mem_map.mp kept
        have different := (List.lookup_eq_none_iff.mp found) entry inside
        rw [same] at different
        simp only [bne_self_eq_false] at different
        cases different
  · exact models.2

theorem standalone_valid_header_election_d2_zero_vertex_indices (key : StandaloneValidHeaderElectionB2Key)
    (zero : key.fst = 0) : standaloneValidHeaderElectionD2Indices key = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro selected member
  have bounds := standalone_valid_header_election_d2_actual_indices key selected member
  omega

theorem standalone_valid_header_election_d2_zero_vertex_miss_count (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (zero : key.fst = 0)
    (caches : StandaloneValidHeaderElectionD2Caches) (models : StandaloneValidHeaderElectionD2Models ordinary correction caches)
    (missing : caches.fst.lookup key = none) : (0 : Int) = standaloneValidHeaderElectionD2Value ordinary correction key := by
  have notUnit : ¬ (key.snd.fst = 0 ∧ key.snd.snd = 0) := by
    intro empty
    have unit : key = (0, 0, 0) := Prod.ext zero (Prod.ext empty.1 empty.2)
    rw [unit, models.1.2] at missing
    cases missing
  rw [standaloneValidHeaderElectionD2Value, zero, signed_colored_acyclic_inventory_number_zero, ite_eq_right notUnit]

end ReducibleFlow.Formal

