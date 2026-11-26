module
public import HeaderMassControls

@[expose] public section

namespace ReducibleFlow.Formal

abbrev HeaderMassCache := List (List Nat × Int)

def headerMassCacheFind (weights : List Nat) : HeaderMassCache → Option Int
  | [] => none
  | (key, value) :: rest => if key = weights then some value else headerMassCacheFind weights rest

def HeaderMassCacheValid (cache : HeaderMassCache) : Prop :=
  ∀ entry, entry ∈ cache → entry.snd = (listHeaderMass entry.fst : Int)

theorem header_mass_cache_lookup_sound (cache : HeaderMassCache) (valid : HeaderMassCacheValid cache)
    (weights : List Nat) (value : Int) (found : headerMassCacheFind weights cache = some value) :
    value = (listHeaderMass weights : Int) := by
  induction cache with
  | nil => cases found
  | cons entry rest ih =>
    rcases entry with ⟨key, stored⟩
    by_cases same : key = weights
    · simp only [headerMassCacheFind, if_pos same] at found
      have storedValue := Option.some.inj found
      have exactValue := valid (key, stored) (List.mem_cons_self)
      rw [same, storedValue] at exactValue
      exact exactValue
    · simp only [headerMassCacheFind, if_neg same] at found
      exact ih (fun entry member => valid entry (List.mem_cons.mpr (Or.inr member))) found

def cachedHeaderMass (cache : HeaderMassCache) (weights : List Nat) : Int :=
  match headerMassCacheFind weights cache with
  | some value => value
  | none => (compactHeaderMass weights : Int)

theorem cached_header_mass_exact (cache : HeaderMassCache) (valid : HeaderMassCacheValid cache)
    (weights : List Nat) : cachedHeaderMass cache weights = (listHeaderMass weights : Int) := by
  unfold cachedHeaderMass
  cases found : headerMassCacheFind weights cache with
  | none => exact congrArg Int.ofNat (executable_header_mass_exact weights)
  | some value => exact header_mass_cache_lookup_sound cache valid weights value found

theorem header_mass_cache_insert_valid (cache : HeaderMassCache) (valid : HeaderMassCacheValid cache)
    (weights : List Nat) : HeaderMassCacheValid ((weights, cachedHeaderMass cache weights) :: cache) := by
  intro entry member
  rcases List.mem_cons.mp member with same | old
  · subst entry
    exact cached_header_mass_exact cache valid weights
  · exact valid entry old

def headerMassCacheRequests : List (List Nat) → HeaderMassCache → List Int × HeaderMassCache
  | [], cache => ([], cache)
  | weights :: rest, cache =>
    let value := cachedHeaderMass cache weights
    let suffix := headerMassCacheRequests rest ((weights, value) :: cache)
    (value :: suffix.fst, suffix.snd)

theorem header_mass_cache_requests_exact (requests : List (List Nat)) (cache : HeaderMassCache)
    (valid : HeaderMassCacheValid cache) :
    (headerMassCacheRequests requests cache).fst = requests.map (fun state => (listHeaderMass state : Int)) ∧
      HeaderMassCacheValid (headerMassCacheRequests requests cache).snd := by
  induction requests generalizing cache with
  | nil => exact ⟨rfl, valid⟩
  | cons weights rest ih =>
    have nextValid := header_mass_cache_insert_valid cache valid weights
    have suffix := ih ((weights, cachedHeaderMass cache weights) :: cache) nextValid
    change cachedHeaderMass cache weights :: (headerMassCacheRequests rest
      ((weights, cachedHeaderMass cache weights) :: cache)).fst = _ ∧ _
    exact ⟨by rw [suffix.1, cached_header_mass_exact cache valid weights]; rfl, suffix.2⟩

theorem empty_header_mass_cache_valid : HeaderMassCacheValid [] := by
  intro entry member
  cases member

theorem cached_inverse_mass_recurrence (weights : List Nat) (size : 2 ≤ weights.length)
    (cache : HeaderMassCache) (valid : HeaderMassCacheValid cache) :
    (listHeaderMass weights : Int) = executableMassCycleTerm weights +
      ((compactMassAssemblies weights).map (fun term => term.snd *
        (if term.fst.length = weights.length then 0 else
          AlternatingSign (weights.length - term.fst.length + 1) * cachedHeaderMass cache term.fst))).sum := by
  have recurrence := list_header_mass_assembly_recurrence weights size
  rw [← executable_mass_assemblies_exact weights (inverseAssemblyValue weights.length)] at recurrence
  refine recurrence.trans ?_
  apply congrArg (fun n => executableMassCycleTerm weights + n)
  apply congrArg List.sum
  apply List.map_congr_left
  intro term _
  rw [cached_header_mass_exact cache valid term.fst]
  rfl

end ReducibleFlow.Formal

