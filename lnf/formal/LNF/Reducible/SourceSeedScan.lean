module

public import LNF.Reducible.Collect

public section

/-! Literal initial seed validation, including the first invalid slot.
The seed enumeration is an arbitrary order of the physical input set. -/

set_option autoImplicit false
namespace LNF.Reducible
universe u
variable {V : Type u}

@[expose] def sourceSeedScan (I : CollectInputs V) : List V → List V × Bool
  | [] => ([], true)
  | seed :: rest =>
    if I.allowed seed then
      let tail := sourceSeedScan I rest
      (seed :: tail.1, tail.2)
    else ([seed], false)

theorem sourceSeedScan_prefix (I : CollectInputs V) (seeds : List V) :
    ∃ suffix, (sourceSeedScan I seeds).1 ++ suffix = seeds := by
  induction seeds with
  | nil => exact ⟨[], rfl⟩
  | cons seed rest ih =>
    by_cases passed : I.allowed seed = true
    · obtain ⟨suffix, same⟩ := ih
      refine ⟨suffix, ?_⟩
      simpa only [sourceSeedScan, ite_eq_left passed, List.cons_append] using congrArg (List.cons seed) same
    · exact ⟨rest, by simp only [sourceSeedScan, ite_eq_right passed, List.singleton_append]⟩

theorem sourceSeedScan_all_iff (I : CollectInputs V) (seeds : List V) :
    (sourceSeedScan I seeds).2 = true ↔ ∀ seed, seed ∈ seeds → I.allowed seed = true := by
  induction seeds with
  | nil => simp [sourceSeedScan]
  | cons seed rest ih =>
    by_cases passed : I.allowed seed = true <;> simp [sourceSeedScan, passed, ih]

theorem sourceSeedScan_check (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (seeds : List V) (representation : ∀ key, key ∈ seeds ↔ I.seeds key = true) :
    (sourceSeedScan I seeds).2 = allImplies I.vertices I.seeds I.allowed := by
  apply Bool.eq_iff_iff.mpr
  rw [sourceSeedScan_all_iff, allImplies_true _ registered]
  constructor
  · intro valid key seeded
    exact valid key ((representation key).mpr seeded)
  · intro valid key present
    exact valid key ((representation key).mp present)

theorem sourceSeedScan_success_scanned (I : CollectInputs V) (seeds : List V)
    (passed : (sourceSeedScan I seeds).2 = true) : (sourceSeedScan I seeds).1 = seeds := by
  induction seeds with
  | nil => rfl
  | cons seed rest ih =>
    have valid := (sourceSeedScan_all_iff I (seed :: rest)).mp passed
    have head := valid seed List.mem_cons_self
    have tail : (sourceSeedScan I rest).2 = true := by
      simpa only [sourceSeedScan, ite_eq_left head] using passed
    simpa only [sourceSeedScan, ite_eq_left head] using congrArg (List.cons seed) (ih tail)

theorem sourceSeedScan_length (I : CollectInputs V) (seeds : List V) :
    (sourceSeedScan I seeds).1.length ≤ seeds.length := by
  obtain ⟨suffix, same⟩ := sourceSeedScan_prefix I seeds
  have sizes := congrArg List.length same
  simp only [List.length_append] at sizes
  omega

end LNF.Reducible
