module

public import LNF.Reducible.SourceNativeIntegerRegistryGraphAdd

public section

/-! Owning pointer multiplicity, retaining identities through the literal
virgin write and callback-free rehash. This is distinct from value membership:
an existing equal integer does not acquire the incoming query identity. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourceSetOwnedIdentities (entries : List (PythonSetProbeEntry V)) : List Nat :=
  entries.filterMap (fun entry => match entry with | .active _ pointer _ => some pointer | _ => none)

theorem sourceSetOwnedIdentities_append (first second : List (PythonSetProbeEntry V)) :
    sourceSetOwnedIdentities (first ++ second) = sourceSetOwnedIdentities first ++ sourceSetOwnedIdentities second := by
  simp only [sourceSetOwnedIdentities, List.filterMap_append]

theorem sourceSetOwnedIdentities_blank (capacity : Nat) :
    sourceSetOwnedIdentities (List.replicate capacity (.empty : PythonSetProbeEntry V)) = [] := by
  induction capacity with
  | zero => rfl
  | succ capacity ih => simpa only [List.replicate_succ, sourceSetOwnedIdentities, List.filterMap_cons, Option.toList_none, List.nil_append] using ih

theorem sourceSetProbeWrite_add_identities (entries : List (PythonSetProbeEntry V)) (index : Nat)
    (inside : index < entries.length) (unused : sourceSetProbeArray entries index = .empty)
    (query : V) (identity : Nat) (hash : Int) :
    (sourceSetOwnedIdentities (sourceSetProbeWrite entries index (.active query identity hash))).Perm
      (identity :: sourceSetOwnedIdentities entries) := by
  obtain ⟨before, after, split, length⟩ := sourceSetProbeArray_split entries index inside
  rw [unused] at split
  rw [← length, split, sourceSetProbeWrite_split]
  simp only [sourceSetOwnedIdentities, List.filterMap_append, List.filterMap_cons, Option.toList_some, Option.toList_none,
    List.singleton_append, List.nil_append]
  exact List.perm_middle

theorem sourceSetRehashRun_identities (tableBits : Nat) (hashWord : Int → Nat)
    {todo entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetRehashRun tableBits hashWord todo entries result scans slots rounds) :
    entries.length = 2 ^ tableBits →
      (sourceSetOwnedIdentities result).Perm (sourceSetOwnedIdentities entries ++ sourceSetOwnedIdentities todo) := by
  induction run with
  | done entries => intro capacity; simpa only [sourceSetOwnedIdentities, List.filterMap_nil, List.append_nil] using List.Perm.refl (sourceSetOwnedIdentities entries)
  | empty tail ih | dummy tail ih =>
    simpa only [sourceSetOwnedIdentities, List.filterMap_cons, Option.toList_none, List.nil_append] using ih
  | @active todo entries result key identity cached position positions probeRounds scans slots rounds clean tail ih =>
    intro capacity
    have writtenCapacity := (sourceSetProbeWrite_length entries position (.active key identity cached)).trans capacity
    have insertion := sourceSetProbeWrite_add_identities entries position
      (sourceSetCleanRun_inside entries tableBits capacity (hashWord cached) clean) (pythonSetCleanRun_terminal _ _ _ clean).2 key identity cached
    have permutation := (ih writtenCapacity).trans ((insertion.append_right _).trans List.perm_middle.symm)
    simpa only [sourceSetOwnedIdentities, List.filterMap_cons, Option.toList_some, List.singleton_append] using permutation

theorem sourceSetResizeRun_identities (minimum : Nat) (embedded : Bool) (hashWord : Int → Nat)
    {entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetResizeRun minimum embedded hashWord entries result scans slots rounds) :
    (sourceSetOwnedIdentities result).Perm (sourceSetOwnedIdentities entries) := by
  cases run with
  | unchanged => exact List.Perm.refl _
  | rebuild guard rehash =>
    have identities := sourceSetRehashRun_identities _ _ rehash
      (by simp only [sourceSetResizeBlank, List.length_replicate]; exact pythonSetAllocationSize_power minimum)
    simpa only [sourceSetResizeBlank, sourceSetOwnedIdentities_blank, List.nil_append] using identities

theorem sourceSetStoredAdd_owned_counts (hash : V → Int) (hashWord : Int → Nat) (malloc : Nat → Option Nat)
    (query : V) (identity : Nat) {state result : SourceSetStoredState V} {outcome : Option PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetStoredCallRun 16 hash hashWord malloc query identity true state outcome result cost)
    (allocation : SourceSetArrayAllocationValid 16 state.array) (pointer : Nat) :
    (sourceSetOwnedIdentities result.array.entries).count pointer = (sourceSetOwnedIdentities state.array.entries).count pointer +
      (if pointer = identity then nativeIntegerAddReferenceSpent outcome else 0) := by
  have insertion (position : Nat) (positions : List Nat) (rounds comparisons : Nat)
      (lookup : PythonSetProbeRun (sourceSetProbeArray state.array.entries) 64 state.array.tableBits query identity (hash query)
        (pythonSetProbeInitial state.array.tableBits (hashWord (hash query))) (position, false) positions rounds comparisons) :
      (sourceSetOwnedIdentities (sourceSetProbeWrite state.array.entries position (.active query identity (hash query)))).count pointer =
        (sourceSetOwnedIdentities state.array.entries).count pointer + (if pointer = identity then 1 else 0) := by
    have inside := sourceSetProbeRun_answer_inside state.array.entries state.array.tableBits allocation.1 query identity (hash query) (hashWord (hash query)) lookup
    have unused := sourceSetProbeRun_unused state.array.entries state.array.tableBits query identity (hash query) (hashWord (hash query)) lookup rfl
    have permutation := sourceSetProbeWrite_add_identities state.array.entries position inside unused query identity (hash query)
    rw [permutation.count_eq pointer]
    by_cases same : pointer = identity
    · simp [same, Nat.add_comm]
    · simp [same, Ne.symm same]
  cases run with
  | addExisting lookup => simp [nativeIntegerAddReferenceSpent]
  | @addStay state position positions rounds comparisons lookup stay =>
    simpa [sourceSetStoredAdded, sourceSetCallAdded, sourceSetArrayWriteState, nativeIntegerAddReferenceSpent] using insertion position positions rounds comparisons lookup
  | @addResize state position positions rounds comparisons entries scans slots rehashRounds lookup grow returned resize =>
    have permutation := sourceSetResizeRun_identities _ _ hashWord resize
    change (sourceSetOwnedIdentities entries).count pointer = _
    rw [permutation.count_eq pointer]
    simpa [nativeIntegerAddReferenceSpent] using insertion position positions rounds comparisons lookup
  | @addMemoryError state position positions rounds comparisons lookup grow large failed =>
    simpa [sourceSetStoredAdded, sourceSetCallAdded, sourceSetArrayWriteState, nativeIntegerAddReferenceSpent] using insertion position positions rounds comparisons lookup

end LNF.Reducible
