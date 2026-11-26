module

public import LNF.Reducible.SourceSetCleanInsert

public section

/-! Literal resize rebuilding: scan every old slot in memory order, skip
NULL/dummy, clean-insert each active key with its EXISTING pointer/cache into
the fresh blank array. No callback, recomputed hash, logical-key iteration,
different table implementation or accepted final rehash is substituted.
Actual allocation/alias/refcount/word and vendor-binary frames remain open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive SourceSetRehashRun (tableBits : Nat) (hashWord : Int → Nat) :
    List (PythonSetProbeEntry V) → List (PythonSetProbeEntry V) → List (PythonSetProbeEntry V) → Nat → Nat → Nat → Prop where
  | done (entries : List (PythonSetProbeEntry V)) : SourceSetRehashRun tableBits hashWord [] entries entries 0 0 0
  | empty {todo entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat} :
      SourceSetRehashRun tableBits hashWord todo entries result scans slots rounds →
      SourceSetRehashRun tableBits hashWord (.empty :: todo) entries result (scans + 1) slots rounds
  | dummy {todo entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat} :
      SourceSetRehashRun tableBits hashWord todo entries result scans slots rounds →
      SourceSetRehashRun tableBits hashWord (.dummy :: todo) entries result (scans + 1) slots rounds
  | active {todo entries result : List (PythonSetProbeEntry V)} {key : V} {identity : Nat} {cached : Int}
      {position : Nat} {positions : List Nat} {probeRounds scans slots rounds : Nat} :
      PythonSetCleanRun (sourceSetProbeArray entries) 64 tableBits
        (pythonSetProbeInitial tableBits (hashWord cached)) position positions probeRounds →
      SourceSetRehashRun tableBits hashWord todo (sourceSetProbeWrite entries position (.active key identity cached)) result scans slots rounds →
      SourceSetRehashRun tableBits hashWord (.active key identity cached :: todo) entries result
        (scans + 1) (positions.length + slots) (probeRounds + rounds)

omit [DecidableEq V] in
theorem sourceSetRehashRun_length (tableBits : Nat) (hashWord : Int → Nat)
    {todo entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetRehashRun tableBits hashWord todo entries result scans slots rounds) : result.length = entries.length := by
  induction run with
  | done => rfl
  | empty tail ih | dummy tail ih => exact ih
  | active clean tail ih => exact ih.trans (sourceSetProbeWrite_length _ _ _)

omit [DecidableEq V] in
theorem sourceSetRehashRun_scans (tableBits : Nat) (hashWord : Int → Nat)
    {todo entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetRehashRun tableBits hashWord todo entries result scans slots rounds) : scans = todo.length := by
  induction run with
  | done => rfl
  | empty tail ih | dummy tail ih | active clean tail ih => exact congrArg (fun value => value + 1) ih

omit [DecidableEq V] in
theorem sourceSetRehashRun_no_dummies (tableBits : Nat) (hashWord : Int → Nat)
    {todo entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetRehashRun tableBits hashWord todo entries result scans slots rounds) :
    SourceSetProbeNoDummies entries → SourceSetProbeNoDummies result := by
  induction run with
  | done => exact id
  | empty tail ih | dummy tail ih => exact ih
  | active clean tail ih =>
    intro noDummies
    exact ih (sourceSetProbeNoDummies_write _ noDummies _ _ (by intro impossible; cases impossible))

omit [DecidableEq V] in
theorem sourceSetRehashRun_keys (tableBits : Nat) (hashWord : Int → Nat)
    {todo entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetRehashRun tableBits hashWord todo entries result scans slots rounds) :
    entries.length = 2 ^ tableBits → (sourceSetProbeKeys result).Perm (sourceSetProbeKeys entries ++ sourceSetProbeKeys todo) := by
  induction run with
  | done entries => intro capacity; simpa only [sourceSetProbeKeys, List.map_nil, pythonSetKeys, List.filterMap_nil, List.append_nil] using List.Perm.refl (sourceSetProbeKeys entries)
  | empty tail ih => simpa only [sourceSetProbeKeys_empty] using ih
  | dummy tail ih => simpa only [sourceSetProbeKeys_dummy] using ih
  | @active todo entries result key identity cached position positions probeRounds scans slots rounds clean tail ih =>
    intro capacity
    have writtenCapacity : (sourceSetProbeWrite entries position (.active key identity cached)).length = 2 ^ tableBits :=
      (sourceSetProbeWrite_length _ _ _).trans capacity
    have insertion := sourceSetCleanRun_insert_keys entries tableBits capacity (hashWord cached) key identity cached clean
    exact (ih writtenCapacity).trans ((insertion.append_right _).trans List.perm_middle.symm)

theorem sourceSetRehashRun_exists (tableBits : Nat) (fits : tableBits ≤ 64) (hashWord : Int → Nat)
    (word : ∀ cached, hashWord cached < 2 ^ 64) (todo entries : List (PythonSetProbeEntry V))
    (capacity : entries.length = 2 ^ tableBits) (noDummies : SourceSetProbeNoDummies entries)
    (space : (sourceSetProbeKeys entries).length + (sourceSetProbeKeys todo).length < entries.length) :
    ∃ result scans slots rounds, SourceSetRehashRun tableBits hashWord todo entries result scans slots rounds := by
  induction todo generalizing entries with
  | nil => exact ⟨entries, 0, 0, 0, .done entries⟩
  | cons entry todo ih =>
    cases entry with
    | empty =>
      obtain ⟨result, scans, slots, rounds, run⟩ := ih entries capacity noDummies space
      exact ⟨result, scans + 1, slots, rounds, .empty run⟩
    | dummy =>
      obtain ⟨result, scans, slots, rounds, run⟩ := ih entries capacity noDummies space
      exact ⟨result, scans + 1, slots, rounds, .dummy run⟩
    | active key identity cached =>
      have filled := (sourceSetProbeNoDummies_counts entries).mp noDummies
      have virgin : (sourceSetProbeMetadata entries).filled < entries.length := by
        rw [filled]
        omega
      obtain ⟨position, positions, probeRounds, clean, _⟩ := sourceSetCleanRun_exists entries tableBits fits capacity virgin (hashWord cached) (word cached)
      have insertion := sourceSetCleanRun_insert_keys entries tableBits capacity (hashWord cached) key identity cached clean
      have lengths := insertion.length_eq
      have writtenSpace : (sourceSetProbeKeys (sourceSetProbeWrite entries position (.active key identity cached))).length +
          (sourceSetProbeKeys todo).length < (sourceSetProbeWrite entries position (.active key identity cached)).length := by
        simp only [List.length_cons] at lengths
        simp only [sourceSetProbeKeys_active, List.length_cons] at space
        rw [sourceSetProbeWrite_length]
        omega
      obtain ⟨result, scans, slots, rounds, run⟩ := ih _ ((sourceSetProbeWrite_length _ _ _).trans capacity)
        (sourceSetProbeNoDummies_write entries noDummies position _ (by intro impossible; cases impossible)) writtenSpace
      exact ⟨result, scans + 1, positions.length + slots, probeRounds + rounds, .active clean run⟩

omit [DecidableEq V] in
theorem sourceSetProbeKeysValid_tail (entry : PythonSetProbeEntry V) (todo : List (PythonSetProbeEntry V))
    (hash : V → Int) (objectValue : Nat → V) (valid : SourceSetProbeKeysValid (entry :: todo) hash objectValue) :
    SourceSetProbeKeysValid todo hash objectValue := by
  intro position key identity cached active
  exact valid (position + 1) key identity cached active

theorem sourceSetRehashRun_invariant (tableBits : Nat) (hashWord : Int → Nat)
    {todo entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetRehashRun tableBits hashWord todo entries result scans slots rounds)
    (hash : V → Int) (objectValue : Nat → V) :
    entries.length = 2 ^ tableBits → SourceSetProbeInvariant entries tableBits hash hashWord objectValue →
    SourceSetProbeKeysValid todo hash objectValue →
    (sourceSetProbeKeys entries ++ sourceSetProbeKeys todo).Nodup →
    SourceSetProbeInvariant result tableBits hash hashWord objectValue := by
  induction run with
  | done => intro _ invariant _ _; exact invariant
  | empty tail ih =>
    intro capacity invariant valid unique
    exact ih capacity invariant (sourceSetProbeKeysValid_tail _ _ hash objectValue valid) unique
  | dummy tail ih =>
    intro capacity invariant valid unique
    exact ih capacity invariant (sourceSetProbeKeysValid_tail _ _ hash objectValue valid) unique
  | @active todo entries result key identity cached position positions probeRounds scans slots rounds clean tail ih =>
    intro capacity invariant valid unique
    have values := valid 0 key identity cached rfl
    have routeRun := clean
    rw [values.1] at routeRun
    have keyPermutation := sourceSetCleanRun_insert_keys entries tableBits capacity (hashWord cached) key identity cached clean
    have jointPermutation : (sourceSetProbeKeys (sourceSetProbeWrite entries position (.active key identity cached)) ++ sourceSetProbeKeys todo).Perm
        (sourceSetProbeKeys entries ++ key :: sourceSetProbeKeys todo) :=
      (keyPermutation.append_right _).trans List.perm_middle.symm
    have uniqueFront := List.nodup_cons.mp (List.perm_middle.nodup unique)
    have fresh : key ∉ sourceSetProbeKeys entries := by
      intro present
      exact uniqueFront.1 (List.mem_append.mpr (Or.inl present))
    have writtenInvariant := sourceSetCleanRun_insert_invariant entries tableBits capacity hash hashWord objectValue invariant key identity values.2 fresh routeRun
    apply ih ((sourceSetProbeWrite_length _ _ _).trans capacity)
    · simpa only [values.1] using writtenInvariant
    · exact sourceSetProbeKeysValid_tail _ _ hash objectValue valid
    · exact jointPermutation.symm.nodup unique

omit [DecidableEq V] in
theorem sourceSetRehashRun_metadata (tableBits : Nat) (hashWord : Int → Nat)
    {todo entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetRehashRun tableBits hashWord todo entries result scans slots rounds)
    (capacity : entries.length = 2 ^ tableBits) (clean : SourceSetProbeNoDummies entries) :
    sourceSetProbeMetadata result =
      ⟨entries.length, (sourceSetProbeKeys entries).length + (sourceSetProbeKeys todo).length,
        (sourceSetProbeKeys entries).length + (sourceSetProbeKeys todo).length⟩ := by
  have length := sourceSetRehashRun_length tableBits hashWord run
  have keys := (sourceSetRehashRun_keys tableBits hashWord run capacity).length_eq
  simp only [List.length_append] at keys
  have filled := (sourceSetProbeNoDummies_counts result).mp (sourceSetRehashRun_no_dummies tableBits hashWord run clean)
  change pythonSetFilledSlots (result.map sourceSetProbeSlot) = (sourceSetProbeKeys result).length at filled
  simp only [sourceSetProbeMetadata, length, filled, keys]

theorem sourceSetRehashRun_cost (tableBits : Nat) (fits : tableBits ≤ 64) (hashWord : Int → Nat)
    (word : ∀ cached, hashWord cached < 2 ^ 64)
    {todo entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetRehashRun tableBits hashWord todo entries result scans slots rounds) :
    entries.length = 2 ^ tableBits → SourceSetProbeNoDummies entries →
    (sourceSetProbeKeys entries).length + (sourceSetProbeKeys todo).length < entries.length →
    rounds ≤ (sourceSetProbeKeys todo).length * (13 + entries.length) ∧
      slots ≤ (sourceSetProbeKeys todo).length * (10 * (13 + entries.length)) := by
  induction run with
  | done => intro _ _ _; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | empty tail ih => simpa only [sourceSetProbeKeys_empty] using ih
  | dummy tail ih => simpa only [sourceSetProbeKeys_dummy] using ih
  | @active todo entries result key identity cached position positions probeRounds scans slots rounds clean tail ih =>
    intro capacity noDummies space
    have filled := (sourceSetProbeNoDummies_counts entries).mp noDummies
    have virgin : (sourceSetProbeMetadata entries).filled < entries.length := by rw [filled]; omega
    have current := sourceSetCleanRun_bounded entries tableBits fits capacity virgin (hashWord cached) (word cached) clean
    have insertion := sourceSetCleanRun_insert_keys entries tableBits capacity (hashWord cached) key identity cached clean
    have lengths := insertion.length_eq
    have writtenSpace : (sourceSetProbeKeys (sourceSetProbeWrite entries position (.active key identity cached))).length +
        (sourceSetProbeKeys todo).length < (sourceSetProbeWrite entries position (.active key identity cached)).length := by
      simp only [List.length_cons] at lengths
      simp only [sourceSetProbeKeys_active, List.length_cons] at space
      rw [sourceSetProbeWrite_length]
      omega
    have later := ih ((sourceSetProbeWrite_length _ _ _).trans capacity)
      (sourceSetProbeNoDummies_write entries noDummies position _ (by intro impossible; cases impossible)) writtenSpace
    rw [sourceSetProbeWrite_length] at later
    simp only [sourceSetProbeKeys_active, List.length_cons, Nat.add_mul, Nat.one_mul]
    constructor <;> omega

def sourceSetResizeSelect (purge : Bool) : PythonSetProbeEntry V → Bool
  | .empty => false
  | .dummy => !purge
  | .active _ _ _ => true

def sourceSetProbeIsActive : PythonSetProbeEntry V → Bool
  | .empty | .dummy => false
  | .active _ _ _ => true

omit [DecidableEq V] in
theorem sourceSetResizeSelect_correct (entries : List (PythonSetProbeEntry V))
    (entry : PythonSetProbeEntry V) (present : entry ∈ entries) :
    sourceSetResizeSelect (decide ((sourceSetProbeMetadata entries).filled ≠ (sourceSetProbeMetadata entries).used)) entry = sourceSetProbeIsActive entry := by
  by_cases equal : (sourceSetProbeMetadata entries).filled = (sourceSetProbeMetadata entries).used
  · have clean := (sourceSetProbeNoDummies_counts entries).mpr equal
    cases entry with
    | empty | active key identity cached => rfl
    | dummy => exact False.elim (clean .dummy present rfl)
  · cases entry <;> simp [sourceSetResizeSelect, sourceSetProbeIsActive, equal]

end LNF.Reducible
