module

public import LNF.PythonSetCleanInsert
public import LNF.Reducible.SourceSetProbeInvariant

public section

/-! Bind the callback-free clean insertion to the SAME decoded array write.
Blank arrays contain no dummies. Each actual clean run terminates at a virgin
entry, retains all other slots and inserts the exact key/pointer/cache. The
rehash caller will derive its fresh-key and available-space facts internally.
Allocation, signed arithmetic, heap/refcount and vendor binding are separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def SourceSetProbeNoDummies (entries : List (PythonSetProbeEntry V)) : Prop :=
  ∀ entry, entry ∈ entries → entry ≠ .dummy

omit [DecidableEq V] in
theorem sourceSetProbeNoDummies_cons (entry : PythonSetProbeEntry V) (rest : List (PythonSetProbeEntry V)) :
    SourceSetProbeNoDummies (entry :: rest) ↔ entry ≠ .dummy ∧ SourceSetProbeNoDummies rest := by
  constructor
  · intro clean
    exact ⟨clean entry List.mem_cons_self, fun slot present => clean slot (List.mem_cons_of_mem _ present)⟩
  · rintro ⟨head, tail⟩ slot present
    rcases List.mem_cons.mp present with rfl | later
    · exact head
    · exact tail slot later

omit [DecidableEq V] in
theorem sourceSetProbeKeys_le_filled (entries : List (PythonSetProbeEntry V)) :
    (sourceSetProbeKeys entries).length ≤ (sourceSetProbeMetadata entries).filled := by
  induction entries with
  | nil => exact Nat.le_refl 0
  | cons entry rest ih =>
    cases entry <;> simp only [sourceSetProbeMetadata, List.map_cons, sourceSetProbeSlot,
      pythonSetFilledSlots, sourceSetProbeKeys_empty, sourceSetProbeKeys_dummy, sourceSetProbeKeys_active, List.length_cons] at ih ⊢ <;> omega

omit [DecidableEq V] in
theorem sourceSetProbeNoDummies_counts (entries : List (PythonSetProbeEntry V)) :
    SourceSetProbeNoDummies entries ↔ (sourceSetProbeMetadata entries).filled = (sourceSetProbeKeys entries).length := by
  induction entries with
  | nil => simp [SourceSetProbeNoDummies, sourceSetProbeMetadata, sourceSetProbeKeys, pythonSetKeys, pythonSetFilledSlots]
  | cons entry rest ih =>
    have bound := sourceSetProbeKeys_le_filled rest
    cases entry with
    | empty =>
      have notDummy : (.empty : PythonSetProbeEntry V) ≠ .dummy := by intro impossible; cases impossible
      rw [sourceSetProbeNoDummies_cons]
      simp only [sourceSetProbeMetadata, List.map_cons, sourceSetProbeSlot,
        pythonSetFilledSlots, sourceSetProbeKeys_empty]
      exact ⟨fun clean => ih.mp clean.2, fun counts => ⟨notDummy, ih.mpr counts⟩⟩
    | dummy =>
      constructor
      · intro impossible
        exact False.elim (impossible .dummy List.mem_cons_self rfl)
      · intro impossible
        simp only [sourceSetProbeMetadata, List.map_cons, sourceSetProbeSlot, pythonSetFilledSlots, sourceSetProbeKeys_dummy] at impossible bound
        omega
    | active key identity cached =>
      have notDummy : (.active key identity cached : PythonSetProbeEntry V) ≠ .dummy := by intro impossible; cases impossible
      rw [sourceSetProbeNoDummies_cons]
      simp only [sourceSetProbeMetadata, List.map_cons, sourceSetProbeSlot,
        pythonSetFilledSlots, sourceSetProbeKeys_active, List.length_cons, Nat.add_right_cancel_iff]
      exact ⟨fun clean => ih.mp clean.2, fun counts => ⟨notDummy, ih.mpr counts⟩⟩

omit [DecidableEq V] in
theorem sourceSetProbeNoDummies_blank (capacity : Nat) :
    SourceSetProbeNoDummies (List.replicate capacity (.empty : PythonSetProbeEntry V)) := by
  intro entry present same
  have empty := List.eq_of_mem_replicate present
  rw [empty] at same
  cases same

omit [DecidableEq V] in
theorem sourceSetProbeNoDummies_write (entries : List (PythonSetProbeEntry V))
    (clean : SourceSetProbeNoDummies entries) (position : Nat) (entry : PythonSetProbeEntry V) (notDummy : entry ≠ .dummy) :
    SourceSetProbeNoDummies (sourceSetProbeWrite entries position entry) := by
  intro slot present
  rcases List.mem_or_eq_of_mem_set present with old | same
  · exact clean slot old
  · exact same ▸ notDummy

omit [DecidableEq V] in
theorem sourceSetProbeMetadata_blank (capacity : Nat) :
    sourceSetProbeMetadata (List.replicate capacity (.empty : PythonSetProbeEntry V)) = ⟨capacity, 0, 0⟩ := by
  have filled := (sourceSetProbeNoDummies_counts _).mp (sourceSetProbeNoDummies_blank capacity (V := V))
  rw [sourceSetProbeKeys_blank] at filled
  change pythonSetFilledSlots (List.replicate capacity (.empty : PythonSetProbeEntry V) |>.map sourceSetProbeSlot) = 0 at filled
  simp only [sourceSetProbeMetadata, List.length_replicate, sourceSetProbeKeys_blank, filled, List.length_nil]

theorem sourceSetCleanRun_exists (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (fits : tableBits ≤ 64) (capacity : entries.length = 2 ^ tableBits)
    (space : (sourceSetProbeMetadata entries).filled < entries.length) (hashWord : Nat) (word : hashWord < 2 ^ 64) :
    ∃ position positions rounds,
      PythonSetCleanRun (sourceSetProbeArray entries) 64 tableBits (pythonSetProbeInitial tableBits hashWord) position positions rounds ∧
      rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) := by
  obtain ⟨position, inside, empty⟩ := sourceSetProbeArray_virgin entries space
  have virgin : ∃ position, position < 2 ^ tableBits ∧ sourceSetProbeArray entries position = .empty :=
    ⟨position, by rwa [capacity] at inside, empty⟩
  obtain ⟨position, positions, rounds, run, bounds⟩ := pythonSetCleanRun_exists _ tableBits fits _ (pythonSetProbeInitial_inside tableBits hashWord) word virgin
  exact ⟨position, positions, rounds, run, by rwa [← capacity] at bounds⟩

omit [DecidableEq V] in
theorem sourceSetCleanRun_inside (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (capacity : entries.length = 2 ^ tableBits) (hashWord : Nat)
    {position : Nat} {positions : List Nat} {rounds : Nat}
    (run : PythonSetCleanRun (sourceSetProbeArray entries) 64 tableBits (pythonSetProbeInitial tableBits hashWord) position positions rounds) :
    position < entries.length := by
  obtain ⟨before, split⟩ := (pythonSetCleanRun_terminal _ _ _ run).1
  have present : position ∈ positions := by rw [split]; simp
  have inside := pythonSetCleanRun_indices _ _ _ run (pythonSetProbeInitial_inside tableBits hashWord) position present
  rwa [capacity]

theorem sourceSetCleanRun_bounded (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (fits : tableBits ≤ 64) (capacity : entries.length = 2 ^ tableBits)
    (space : (sourceSetProbeMetadata entries).filled < entries.length) (hashWord : Nat) (word : hashWord < 2 ^ 64)
    {position : Nat} {positions : List Nat} {rounds : Nat}
    (run : PythonSetCleanRun (sourceSetProbeArray entries) 64 tableBits (pythonSetProbeInitial tableBits hashWord) position positions rounds) :
    rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) := by
  obtain ⟨index, inside, empty⟩ := sourceSetProbeArray_virgin entries space
  have virgin : ∃ index, index < 2 ^ tableBits ∧ sourceSetProbeArray entries index = .empty :=
    ⟨index, by rwa [capacity] at inside, empty⟩
  have bounds := pythonSetCleanRun_bounded _ tableBits fits _ (pythonSetProbeInitial_inside tableBits hashWord) word virgin run
  rwa [← capacity] at bounds

omit [DecidableEq V] in
theorem sourceSetCleanRun_insert_keys (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (capacity : entries.length = 2 ^ tableBits) (hashWord : Nat) (key : V) (identity : Nat) (cached : Int)
    {position : Nat} {positions : List Nat} {rounds : Nat}
    (run : PythonSetCleanRun (sourceSetProbeArray entries) 64 tableBits (pythonSetProbeInitial tableBits hashWord) position positions rounds) :
    (sourceSetProbeKeys (sourceSetProbeWrite entries position (.active key identity cached))).Perm (key :: sourceSetProbeKeys entries) :=
  sourceSetProbeWrite_add_keys entries position (sourceSetCleanRun_inside entries tableBits capacity hashWord run)
    (pythonSetCleanRun_terminal _ _ _ run).2 key identity cached

omit [DecidableEq V] in
theorem sourceSetCleanRun_insert_counts (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (capacity : entries.length = 2 ^ tableBits) (hashWord : Nat) (key : V) (identity : Nat) (cached : Int)
    {position : Nat} {positions : List Nat} {rounds : Nat}
    (run : PythonSetCleanRun (sourceSetProbeArray entries) 64 tableBits (pythonSetProbeInitial tableBits hashWord) position positions rounds) :
    sourceSetProbeMetadata (sourceSetProbeWrite entries position (.active key identity cached)) =
      ⟨entries.length, (sourceSetProbeMetadata entries).used + 1, (sourceSetProbeMetadata entries).filled + 1⟩ :=
  sourceSetProbeWrite_add_counts entries position (sourceSetCleanRun_inside entries tableBits capacity hashWord run)
    (pythonSetCleanRun_terminal _ _ _ run).2 key identity cached

theorem sourceSetCleanRun_insert_invariant (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (capacity : entries.length = 2 ^ tableBits) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (invariant : SourceSetProbeInvariant entries tableBits hash hashWord objectValue)
    (key : V) (identity : Nat) (object : objectValue identity = key) (fresh : key ∉ sourceSetProbeKeys entries)
    {position : Nat} {positions : List Nat} {rounds : Nat}
    (run : PythonSetCleanRun (sourceSetProbeArray entries) 64 tableBits (pythonSetProbeInitial tableBits (hashWord (hash key))) position positions rounds) :
    SourceSetProbeInvariant (sourceSetProbeWrite entries position (.active key identity (hash key))) tableBits hash hashWord objectValue := by
  have inside := sourceSetCleanRun_inside entries tableBits capacity (hashWord (hash key)) run
  have permutation := sourceSetCleanRun_insert_keys entries tableBits capacity (hashWord (hash key)) key identity (hash key) run
  exact ⟨sourceSetProbeKeysValid_write_add entries hash objectValue invariant.1 position inside key identity object,
    sourceSetProbePlacement_write_add entries tableBits hashWord invariant.2.1 position inside key identity (hash key) (pythonSetCleanRun_route _ _ _ run),
    permutation.symm.nodup (List.nodup_cons.mpr ⟨fresh, invariant.2.2⟩)⟩

end LNF.Reducible
