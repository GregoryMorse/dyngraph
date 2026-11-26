module

public import LNF.Reducible.SourceSetProbeLookup
import LNF.PythonSetProbePlacement

public section

/-! The actual decoded indexed write following literal stable-key lookup.
Add's existing branch retains the table; its unused branch writes key/hash
and increments fill/used before the SAME resize guard. Discard writes the
dummy/hash sentinel and retains capacity/fill. No list traversal is charged
as a replacement implementation. Rehash, allocation, refcounts and concrete
integer/heap/vendor-source realization remain separate obligations. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourceSetProbeWrite (entries : List (PythonSetProbeEntry V)) (index : Nat)
    (entry : PythonSetProbeEntry V) : List (PythonSetProbeEntry V) := entries.set index entry

@[expose] def sourceSetProbeKeys (entries : List (PythonSetProbeEntry V)) : List V :=
  pythonSetKeys (entries.map sourceSetProbeSlot)

@[expose] def sourceSetProbeMetadata (entries : List (PythonSetProbeEntry V)) : PythonSetMetadata :=
  ⟨entries.length, (sourceSetProbeKeys entries).length, pythonSetFilledSlots (entries.map sourceSetProbeSlot)⟩

omit [DecidableEq V] in
theorem sourceSetProbeWrite_length (entries : List (PythonSetProbeEntry V)) (index : Nat) (entry : PythonSetProbeEntry V) :
    (sourceSetProbeWrite entries index entry).length = entries.length := List.length_set

omit [DecidableEq V] in
theorem sourceSetProbeWrite_self (entries : List (PythonSetProbeEntry V)) (index : Nat) (entry : PythonSetProbeEntry V)
    (inside : index < entries.length) : sourceSetProbeArray (sourceSetProbeWrite entries index entry) index = entry := by
  simp only [sourceSetProbeArray, sourceSetProbeWrite, List.getElem?_set_self inside, Option.getD_some]

omit [DecidableEq V] in
theorem sourceSetProbeWrite_other (entries : List (PythonSetProbeEntry V)) (index slot : Nat) (entry : PythonSetProbeEntry V)
    (other : index ≠ slot) :
    sourceSetProbeArray (sourceSetProbeWrite entries index entry) slot = sourceSetProbeArray entries slot := by
  simp only [sourceSetProbeArray, sourceSetProbeWrite, List.getElem?_set_ne other]

omit [DecidableEq V] in
theorem sourceSetProbeWrite_split (before after : List (PythonSetProbeEntry V)) (old new : PythonSetProbeEntry V) :
    sourceSetProbeWrite (before ++ old :: after) before.length new = before ++ new :: after := by
  induction before with
  | nil => rfl
  | cons entry rest ih =>
    simpa only [sourceSetProbeWrite, List.cons_append, List.length_cons, List.set] using congrArg (List.cons entry) ih

omit [DecidableEq V] in
theorem sourceSetProbeArray_split (entries : List (PythonSetProbeEntry V)) (index : Nat) (inside : index < entries.length) :
    ∃ before after, entries = before ++ sourceSetProbeArray entries index :: after ∧ before.length = index := by
  induction entries generalizing index with
  | nil => cases Nat.not_lt_zero _ inside
  | cons entry rest ih =>
    cases index with
    | zero => exact ⟨[], rest, rfl, rfl⟩
    | succ index =>
      obtain ⟨before, after, split, length⟩ := ih index (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using inside)
      refine ⟨entry :: before, after, ?_, by simp only [List.length_cons, length]⟩
      change entry :: rest = (entry :: before) ++ sourceSetProbeArray rest index :: after
      simpa only [List.cons_append] using congrArg (List.cons entry) split

omit [DecidableEq V] in
theorem sourceSetProbeKeys_append (first second : List (PythonSetProbeEntry V)) :
    sourceSetProbeKeys (first ++ second) = sourceSetProbeKeys first ++ sourceSetProbeKeys second := by
  simp only [sourceSetProbeKeys, List.map_append, pythonSetKeys, List.filterMap_append]

omit [DecidableEq V] in
theorem sourceSetProbeKeys_empty (rest : List (PythonSetProbeEntry V)) :
    sourceSetProbeKeys (.empty :: rest) = sourceSetProbeKeys rest := rfl

omit [DecidableEq V] in
theorem sourceSetProbeKeys_dummy (rest : List (PythonSetProbeEntry V)) :
    sourceSetProbeKeys (.dummy :: rest) = sourceSetProbeKeys rest := rfl

omit [DecidableEq V] in
theorem sourceSetProbeKeys_active (rest : List (PythonSetProbeEntry V)) (key : V) (identity : Nat) (hash : Int) :
    sourceSetProbeKeys (.active key identity hash :: rest) = key :: sourceSetProbeKeys rest := rfl

omit [DecidableEq V] in
theorem sourceSetProbeWrite_add_keys (entries : List (PythonSetProbeEntry V)) (index : Nat)
    (inside : index < entries.length) (unused : sourceSetProbeArray entries index = .empty)
    (query : V) (identity : Nat) (hash : Int) :
    (sourceSetProbeKeys (sourceSetProbeWrite entries index (.active query identity hash))).Perm
      (query :: sourceSetProbeKeys entries) := by
  obtain ⟨before, after, split, length⟩ := sourceSetProbeArray_split entries index inside
  rw [unused] at split
  rw [← length, split, sourceSetProbeWrite_split]
  simp only [sourceSetProbeKeys_append, sourceSetProbeKeys_active, sourceSetProbeKeys_empty]
  exact List.perm_middle

omit [DecidableEq V] in
theorem sourceSetProbeWrite_discard_keys (entries : List (PythonSetProbeEntry V)) (index : Nat)
    (inside : index < entries.length) (key : V) (identity : Nat) (hash : Int)
    (active : sourceSetProbeArray entries index = .active key identity hash) :
    (sourceSetProbeKeys entries).Perm (key :: sourceSetProbeKeys (sourceSetProbeWrite entries index .dummy)) := by
  obtain ⟨before, after, split, length⟩ := sourceSetProbeArray_split entries index inside
  rw [active] at split
  rw [← length, split, sourceSetProbeWrite_split]
  simp only [sourceSetProbeKeys_append, sourceSetProbeKeys_dummy, sourceSetProbeKeys_active]
  exact List.perm_middle

omit [DecidableEq V] in
theorem sourceSetProbeWrite_add_counts (entries : List (PythonSetProbeEntry V)) (index : Nat)
    (inside : index < entries.length) (unused : sourceSetProbeArray entries index = .empty)
    (query : V) (identity : Nat) (hash : Int) :
    sourceSetProbeMetadata (sourceSetProbeWrite entries index (.active query identity hash)) =
      ⟨entries.length, (sourceSetProbeMetadata entries).used + 1, (sourceSetProbeMetadata entries).filled + 1⟩ := by
  obtain ⟨before, after, split, length⟩ := sourceSetProbeArray_split entries index inside
  rw [unused] at split
  rw [← length, split, sourceSetProbeWrite_split]
  simp only [sourceSetProbeMetadata, List.length_append, List.length_cons]
  congr 1
  · simp only [sourceSetProbeKeys_append, sourceSetProbeKeys_active,
      sourceSetProbeKeys_empty, List.length_append, List.length_cons]
    omega
  · simp only [List.map_append, List.map_cons, sourceSetProbeSlot,
      pythonSetFilledSlots_append, pythonSetFilledSlots]
    omega

omit [DecidableEq V] in
theorem sourceSetProbeWrite_discard_counts (entries : List (PythonSetProbeEntry V)) (index : Nat)
    (inside : index < entries.length) (key : V) (identity : Nat) (hash : Int)
    (active : sourceSetProbeArray entries index = .active key identity hash) :
    sourceSetProbeMetadata (sourceSetProbeWrite entries index .dummy) =
      pythonSetMetadataStep (sourceSetProbeMetadata entries) .discardFound := by
  obtain ⟨before, after, split, length⟩ := sourceSetProbeArray_split entries index inside
  rw [active] at split
  rw [← length, split, sourceSetProbeWrite_split]
  simp only [sourceSetProbeMetadata, pythonSetMetadataStep, List.length_append, List.length_cons]
  congr 1
  · simp only [sourceSetProbeKeys_append,
      sourceSetProbeKeys_active, sourceSetProbeKeys_dummy, List.length_append, List.length_cons]
    omega
  · simp only [List.map_append, List.map_cons,
      sourceSetProbeSlot, pythonSetFilledSlots_append, pythonSetFilledSlots]

omit [DecidableEq V] in
theorem sourceSetProbeWrite_nonempty (entries : List (PythonSetProbeEntry V)) (index : Nat)
    (inside : index < entries.length) (entry : PythonSetProbeEntry V) (occupied : entry ≠ .empty) :
    ∀ slot, sourceSetProbeArray entries slot ≠ .empty →
      sourceSetProbeArray (sourceSetProbeWrite entries index entry) slot ≠ .empty := by
  intro slot present
  by_cases same : index = slot
  · subst slot
    rwa [sourceSetProbeWrite_self entries index entry inside]
  · rwa [sourceSetProbeWrite_other entries index slot entry same]

theorem sourceSetProbeRun_answer_inside (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (capacity : entries.length = 2 ^ tableBits) (query : V) (identity : Nat) (hash : Int) (hashWord : Nat)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity hash
      (pythonSetProbeInitial tableBits hashWord) answer positions rounds comparisons) : answer.1 < entries.length := by
  obtain ⟨before, split, _⟩ := pythonSetProbeRun_terminal _ _ _ _ _ _ run
  have present : answer.1 ∈ positions := by rw [split]; simp
  have bound := pythonSetProbeRun_indices _ _ _ _ _ _ run (pythonSetProbeInitial_inside tableBits hashWord) answer.1 present
  rwa [capacity]

theorem sourceSetProbeRun_unused (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (query : V) (identity : Nat) (hash : Int) (hashWord : Nat)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity hash
      (pythonSetProbeInitial tableBits hashWord) answer positions rounds comparisons) (unused : answer.2 = false) :
    sourceSetProbeArray entries answer.1 = .empty := by
  obtain ⟨_, _, test⟩ := pythonSetProbeRun_terminal _ _ _ _ _ _ run
  rw [unused] at test
  exact (pythonSetProbeTest_unused query identity hash _).mp test

theorem sourceSetProbeRun_active (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (query : V) (identity : Nat) (hash : Int) (hashWord : Nat)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity hash
      (pythonSetProbeInitial tableBits hashWord) answer positions rounds comparisons) (found : answer.2 = true) :
    ∃ key pointer, sourceSetProbeArray entries answer.1 = .active key pointer hash ∧ (pointer = identity ∨ key = query) := by
  obtain ⟨_, _, test⟩ := pythonSetProbeRun_terminal _ _ _ _ _ _ run
  rw [found] at test
  obtain ⟨key, pointer, cached, active, same, matched⟩ := (pythonSetProbeTest_found query identity hash _).mp test
  exact ⟨key, pointer, by rwa [same] at active, matched⟩

@[expose] def sourceSetProbeAddSlots (entries : List (PythonSetProbeEntry V)) (query : V) (identity : Nat) (hash : Int)
    (answer : Nat × Bool) : List (PythonSetProbeEntry V) :=
  if answer.2 then entries else sourceSetProbeWrite entries answer.1 (.active query identity hash)

@[expose] def sourceSetProbeDiscardSlots (entries : List (PythonSetProbeEntry V)) (answer : Nat × Bool) : List (PythonSetProbeEntry V) :=
  if answer.2 then sourceSetProbeWrite entries answer.1 .dummy else entries

omit [DecidableEq V] in
theorem sourceSetProbeAddSlots_existing (entries : List (PythonSetProbeEntry V)) (query : V) (identity : Nat) (hash : Int)
    (answer : Nat × Bool) (found : answer.2 = true) :
    sourceSetProbeAddSlots entries query identity hash answer = entries ∧
      sourceSetProbeMetadata (sourceSetProbeAddSlots entries query identity hash answer) =
        pythonSetMetadataStep (sourceSetProbeMetadata entries) .addExisting := by
  simp only [sourceSetProbeAddSlots, found, ite_true, pythonSetMetadataStep, and_self]

omit [DecidableEq V] in
theorem sourceSetProbeDiscardSlots_missing (entries : List (PythonSetProbeEntry V)) (answer : Nat × Bool)
    (missing : answer.2 = false) : sourceSetProbeDiscardSlots entries answer = entries ∧
      sourceSetProbeMetadata (sourceSetProbeDiscardSlots entries answer) =
        pythonSetMetadataStep (sourceSetProbeMetadata entries) .discardMissing := by
  simp only [sourceSetProbeDiscardSlots, missing, Bool.false_eq_true, ite_false, pythonSetMetadataStep, and_self]

theorem sourceSetProbeAddSlots_unused (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (capacity : entries.length = 2 ^ tableBits) (query : V) (identity : Nat) (hash : Int) (hashWord : Nat)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity hash
      (pythonSetProbeInitial tableBits hashWord) answer positions rounds comparisons) (unused : answer.2 = false) :
    sourceSetProbeMetadata (sourceSetProbeAddSlots entries query identity hash answer) =
      ⟨entries.length, (sourceSetProbeMetadata entries).used + 1, (sourceSetProbeMetadata entries).filled + 1⟩ := by
  simp only [sourceSetProbeAddSlots, unused, Bool.false_eq_true, ite_false]
  exact sourceSetProbeWrite_add_counts entries answer.1 (sourceSetProbeRun_answer_inside entries tableBits capacity query identity hash hashWord run)
    (sourceSetProbeRun_unused entries tableBits query identity hash hashWord run unused) query identity hash

theorem sourceSetProbeAddSlots_no_resize (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (capacity : entries.length = 2 ^ tableBits) (query : V) (identity : Nat) (hash : Int) (hashWord : Nat)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity hash
      (pythonSetProbeInitial tableBits hashWord) answer positions rounds comparisons) (unused : answer.2 = false)
    (stay : ((sourceSetProbeMetadata entries).filled + 1) * 5 < (entries.length - 1) * 3) :
    sourceSetProbeMetadata (sourceSetProbeAddSlots entries query identity hash answer) =
      pythonSetMetadataStep (sourceSetProbeMetadata entries) .addUnused := by
  rw [sourceSetProbeAddSlots_unused entries tableBits capacity query identity hash hashWord run unused]
  have guard : ((sourceSetProbeMetadata entries).filled + 1) * 5 < ((sourceSetProbeMetadata entries).capacity - 1) * 3 := stay
  simp only [pythonSetMetadataStep, ite_eq_left guard]
  rfl

theorem sourceSetProbeDiscardSlots_found (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (capacity : entries.length = 2 ^ tableBits) (query : V) (identity : Nat) (hash : Int) (hashWord : Nat)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity hash
      (pythonSetProbeInitial tableBits hashWord) answer positions rounds comparisons) (found : answer.2 = true) :
    sourceSetProbeMetadata (sourceSetProbeDiscardSlots entries answer) =
      pythonSetMetadataStep (sourceSetProbeMetadata entries) .discardFound := by
  simp only [sourceSetProbeDiscardSlots, found, ite_true]
  obtain ⟨key, pointer, active, _⟩ := sourceSetProbeRun_active entries tableBits query identity hash hashWord run found
  exact sourceSetProbeWrite_discard_counts entries answer.1 (sourceSetProbeRun_answer_inside entries tableBits capacity query identity hash hashWord run)
    key pointer hash active

/-- The actual unsigned 64-bit source guard after incrementing fill. The
counter's signed representation and allocation overflow remain explicit
realization obligations; the word multiplications are retained here. -/
@[expose] def SourceSetProbeAddWordGuard (entries : List (PythonSetProbeEntry V)) : Prop :=
  (((sourceSetProbeMetadata entries).filled + 1) * 5) % 2 ^ 64 < ((entries.length - 1) * 3) % 2 ^ 64

omit [DecidableEq V] in
theorem sourceSetProbeAddWordGuard_decode (entries : List (PythonSetProbeEntry V))
    (fillFits : ((sourceSetProbeMetadata entries).filled + 1) * 5 < 2 ^ 64)
    (maskFits : (entries.length - 1) * 3 < 2 ^ 64) :
    SourceSetProbeAddWordGuard entries ↔ ((sourceSetProbeMetadata entries).filled + 1) * 5 < (entries.length - 1) * 3 := by
  simp only [SourceSetProbeAddWordGuard, Nat.mod_eq_of_lt fillFits, Nat.mod_eq_of_lt maskFits]

omit [DecidableEq V] in
theorem sourceSetProbeAddWordGuard_fits (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (size : tableBits ≤ 61) (capacity : entries.length = 2 ^ tableBits)
    (valid : PythonSetMetadataValid (sourceSetProbeMetadata entries)) :
    ((sourceSetProbeMetadata entries).filled + 1) * 5 < 2 ^ 64 ∧ (entries.length - 1) * 3 < 2 ^ 64 := by
  have capBound : entries.length ≤ 2 ^ 61 := by
    rw [capacity]
    exact Nat.pow_le_pow_of_le (by decide) size
  have filled : (sourceSetProbeMetadata entries).filled < entries.length := valid.2.1
  have five : 2 ^ 61 * 5 < 2 ^ 64 := by decide
  have three : 2 ^ 61 * 3 < 2 ^ 64 := by decide
  constructor <;> omega

theorem sourceSetProbeAddSlots_no_resize_word (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (capacity : entries.length = 2 ^ tableBits) (query : V) (identity : Nat) (hash : Int) (hashWord : Nat)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity hash
      (pythonSetProbeInitial tableBits hashWord) answer positions rounds comparisons) (unused : answer.2 = false)
    (fillFits : ((sourceSetProbeMetadata entries).filled + 1) * 5 < 2 ^ 64)
    (maskFits : (entries.length - 1) * 3 < 2 ^ 64) (stay : SourceSetProbeAddWordGuard entries) :
    sourceSetProbeMetadata (sourceSetProbeAddSlots entries query identity hash answer) =
      pythonSetMetadataStep (sourceSetProbeMetadata entries) .addUnused :=
  sourceSetProbeAddSlots_no_resize entries tableBits capacity query identity hash hashWord run unused
    ((sourceSetProbeAddWordGuard_decode entries fillFits maskFits).mp stay)

end LNF.Reducible
