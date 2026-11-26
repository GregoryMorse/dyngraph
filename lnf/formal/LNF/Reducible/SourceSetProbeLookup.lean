module

public import LNF.PythonSetProbeTermination
public import LNF.Reducible.SourceSetCapacityHistory

public section

/-! Connect probe existence/all-run costs to the SAME physical table's
array/slot and matched mutation metadata. Unused space is derived, not a
wanted termination certificate. Arrays are represented by finite lists;
getElem? only decodes the indexed memory read and no list-traversal time
is substituted. Integer hash/equality, placement/heap and vendor-binary
realization remain separate from this frozen-key probe-kernel result. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourceSetProbeSlot : PythonSetProbeEntry V → PythonSetSlot V
  | .empty => .empty
  | .dummy => .dummy
  | .active key _ _ => .active key

@[expose] def sourceSetProbeArray (entries : List (PythonSetProbeEntry V)) (index : Nat) : PythonSetProbeEntry V :=
  (entries[index]?).getD .empty

theorem sourceSetProbeArray_virgin (entries : List (PythonSetProbeEntry V))
    (space : pythonSetFilledSlots (entries.map sourceSetProbeSlot) < entries.length) :
    ∃ position, position < entries.length ∧ sourceSetProbeArray entries position = .empty := by
  have decoded : pythonSetFilledSlots (entries.map sourceSetProbeSlot) < (entries.map sourceSetProbeSlot).length := by
    simpa only [List.length_map] using space
  obtain ⟨entry, present, empty⟩ := List.mem_map.mp (pythonSetFilledSlots_virgin (entries.map sourceSetProbeSlot) decoded)
  have entryEmpty : entry = .empty := by
    cases entry with
    | empty => rfl
    | dummy => cases empty
    | active key identity hash => cases empty
  rw [entryEmpty] at present
  obtain ⟨position, inside, value⟩ := List.mem_iff_getElem.mp present
  exact ⟨position, inside, by simp only [sourceSetProbeArray, List.getElem?_eq_getElem inside, value]; rfl⟩

theorem sourceSetProbeArray_lookup_bounded (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (signed : tableBits ≤ 63) (capacity : entries.length = 2 ^ tableBits)
    (space : pythonSetFilledSlots (entries.map sourceSetProbeSlot) < entries.length)
    (query : V) (identity : Nat) (hash : Int) (hashWord : Nat) (word : hashWord < 2 ^ 64)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity hash
      (pythonSetProbeInitial tableBits hashWord) answer positions rounds comparisons) :
    rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) ∧ comparisons ≤ positions.length ∧
      ∀ position, position ∈ positions → position < entries.length ∧ position + 9 < 2 ^ 64 := by
  obtain ⟨position, inside, empty⟩ := sourceSetProbeArray_virgin entries space
  have virgin : ∃ position, position < 2 ^ tableBits ∧ sourceSetProbeArray entries position = .empty :=
    ⟨position, by rwa [capacity] at inside, empty⟩
  have bounded := pythonSetProbeRun_bounded (sourceSetProbeArray entries) tableBits (by omega) query identity hash
    (pythonSetProbeInitial tableBits hashWord) (pythonSetProbeInitial_inside tableBits hashWord) word virgin run
  rw [← capacity] at bounded
  refine ⟨bounded.1, bounded.2.1, bounded.2.2, ?_⟩
  intro position present
  have within := pythonSetProbeRun_indices (sourceSetProbeArray entries) 64 tableBits query identity hash run
    (pythonSetProbeInitial_inside tableBits hashWord) position present
  have signedSize : position < 2 ^ 63 :=
    Nat.lt_of_lt_of_le within (Nat.pow_le_pow_of_le (by decide) signed)
  exact ⟨by rwa [capacity], pythonSetProbeWindow_no_word_overflow position signedSize⟩

theorem sourceSetProbeArray_lookup_exists (entries : List (PythonSetProbeEntry V)) (tableBits : Nat)
    (signed : tableBits ≤ 63) (capacity : entries.length = 2 ^ tableBits)
    (space : pythonSetFilledSlots (entries.map sourceSetProbeSlot) < entries.length)
    (query : V) (identity : Nat) (hash : Int) (hashWord : Nat) (word : hashWord < 2 ^ 64) :
    ∃ answer positions rounds comparisons,
      PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity hash
        (pythonSetProbeInitial tableBits hashWord) answer positions rounds comparisons ∧
      rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) ∧ comparisons ≤ positions.length ∧
      ∀ position, position ∈ positions → position < entries.length ∧ position + 9 < 2 ^ 64 := by
  obtain ⟨position, inside, empty⟩ := sourceSetProbeArray_virgin entries space
  have virgin : ∃ position, position < 2 ^ tableBits ∧ sourceSetProbeArray entries position = .empty :=
    ⟨position, by rwa [capacity] at inside, empty⟩
  obtain ⟨answer, positions, rounds, comparisons, run, _⟩ := pythonSetProbeRun_exists_bounded (sourceSetProbeArray entries) tableBits (by omega)
    query identity hash (pythonSetProbeInitial tableBits hashWord) (pythonSetProbeInitial_inside tableBits hashWord) word virgin
  exact ⟨answer, positions, rounds, comparisons, run,
    sourceSetProbeArray_lookup_bounded entries tableBits signed capacity space query identity hash hashWord word run⟩

theorem sourceSetProbeArray_history_space (tables : V → List (PythonSetSlot V)) (histories : V → List PythonSetMutationBranch)
    (history : SourceSetHistoryRepresentation tables histories) (node : V) (entries : List (PythonSetProbeEntry V))
    (decoded : entries.map sourceSetProbeSlot = tables node) :
    pythonSetFilledSlots (entries.map sourceSetProbeSlot) < entries.length := by
  have valid := pythonSetMetadataHistory_valid (histories node)
  have size : entries.length = (tables node).length := by
    have sizes := congrArg List.length decoded
    simpa only [List.length_map] using sizes
  rw [decoded, size, (history node).1, (history node).2.2]
  exact valid.2.1

theorem sourceSetProbeArray_lookup_from_history (tables : V → List (PythonSetSlot V)) (histories : V → List PythonSetMutationBranch)
    (history : SourceSetHistoryRepresentation tables histories) (node : V) (entries : List (PythonSetProbeEntry V))
    (decoded : entries.map sourceSetProbeSlot = tables node)
    (tableBits : Nat) (signed : tableBits ≤ 63) (capacity : entries.length = 2 ^ tableBits)
    (query : V) (identity : Nat) (hash : Int) (hashWord : Nat) (word : hashWord < 2 ^ 64) :
    ∃ answer positions rounds comparisons,
      PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity hash
        (pythonSetProbeInitial tableBits hashWord) answer positions rounds comparisons ∧
      rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) ∧ comparisons ≤ positions.length ∧
      ∀ position, position ∈ positions → position < entries.length ∧ position + 9 < 2 ^ 64 :=
  sourceSetProbeArray_lookup_exists entries tableBits signed capacity
    (sourceSetProbeArray_history_space tables histories history node entries decoded) query identity hash hashWord word

theorem sourceSetProbeArray_lookup_cost_from_history (tables : V → List (PythonSetSlot V)) (histories : V → List PythonSetMutationBranch)
    (history : SourceSetHistoryRepresentation tables histories) (node : V) (entries : List (PythonSetProbeEntry V))
    (decoded : entries.map sourceSetProbeSlot = tables node)
    (tableBits : Nat) (signed : tableBits ≤ 63) (capacity : entries.length = 2 ^ tableBits)
    (query : V) (identity : Nat) (hash : Int) (hashWord : Nat) (word : hashWord < 2 ^ 64)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity hash
      (pythonSetProbeInitial tableBits hashWord) answer positions rounds comparisons) :
    rounds ≤ 21 + 8 * sourceSetHistoricalPeak histories node ∧
      positions.length ≤ 210 + 80 * sourceSetHistoricalPeak histories node ∧ comparisons ≤ positions.length := by
  have bounded := sourceSetProbeArray_lookup_bounded entries tableBits signed capacity
    (sourceSetProbeArray_history_space tables histories history node entries decoded) query identity hash hashWord word run
  have sizes := congrArg List.length decoded
  simp only [List.length_map] at sizes
  have allocated := sourceSetHistoryRepresentation_capacity tables histories history node
  change (tables node).length ≤ _ at allocated
  rw [← sizes] at allocated
  constructor
  · omega
  · constructor
    · have slots := bounded.2.1
      omega
    · exact bounded.2.2.1

end LNF.Reducible
