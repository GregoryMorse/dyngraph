module

public import LNF.Reducible.SourceSetResize

public section

/-! Rebuild retains the SAME active value/pointer/cache triples. Every final
active entry originates in an actual initial entry, not merely in a key-set
permutation that could lose pointer or cached-hash provenance. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

theorem sourceSetProbeArray_inside_mem (entries : List (PythonSetProbeEntry V)) (index : Nat) (inside : index < entries.length) :
    sourceSetProbeArray entries index ∈ entries := by
  simp only [sourceSetProbeArray, List.getElem?_eq_getElem inside, Option.getD_some]
  exact List.getElem_mem inside

theorem sourceSetProbeEntry_mem_index (entries : List (PythonSetProbeEntry V)) (entry : PythonSetProbeEntry V) (present : entry ∈ entries) :
    ∃ index, index < entries.length ∧ sourceSetProbeArray entries index = entry := by
  obtain ⟨index, inside, value⟩ := List.mem_iff_getElem.mp present
  exact ⟨index, inside, by simp only [sourceSetProbeArray, List.getElem?_eq_getElem inside, value, Option.getD_some]⟩

theorem sourceSetRehashRun_active_origin (tableBits : Nat) (hashWord : Int → Nat)
    {todo entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetRehashRun tableBits hashWord todo entries result scans slots rounds)
    (value : V) (pointer : Nat) (hash : Int) (present : PythonSetProbeEntry.active value pointer hash ∈ result) :
    PythonSetProbeEntry.active value pointer hash ∈ todo ∨ PythonSetProbeEntry.active value pointer hash ∈ entries := by
  induction run with
  | done => exact Or.inr present
  | empty tail ih | dummy tail ih =>
    rcases ih present with old | initial
    · exact Or.inl (List.mem_cons_of_mem _ old)
    · exact Or.inr initial
  | active clean tail ih =>
    rcases ih present with old | written
    · exact Or.inl (List.mem_cons_of_mem _ old)
    · rcases List.mem_or_eq_of_mem_set written with initial | same
      · exact Or.inr initial
      · exact Or.inl (by simp only [List.mem_cons]; exact Or.inl same)

theorem sourceSetResizeRun_active_origin (minimum : Nat) (embedded : Bool) (hashWord : Int → Nat)
    {entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetResizeRun minimum embedded hashWord entries result scans slots rounds)
    (value : V) (pointer : Nat) (hash : Int) (present : PythonSetProbeEntry.active value pointer hash ∈ result) :
    PythonSetProbeEntry.active value pointer hash ∈ entries := by
  cases run with
  | unchanged => exact present
  | rebuild guard rehash =>
    rcases sourceSetRehashRun_active_origin _ _ rehash value pointer hash present with original | blank
    · exact original
    · have impossible := List.eq_of_mem_replicate blank
      cases impossible

end LNF.Reducible
