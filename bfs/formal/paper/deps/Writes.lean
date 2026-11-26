module
public import Instability

@[expose] public section

/-! The paper's DIRECT-ENTRY in-place map interface. Each transition writes
one exposed cell; auxiliary computation is unrestricted and uncounted.
Replacing the whole map by swapping a pointer is outside this interface.
The lower bound holds for each concrete write trace, including one selected
by a randomized or stateful algorithm. -/
namespace DynamicLexBFS.Writes
open Completion Relabel Instability

def write (A : Nat → Nat) (i value : Nat) := fun j => if j = i then value else A j

def applyWrites : (Nat → Nat) → List (Nat × Nat) → Nat → Nat
  | A, [] => A
  | A, (i,value) :: rest => applyWrites (write A i value) rest

theorem unwritten_unchanged (A : Nat → Nat) (trace : List (Nat × Nat)) (j : Nat)
    (hn : j ∉ trace.map Prod.fst) : applyWrites A trace j = A j := by
  induction trace generalizing A with
  | nil => rfl
  | cons p ps ih =>
    have hp : j ≠ p.1 := by simpa using fun hj => hn (by simp [hj])
    have hs : j ∉ ps.map Prod.fst := fun hj => hn (by simp [hj])
    cases p with
    | mk i v => simp only [applyWrites, ih _ hs, write, ite_eq_right hp]

/-- One changed exposed position needs at least one write to that position. -/
theorem writes_cover_hamming (old new : List Nat) (trace : List (Nat × Nat))
    (hfinal : ∀ i, i < old.length → applyWrites (position old 0) trace i = position new 0 i) :
    hamming old new ≤ trace.length := by
  let changed := (List.range old.length).filter (fun i => position old 0 i != position new 0 i)
  have hn : changed.Nodup := List.nodup_range.filter _
  have hs : changed ⊆ trace.map Prod.fst := by
    intro i hi
    obtain ⟨hin, hne⟩ := List.mem_filter.mp hi
    have hi' := List.mem_range.mp hin
    by_cases hm : i ∈ trace.map Prod.fst
    · exact hm
    · have hu := unwritten_unchanged (position old 0) trace i hm
      rw [hfinal i hi'] at hu
      simp [hu] at hne
  have hh := hn.length_le_of_subset hs
  simpa only [hamming, List.countP_eq_length_filter, List.length_map, changed] using hh

/-- The actual lower bound for every direct-entry write trace on the family. -/
theorem instability_writes (n : Nat) (hn : 5 ≤ n) (old new : List Nat)
    (hold : RootedOrder (path n) 0 (List.range n) old)
    (hnew : RootedOrder (shortcut n) 0 (List.range n) new)
    (trace : List (Nat × Nat))
    (hfinal : ∀ i, i < old.length → applyWrites (position old 0) trace i = position new 0 i) :
    n-3 ≤ trace.length :=
  Nat.le_trans (instability_distance n hn old new hold hnew) (writes_cover_hamming old new trace hfinal)

theorem reverse_instability_writes (n : Nat) (hn : 5 ≤ n) (old new : List Nat)
    (hold : RootedOrder (path n) 0 (List.range n) old)
    (hnew : RootedOrder (shortcut n) 0 (List.range n) new)
    (trace : List (Nat × Nat))
    (hfinal : ∀ i, i < new.length → applyWrites (position new 0) trace i = position old 0 i) :
    n-3 ≤ trace.length :=
  Nat.le_trans ((general_instability n hn).2.2 old new hold hnew).2 (writes_cover_hamming new old trace hfinal)

end DynamicLexBFS.Writes
