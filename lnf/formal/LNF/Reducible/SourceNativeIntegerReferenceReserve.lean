module

public import LNF.Reducible.SourceNativeIntegerCurrentReferences

public section

/-! Exact one-call count update and pointwise reserve arithmetic for recorded
query/outcome sequences. This arithmetic does not assert a completed runtime
call history or invent an initial global reference budget. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerAddReferenceSpent (outcome : Option PythonSetMutationBranch) : Nat :=
  if outcome = some .addExisting then 0 else 1

theorem nativeIntegerAddReferenceSpent_bound (outcome : Option PythonSetMutationBranch) :
    nativeIntegerAddReferenceSpent outcome ≤ 1 := by
  unfold nativeIntegerAddReferenceSpent
  split <;> omega

theorem nativeIntegerStoredAddQueryCount_spent (count : Nat) (outcome : Option PythonSetMutationBranch) :
    nativePinnedIntegerStoredAddQueryCount count outcome = count + nativeIntegerAddReferenceSpent outcome := by
  cases outcome with
  | none => simp [nativePinnedIntegerStoredAddQueryCount, nativeIntegerAddReferenceSpent]
  | some branch => cases branch <;> simp [nativePinnedIntegerStoredAddQueryCount, nativeIntegerAddReferenceSpent]

@[expose] def nativeIntegerBeforeCounts (p : NativeIntegerProbeParameters) (count pointer : Nat) : Nat :=
  if pointer = p.queryPointer then count else p.counts pointer

theorem nativeIntegerBeforeCounts_observed (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (count : Nat)
    (queryRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer p.queryPointer) 0 count)
    (fields : NativeIntegerProbeTableFields allocations heap p entries)
    (slot : Nat) (inside : slot < entries.length) (value : Int) (pointer : Nat) (cached : Int)
    (active : sourceSetProbeArray entries slot = .active value pointer cached) :
    nativeAlignedByteWordHeap heap pointer = some (nativeIntegerBeforeCounts p count pointer) := by
  by_cases same : pointer = p.queryPointer
  · subst pointer
    simpa only [nativeIntegerBeforeCounts, ↓reduceIte, nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero] using queryRead.observed
  · simpa only [nativeIntegerBeforeCounts, ite_eq_right same] using (fields.keys slot inside value pointer cached active).countRead

theorem nativeIntegerAddCurrentCounts_step (p : NativeIntegerProbeParameters) (count : Nat) (outcome : Option PythonSetMutationBranch) (pointer : Nat) :
    nativeIntegerAddCurrentCounts p count outcome pointer = nativeIntegerBeforeCounts p count pointer +
      (if pointer = p.queryPointer then nativeIntegerAddReferenceSpent outcome else 0) := by
  unfold nativeIntegerAddCurrentCounts nativeIntegerBeforeCounts
  by_cases same : pointer = p.queryPointer
  · simp only [ite_eq_left same]; exact nativeIntegerStoredAddQueryCount_spent count outcome
  · simp only [ite_eq_right same, Nat.add_zero]

theorem nativeIntegerStoredAddQueryCount_reserve (count reserve : Nat) (outcome : Option PythonSetMutationBranch)
    (room : count + reserve + 1 < 2 ^ 63) (available : nativeIntegerAddReferenceSpent outcome ≤ reserve) :
    nativePinnedIntegerStoredAddQueryCount count outcome + (reserve - nativeIntegerAddReferenceSpent outcome) + 1 < 2 ^ 63 := by
  rw [nativeIntegerStoredAddQueryCount_spent]
  omega

theorem nativeIntegerAddCurrentCounts_reserve (p : NativeIntegerProbeParameters) (count : Nat) (outcome : Option PythonSetMutationBranch) (pointer reserve : Nat)
    (room : nativeIntegerBeforeCounts p count pointer + reserve + 1 < 2 ^ 63)
    (available : (if pointer = p.queryPointer then nativeIntegerAddReferenceSpent outcome else 0) ≤ reserve) :
    nativeIntegerAddCurrentCounts p count outcome pointer +
      (reserve - (if pointer = p.queryPointer then nativeIntegerAddReferenceSpent outcome else 0)) + 1 < 2 ^ 63 := by
  rw [nativeIntegerAddCurrentCounts_step]
  omega

def nativeIntegerReferenceLedger : List (Nat × Option PythonSetMutationBranch) → Nat → Nat
  | [], _ => 0
  | call :: calls, pointer => (if call.1 = pointer then nativeIntegerAddReferenceSpent call.2 else 0) + nativeIntegerReferenceLedger calls pointer

def nativeIntegerReferenceAdvance (counts : Nat → Nat) (call : Nat × Option PythonSetMutationBranch) : Nat → Nat :=
  fun pointer => counts pointer + (if call.1 = pointer then nativeIntegerAddReferenceSpent call.2 else 0)

def nativeIntegerReferenceCountsAfter (counts : Nat → Nat) : List (Nat × Option PythonSetMutationBranch) → Nat → Nat
  | [], pointer => counts pointer
  | call :: calls, pointer => nativeIntegerReferenceCountsAfter (nativeIntegerReferenceAdvance counts call) calls pointer

theorem nativeIntegerReferenceCountsAfter_ledger (counts : Nat → Nat) (calls : List (Nat × Option PythonSetMutationBranch)) (pointer : Nat) :
    nativeIntegerReferenceCountsAfter counts calls pointer = counts pointer + nativeIntegerReferenceLedger calls pointer := by
  induction calls generalizing counts with
  | nil => simp [nativeIntegerReferenceCountsAfter, nativeIntegerReferenceLedger]
  | cons call calls ih =>
    simp only [nativeIntegerReferenceCountsAfter, ih, nativeIntegerReferenceAdvance, nativeIntegerReferenceLedger]
    omega

theorem nativeIntegerReferenceLedger_length (calls : List (Nat × Option PythonSetMutationBranch)) (pointer : Nat) :
    nativeIntegerReferenceLedger calls pointer ≤ calls.length := by
  induction calls with
  | nil => simp [nativeIntegerReferenceLedger]
  | cons call calls ih =>
    have bound := nativeIntegerAddReferenceSpent_bound call.2
    simp only [nativeIntegerReferenceLedger, List.length_cons]
    split <;> omega

theorem nativeIntegerReferenceCountsAfter_reserve (counts : Nat → Nat) (calls : List (Nat × Option PythonSetMutationBranch)) (pointer reserve : Nat)
    (room : counts pointer + reserve + 1 < 2 ^ 63) (available : nativeIntegerReferenceLedger calls pointer ≤ reserve) :
    nativeIntegerReferenceCountsAfter counts calls pointer + (reserve - nativeIntegerReferenceLedger calls pointer) + 1 < 2 ^ 63 := by
  rw [nativeIntegerReferenceCountsAfter_ledger]
  omega

end LNF.Reducible
