module

import LNF.Reducible.SourceNativeSetNextKey
public import LNF.Reducible.SourceNativeGraphPredConstructor

public section

/-! Current pred add effects frame the actual outgoing receiver word ranges.
Reference uniqueness derives receiver distinction even for self-loops. These
frames keep a native next cursor's suffix initialized on the updated shared
heap; no final frozen-table/frame certificate is an ordinary input. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGraphCallStep_client_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {request : NativeGraphCallRequest V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {event : SourceGraphSetEvent V} {failed : Bool} {cost : SourceSetCallCost}
    (step : NativeGraphCallStep dummy objectValue scratch hash request registry graph after result event failed cost)
    (ok : failed = false) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) :
    NativeGraphClientReady dummy objectValue scratch hash after result := by
  have preserved := nativeGraphCallStep_preserves dummy objectValue scratch hash step ready.receivers ready.binding
  have receivers := preserved.2.2.1 ok
  cases step with
  | call object table record before branch nativeResult cost reference found completed present call source =>
    have current := receivers.fields object nativeResult.destination nativeResult.state (nativeSetRegistryWrite_self registry object nativeResult)
    exact ⟨current.allocationsValid, current.heapValid, current.ranges.2.1, receivers,
      sourceGraphSetStep_valid 16 (by omega) hash nativeSetHashWord64 objectValue source ready.graphValid,
      sourceGraphSetStep_ready 16 hash nativeSetHashWord64 objectValue source ok ready.graphReady, preserved.1⟩

theorem nativeGraphPredCallStep_outgoing_client_frame (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (a b : V) (identity : Nat) (malloc : NativeSetReceiverState V → Nat → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {event : SourceGraphSetEvent V} {failed : Bool} {cost : SourceSetCallCost}
    (step : NativeGraphCallStep dummy objectValue scratch hash ⟨false, b, ⟨true, a, identity, malloc⟩⟩ registry graph after result event failed cost)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (outgoing table : Nat) (state : SourceSetStoredState V)
    (reference : graph.refs true a = some outgoing) (present : registry.records outgoing = some (table, state)) :
    after.records outgoing = some (table, state) ∧
      NativeSetReceiverReady dummy objectValue outgoing scratch (nativeSetRegistryReceiver after table state) ∧
      (∀ address, NativeWordMember (nativeSetObjectBuffer outgoing) address → after.heap address = registry.heap address) ∧
      ∀ address, NativeWordMember (nativeSetTableBuffer table state.array.entries.length) address → after.heap address = registry.heap address := by
  cases step with
  | call object receiverTable record before branch nativeResult cost receiverRef found completed receiverPresent call source =>
    have different : outgoing ≠ object := by
      intro same
      subst outgoing
      have roles := ready.graphValid.2.2 true a false b object reference receiverRef
      cases roles.1
    have peer := ready.receivers.fields outgoing table state present
    have preserved := nativeSetRegistryCall_preserves dummy objectValue scratch hash object _ registry call ready.receivers
    obtain ⟨oldTable, oldState, oldPresent, nativeCall, geometry, frames⟩ := call
    have regions := ready.receivers.separated object oldTable oldState outgoing table state oldPresent present (Ne.symm different)
    have objectFrame := frames _ peer.storage.1 (by change 0 < 25; decide) regions.1
    have positive : 0 < (nativeSetTableBuffer table state.array.entries.length).words := by
      have cap : 0 < state.array.entries.length := by
        have size : state.array.entries.length = 2 ^ state.array.tableBits := peer.allocation.1
        rw [size]
        exact Nat.two_pow_pos _
      change 0 < 2 * state.array.entries.length
      omega
    have tableFrame := frames _ peer.storage.2.1 positive regions.2
    exact ⟨(nativeSetRegistryWrite_other registry object outgoing nativeResult different).trans present,
      preserved.2.2 outgoing table state different present, objectFrame.2, tableFrame.2⟩

omit [DecidableEq V] in
theorem nativeSetNextScan_remaining_drop (entries : List (PythonSetProbeEntry V)) :
    (pythonSetNextScan (entries.map sourceSetProbeSlot)).remaining =
      (entries.drop (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected).map sourceSetProbeSlot := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    cases entry with
    | empty | dummy => simpa only [List.map_cons, sourceSetProbeSlot, pythonSetNextScan, List.drop_succ_cons] using ih
    | active => rfl

omit [DecidableEq V] in
theorem nativeSetNextScan_suffix_end (entries : List (PythonSetProbeEntry V)) (position slots : Nat) (ending : position + entries.length = slots) :
    position + (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected +
      (entries.drop (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected).length = slots := by
  have bounded := pythonSetNextScan_work (entries.map sourceSetProbeSlot)
  simp only [List.length_map] at bounded
  simp only [List.length_drop]
  omega

end LNF.Reducible
