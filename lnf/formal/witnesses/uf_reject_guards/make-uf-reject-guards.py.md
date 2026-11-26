import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
Path('lnf/formal/LNF/Reducible/SourceUfRejectGuardBinding.lean').write_text('''import LNF.Reducible.SourceUfDryRejectWholeHelper

/-! Literal prepared UF insertion preamble, in fixed-vertex edge-update scope.
    Graph receivers are explicit parameters; binding self.succ/self.pred to them
    through legal caller history remains separate. Membership uses native key
    and set reads, with Python's short circuit. Capture and actual registration
    derive the empty registration loop and its identity, not an AFTER premise.
    Native row rollback is extensional: set enumeration may change. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def sourceUfEdgeWasPresent (heap : Heap) (graph : Nat) (key value : Int) : Option Bool := do
  let present ← sourceGraphKeyContains heap graph key
  if present then
    let receiver ← readSubscript heap (.reference graph) (.integer key)
    nativeIntSetContains heap receiver value
  else pure false

inductive SourceUfInsertionPreambleRun (self succ pred : Nat) (targets : UfInsertionTargets)
    (saved : UfInsertionSaved) (links : List UfSavedLink) (x y : Int)
    (before : OwnedHeap) : OwnedHeap → OwnedHeap → Bool → Bool → Prop where
  | preamble {captured registered : OwnedHeap} {hadSucc hadPred : Bool}
      (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
      (successor : sourceUfEdgeWasPresent captured.heap succ x y = some hadSucc)
      (predecessor : sourceUfEdgeWasPresent captured.heap pred y x = some hadPred)
      (registration : SourceUfCallerRegistrationRun self succ pred targets x y captured registered) :
      SourceUfInsertionPreambleRun self succ pred targets saved links x y before
        captured registered hadSucc hadPred

private theorem native_guard {heap : Heap} {graph cell : Nat} {key value : Int}
    {entries : Int → Option Value} {order : List Int} {values : List Int}
    (typed : heap graph = some (.dictionary entries order))
    (read : readSubscript heap (.reference graph) (.integer key) = some (.reference cell))
    (row : heap cell = some (.set (values.map Value.integer))) :
    sourceUfEdgeWasPresent heap graph key value = some (decide (value ∈ values)) := by
  have entry : entries key = some (.reference cell) := by
    simpa only [readSubscript,typed] using read
  simp [sourceUfEdgeWasPresent,sourceGraphKeyContains,typed,entry,read,
    nativeIntSetContains,row,List.mem_map]

theorem sourceUfReject_fixedVertex_guardBinding
    {before captured registered : OwnedHeap} {self succ pred succCell predCell : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {x y : Int} {hadSucc hadPred : Bool}
    {succEntries predEntries : Int → Option Value} {succOrder predOrder : List Int}
    {succValues predValues : List Int} {yReceiver : Value}
    (succTyped : before.heap succ = some (.dictionary succEntries succOrder))
    (predTyped : before.heap pred = some (.dictionary predEntries predOrder))
    (xRead : readSubscript before.heap (.reference succ) (.integer x) = some (.reference succCell))
    (yRead : readSubscript before.heap (.reference succ) (.integer y) = some yReceiver)
    (predRead : readSubscript before.heap (.reference pred) (.integer y) = some (.reference predCell))
    (succRow : before.heap succCell = some (.set (succValues.map Value.integer)))
    (predRow : before.heap predCell = some (.set (predValues.map Value.integer)))
    (run : SourceUfInsertionPreambleRun self succ pred targets saved links x y before
      captured registered hadSucc hadPred) :
    sourceUfNewlyAdded captured.heap succ x y = [] ∧ registered = captured ∧
    hadSucc = decide (y ∈ succValues) ∧ hadPred = decide (x ∈ predValues) := by
  cases run with
  | preamble capture successor predecessor registration =>
    have frame := sourceUfInsertionCapture_existingFrame capture
    have succFrame := frame _ _ succTyped
    have predFrame := frame _ _ predTyped
    have currentX : readSubscript captured.heap (.reference succ) (.integer x) = some (.reference succCell) := by
      simpa only [readSubscript,succFrame] using xRead
    have currentY : readSubscript captured.heap (.reference succ) (.integer y) = some yReceiver := by
      simpa only [readSubscript,succFrame] using yRead
    have currentPred : readSubscript captured.heap (.reference pred) (.integer y) = some (.reference predCell) := by
      simpa only [readSubscript,predFrame] using predRead
    have empty : sourceUfNewlyAdded captured.heap succ x y = [] := by
      simp [sourceUfNewlyAdded,currentX,currentY]
    have identity : registered = captured := by
      cases registration with
      | register loop =>
        rw [empty] at loop
        cases loop
        rfl
    have succGuard := native_guard (value := y) (succFrame.trans succTyped) currentX ((frame _ _ succRow).trans succRow)
    have predGuard := native_guard (value := x) (predFrame.trans predTyped) currentPred ((frame _ _ predRow).trans predRow)
    exact ⟨empty,identity,Option.some.inj (successor.symm.trans succGuard),
      Option.some.inj (predecessor.symm.trans predGuard)⟩

/-- Conditional native discard in reject(), after an actual add. The result
    restores membership for EVERY integer; no original enumeration is assumed. -/
theorem sourceUfReject_nativeRowRollback
    {before added final : Heap} {cell : Nat} {value : Int} {original : List Int}
    (typed : before cell = some (.set (original.map Value.integer)))
    (add : SourceNativeGraphSetRun .add before (.reference cell) value added)
    (cleanup : if value ∈ original then final = added
      else SourceNativeGraphSetRun .discard added (.reference cell) value final) :
    ∃ restored : List Int, final cell = some (.set (restored.map Value.integer)) ∧
      restored.Nodup ∧ ∀ candidate, candidate ∈ restored ↔ candidate ∈ original := by
  obtain ⟨address,previous,current,receiver,oldTyped,newTyped,oldUnique,newUnique,members⟩ :=
    sourceNativeGraphSetRun_membership add
  have addressEq : cell = address := by injection receiver
  subst address
  have previousEq : previous = original := by
    have maps : previous.map Value.integer = original.map Value.integer := by
      exact Object.set.inj (Option.some.inj (oldTyped.symm.trans typed))
    exact (List.map_inj_right (fun _ _ h => Value.integer.inj h)).mp maps
  subst previous
  change ∀ candidate, candidate ∈ current ↔ candidate = value ∨ candidate ∈ original at members
  by_cases present : value ∈ original
  · have same : final = added := by simpa [present] using cleanup
    subst final
    refine ⟨current,newTyped,newUnique,?_⟩
    intro candidate
    exact (members candidate).trans
      (show candidate = value ∨ candidate ∈ original ↔ candidate ∈ original from
        ⟨fun alternatives => alternatives.elim (fun same => same ▸ present) id,Or.inr⟩)
  · have discard : SourceNativeGraphSetRun .discard added (.reference cell) value final := by
      simpa [present] using cleanup
    obtain ⟨address,prior,restored,receiver,priorTyped,finalTyped,priorUnique,restoredUnique,restoredMembers⟩ :=
      sourceNativeGraphSetRun_membership discard
    have addressEq : cell = address := by injection receiver
    subst address
    have priorEq : prior = current := by
      have maps : prior.map Value.integer = current.map Value.integer := by
        exact Object.set.inj (Option.some.inj (priorTyped.symm.trans newTyped))
      exact (List.map_inj_right (fun _ _ h => Value.integer.inj h)).mp maps
    subst prior
    refine ⟨restored,finalTyped,restoredUnique,?_⟩
    intro candidate
    change ∀ candidate, candidate ∈ restored ↔ candidate ≠ value ∧ candidate ∈ current at restoredMembers
    rw [restoredMembers candidate,members candidate]
    constructor
    · rintro ⟨different,same | member⟩
      · exact False.elim (different same)
      · exact member
    · intro member
      exact ⟨fun same => present (same ▸ member),Or.inr member⟩

end LNF.Reducible.DfsD3
''')
