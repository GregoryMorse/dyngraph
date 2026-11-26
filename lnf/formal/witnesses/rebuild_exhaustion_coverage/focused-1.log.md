Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[414/414] Compile LNF.Reducible.SourceRebuildExhaustionCoverage
LNF/Reducible/SourceRebuildExhaustionCoverage.lean:22:60: error: invalid 'by' tactic, expected type has not been provided
LNF/Reducible/SourceRebuildExhaustionCoverage.lean:30:60: error: invalid 'by' tactic, expected type has not been provided
LNF/Reducible/SourceRebuildExhaustionCoverage.lean:53:36: error(lean.unknownIdentifier): Unknown identifier `dictionaryWrite_mutation`
LNF/Reducible/SourceRebuildExhaustionCoverage.lean:71:7: error: unsolved goals
V : Type u
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
tree children intervals reverse stack visited address : Nat
node : V
time finalTime : Int
localIndex : Nat
before after : OwnedHeap
visitedValues : List Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ finalTime✝ : Int
next : SourceRebuildNextRun none (Value.reference address) index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some true
tail :
  SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none (layout.label (some node))
    time (Value.reference address) (index✝ + 1) { heap := nextHeap✝, owners := before✝.owners } finalTime✝ after✝
ih :
  ∀ {index : Int},
    GraphInputReads { heap := nextHeap✝, owners := before✝.owners }.heap layout none successors →
      { heap := nextHeap✝, owners := before✝.owners }.heap address =
          some (Object.array [Value.reference (layout.cell (some node)), Value.integer index]) →
        { heap := nextHeap✝, owners := before✝.owners }.heap visited = some (Object.set visitedValues) →
          finalTime✝ = time ∨
            after✝.heap visited = { heap := nextHeap✝, owners := before✝.owners }.heap visited ∧
              ∀ (position : Nat) (nativeChild : Int),
                index.toNat ≤ position →
                  (encodeNodes layout.label (successors (some node)))[position]? = some (Value.integer nativeChild) →
                    nativeIntSetContains after✝.heap (Value.reference visited) nativeChild = some true
index : Int
reads : GraphInputReads before✝.heap layout none successors
typed : before✝.heap address = some (Object.array [Value.reference (layout.cell (some node)), Value.integer index])
visitedTyped : before✝.heap visited = some (Object.set visitedValues)
⊢ encodeNodes layout.label (successors (some node)) = ?m.86
LNF/Reducible/SourceRebuildExhaustionCoverage.lean:88:7: error: unsolved goals
V : Type u
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
tree children intervals reverse stack visited address : Nat
node : V
time finalTime : Int
localIndex : Nat
before after : OwnedHeap
visitedValues : List Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
next : SourceRebuildNextRun none (Value.reference address) index✝ before✝.heap none nextHeap✝
clock :
  SourceRebuildExitClockRun intervals reverse (layout.label (some node)) time
    { heap := nextHeap✝, owners := before✝.owners } after✝
index : Int
reads : GraphInputReads before✝.heap layout none successors
typed : before✝.heap address = some (Object.array [Value.reference (layout.cell (some node)), Value.integer index])
visitedTyped : before✝.heap visited = some (Object.set visitedValues)
⊢ encodeNodes layout.label (successors (some node)) = ?m.113

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildExhaustionCoverage; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildExhaustionCoverage.log
