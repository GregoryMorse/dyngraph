Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[418/418] Compile LNF.Reducible.SourceRebuildSemanticSuffix
LNF/Reducible/SourceRebuildSemanticSuffix.lean:50:7: error: unsolved goals
V : Type u
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
tree children intervals reverse stack visited cursor : Nat
node : V
time finalTime : Int
localIndex : Nat
before after : OwnedHeap
previous : List Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ finalTime✝ : Int
next : SourceRebuildNextRun none (Value.reference cursor) index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some true
tail :
  SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none (layout.label (some node))
    time (Value.reference cursor) (index✝ + 1) { heap := nextHeap✝, owners := before✝.owners } finalTime✝ after✝
ih :
  ∀ {index : Int},
    GraphInputReads { heap := nextHeap✝, owners := before✝.owners }.heap layout none successors →
      { heap := nextHeap✝, owners := before✝.owners }.heap cursor =
          some (Object.array [Value.reference (layout.cell (some node)), Value.integer index]) →
        { heap := nextHeap✝, owners := before✝.owners }.heap visited = some (Object.set previous) →
          (finalTime✝ = time + 1 ∧
              ∀ (candidate : Int),
                ¬SourceRebuildSuffixDebt { heap := nextHeap✝, owners := before✝.owners }.heap visited
                    (encodeNodes layout.label (successors (some node))) index candidate) ∨
            finalTime✝ = time ∧
              ∃ child descentBefore descentIndex,
                some child ∈ successors (some node) ∧
                  descentBefore.heap cursor =
                      some (Object.array [Value.reference (layout.cell (some node)), Value.integer descentIndex]) ∧
                    nativeIntSetContains descentBefore.heap (Value.reference visited) (layout.label (some child)) =
                        some false ∧
                      SourceRebuildDescendRun tree children stack (layout.label (some node)) (layout.label (some child))
                          (Value.reference cursor) descentBefore after✝ ∧
                        ∀ (candidate : Int),
                          SourceRebuildSuffixDebt { heap := nextHeap✝, owners := before✝.owners }.heap visited
                              (encodeNodes layout.label (successors (some node))) index candidate ↔
                            candidate = layout.label (some child) ∨
                              SourceRebuildSuffixDebt descentBefore.heap visited
                                (encodeNodes layout.label (successors (some node))) descentIndex candidate
index : Int
reads : GraphInputReads before✝.heap layout none successors
typed : before✝.heap cursor = some (Object.array [Value.reference (layout.cell (some node)), Value.integer index])
visitedTyped : before✝.heap visited = some (Object.set previous)
nextTyped :
  nextHeap✝ cursor = some (Object.array [Value.reference (layout.cell (some node)), Value.integer (index + 1)])
frame : nextHeap✝ visited = before✝.heap visited
split :
  ∀ (candidate : Int),
    SourceRebuildSuffixDebt before✝.heap visited (encodeNodes layout.label (successors (some node))) index candidate ↔
      candidate = child✝ ∧ nativeIntSetContains before✝.heap (Value.reference visited) child✝ = some false ∨
        SourceRebuildSuffixDebt nextHeap✝ visited (encodeNodes layout.label (successors (some node))) (index + 1)
          candidate
⊢ encodeNodes layout.label (successors (some node)) = ?m.143

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildSemanticSuffix; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildSemanticSuffix.log
