Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[329/329] Compile LNF.Reducible.SourceCallerFixedVertexEntry
LNF/Reducible/SourceCallerFixedVertexEntry.lean:123:23: error: unsolved goals
before after : OwnedHeap
layout : SourceRedSeqStateLayout
nodes : List Int
node✝ : Int
rest✝ : List Int
before✝ middle✝ after✝ : OwnedHeap
guard : sourceCallerInsertionCleanupGuard before✝.heap layout.successors layout.predecessors node✝ = some true
head : SourceCallerInsertionCleanupRun layout node✝ before✝ middle✝
tail : SourceCallerInsertionCleanupLoop layout rest✝ middle✝ after✝
ih :
  SourceJointCallerMemory middle✝ layout →
    (∀ (node : Int),
        node ∈ rest✝ →
          node = 1 ∨
            ∃ dictionary cell neighbor,
              (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
                readSubscript middle✝.heap (Value.reference dictionary) (Value.integer node) =
                    some (Value.reference cell) ∧
                  nativeSetMembers middle✝.heap cell neighbor) →
      after✝ = middle✝
memory : SourceJointCallerMemory before✝ layout
retained :
  ∀ (node : Int),
    node ∈ node✝ :: rest✝ →
      node = 1 ∨
        ∃ dictionary cell neighbor,
          (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
            readSubscript before✝.heap (Value.reference dictionary) (Value.integer node) = some (Value.reference cell) ∧
              nativeSetMembers before✝.heap cell neighbor
⊢ ?m.56 = node✝ ∨ ?m.56 ∈ rest✝
LNF/Reducible/SourceCallerFixedVertexEntry.lean:124:6: error: Tactic `subst` failed: invalid equality proof, it is not of the form (x = t) or (t = x)
  ?m.56 = 1

case remove.inl
before after : OwnedHeap
layout : SourceRedSeqStateLayout
nodes : List Int
node✝ : Int
rest✝ : List Int
before✝ middle✝ after✝ : OwnedHeap
guard : sourceCallerInsertionCleanupGuard before✝.heap layout.successors layout.predecessors node✝ = some true
head : SourceCallerInsertionCleanupRun layout node✝ before✝ middle✝
tail : SourceCallerInsertionCleanupLoop layout rest✝ middle✝ after✝
ih :
  SourceJointCallerMemory middle✝ layout →
    (∀ (node : Int),
        node ∈ rest✝ →
          node = 1 ∨
            ∃ dictionary cell neighbor,
              (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
                readSubscript middle✝.heap (Value.reference dictionary) (Value.integer node) =
                    some (Value.reference cell) ∧
                  nativeSetMembers middle✝.heap cell neighbor) →
      after✝ = middle✝
memory : SourceJointCallerMemory before✝ layout
retained :
  ∀ (node : Int),
    node ∈ node✝ :: rest✝ →
      node = 1 ∨
        ∃ dictionary cell neighbor,
          (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
            readSubscript before✝.heap (Value.reference dictionary) (Value.integer node) = some (Value.reference cell) ∧
              nativeSetMembers before✝.heap cell neighbor
root : ?m.56 = 1
⊢ after✝ = before✝
LNF/Reducible/SourceCallerFixedVertexEntry.lean:142:23: error: unsolved goals
before after : OwnedHeap
layout : SourceRedSeqStateLayout
nodes : List Int
root node✝ : Int
rest✝ : List Int
before✝ middle✝ after✝ : OwnedHeap
guard : sourceCallerDeletionCleanupGuard before✝.heap layout.successors layout.predecessors root node✝ = some true
head : SourceCallerInsertionCleanupRun layout node✝ before✝ middle✝
tail : SourceCallerDeletionCleanupLoop layout root rest✝ middle✝ after✝
ih :
  SourceJointCallerMemory middle✝ layout →
    (∀ (node : Int),
        node ∈ rest✝ →
          node = root ∨
            ∃ dictionary cell neighbor,
              (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
                readSubscript middle✝.heap (Value.reference dictionary) (Value.integer node) =
                    some (Value.reference cell) ∧
                  nativeSetMembers middle✝.heap cell neighbor) →
      after✝ = middle✝
memory : SourceJointCallerMemory before✝ layout
retained :
  ∀ (node : Int),
    node ∈ node✝ :: rest✝ →
      node = root ∨
        ∃ dictionary cell neighbor,
          (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
            readSubscript before✝.heap (Value.reference dictionary) (Value.integer node) = some (Value.reference cell) ∧
              nativeSetMembers before✝.heap cell neighbor
⊢ ?m.56 = node✝ ∨ ?m.56 ∈ rest✝
LNF/Reducible/SourceCallerFixedVertexEntry.lean:143:6: error: Tactic `subst` failed: 'root' occurs at
  ?m.56

case remove.inl
before after : OwnedHeap
layout : SourceRedSeqStateLayout
nodes : List Int
root node✝ : Int
rest✝ : List Int
before✝ middle✝ after✝ : OwnedHeap
guard : sourceCallerDeletionCleanupGuard before✝.heap layout.successors layout.predecessors root node✝ = some true
head : SourceCallerInsertionCleanupRun layout node✝ before✝ middle✝
tail : SourceCallerDeletionCleanupLoop layout root rest✝ middle✝ after✝
ih :
  SourceJointCallerMemory middle✝ layout →
    (∀ (node : Int),
        node ∈ rest✝ →
          node = root ∨
            ∃ dictionary cell neighbor,
              (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
                readSubscript middle✝.heap (Value.reference dictionary) (Value.integer node) =
                    some (Value.reference cell) ∧
                  nativeSetMembers middle✝.heap cell neighbor) →
      after✝ = middle✝
memory : SourceJointCallerMemory before✝ layout
retained :
  ∀ (node : Int),
    node ∈ node✝ :: rest✝ →
      node = root ∨
        ∃ dictionary cell neighbor,
          (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
            readSubscript before✝.heap (Value.reference dictionary) (Value.integer node) = some (Value.reference cell) ∧
              nativeSetMembers before✝.heap cell neighbor
same : ?m.56 = root
⊢ after✝ = before✝

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerFixedVertexEntry; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerFixedVertexEntry.log
