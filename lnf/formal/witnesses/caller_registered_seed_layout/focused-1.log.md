Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[403/403] Compile LNF.Reducible.SourceCallerRegisteredSeedLayout
LNF/Reducible/SourceCallerRegisteredSeedLayout.lean:58:5: error: unknown tactic
LNF/Reducible/SourceCallerRegisteredSeedLayout.lean:53:29: error: unsolved goals
case fresh
before after : OwnedHeap
layout : SourceRedSeqStateLayout
nodes : List Int
different : layout.successors ≠ layout.predecessors
node✝ : Int
rest✝ : List Int
before✝ middle✝ after✝ : OwnedHeap
guard : sourceGraphKeyContains before✝.heap layout.successors node✝ = some false
head : SourceCallerInsertionRegisterRun layout node✝ before✝ middle✝
tail : SourceCallerInsertionRegisterLoop layout rest✝ middle✝ after✝
ih :
  SourceJointCallerMemory middle✝ layout →
    ∀ (key : Int),
      sourceGraphKeyContains after✝.heap layout.successors key = some true ↔
        key ∈ rest✝ ∨ sourceGraphKeyContains middle✝.heap layout.successors key = some true
memory : SourceJointCallerMemory before✝ layout
key : Int
⊢ key ∈ rest✝ ∨ key = node✝ ∨ sourceGraphKeyContains before✝.heap layout.successors key = some true ↔
    (key = node✝ ∨ key ∈ rest✝) ∨ sourceGraphKeyContains before✝.heap layout.successors key = some true

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerRegisteredSeedLayout; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerRegisteredSeedLayout.log
