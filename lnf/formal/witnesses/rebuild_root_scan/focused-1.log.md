Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[420/420] Compile LNF.Reducible.SourceRebuildRootScan
LNF/Reducible/SourceRebuildRootScan.lean:40:5: error: unsolved goals
V : Type u
heap after : Heap
allsources address localIndex : Nat
index nativeNode : Int
values : List Value
label : Option V → Int
contents : heap allsources = some (Object.array values)
real : ∀ (value : Value), value ∈ values → ∃ node, value = Value.integer (label (some node))
cursor : heap address = some (Object.array [Value.reference allsources, Value.integer index])
run : SourceRebuildNextRun none (Value.reference address) localIndex heap (some nativeNode) after
⊢ values = ?m.40
LNF/Reducible/SourceRebuildRootScan.lean:38:90: error: unsolved goals
V : Type u
heap after : Heap
allsources address localIndex : Nat
index nativeNode : Int
values : List Value
label : Option V → Int
contents : heap allsources = some (Object.array values)
real : ∀ (value : Value), value ∈ values → ∃ node, value = Value.integer (label (some node))
cursor : heap address = some (Object.array [Value.reference allsources, Value.integer index])
run : SourceRebuildNextRun none (Value.reference address) localIndex heap (some nativeNode) after
⊢ ∃ node, label (some node) = nativeNode ∧ Value.integer (label (some node)) ∈ values

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildRootScan; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildRootScan.log
