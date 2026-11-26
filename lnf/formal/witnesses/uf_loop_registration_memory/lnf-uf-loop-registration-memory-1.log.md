Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[300/300] Compile LNF.Reducible.SourceUfLoopRegistrationMemory
LNF/Reducible/SourceUfLoopRegistrationMemory.lean:33:20: error: don't know how to synthesize implicit argument `after`
  @snapshotPayloadFrame_role before (replaceObject before.heap self ?m.142) role (replaceOwned_roleFrame ?m.142 owned)
    excluded
context:
before after : OwnedHeap
self : Nat
name : String
value : Value
role : StorageRole
owned : before.owners self = some role
excluded : ¬SnapshotPayloadRegion role
run : ownedTreeAttributeAssign before self name value = some after
entries✝ : String → Option Value
iterationOrder✝ : List String
typed : before.heap self = some (Object.attributes entries✝ iterationOrder✝)
actual :
  replaceObject before.heap self
      (Object.attributes (fun current => if current = name then some value else entries✝ current)
        (if entries✝ name = none then iterationOrder✝ ++ [name] else iterationOrder✝)) =
    after.heap
⊢ Heap
LNF/Reducible/SourceUfLoopRegistrationMemory.lean:33:70: error: don't know how to synthesize placeholder for argument `object`
context:
before after : OwnedHeap
self : Nat
name : String
value : Value
role : StorageRole
owned : before.owners self = some role
excluded : ¬SnapshotPayloadRegion role
run : ownedTreeAttributeAssign before self name value = some after
entries✝ : String → Option Value
iterationOrder✝ : List String
typed : before.heap self = some (Object.attributes entries✝ iterationOrder✝)
actual :
  replaceObject before.heap self
      (Object.attributes (fun current => if current = name then some value else entries✝ current)
        (if entries✝ name = none then iterationOrder✝ ++ [name] else iterationOrder✝)) =
    after.heap
⊢ Object
LNF/Reducible/SourceUfLoopRegistrationMemory.lean:33:7: error: failed to infer `have` declaration type
LNF/Reducible/SourceUfLoopRegistrationMemory.lean:28:41: error: unsolved goals
case some.attributes
before after : OwnedHeap
self : Nat
name : String
value : Value
role : StorageRole
owned : before.owners self = some role
excluded : ¬SnapshotPayloadRegion role
run : ownedTreeAttributeAssign before self name value = some after
entries✝ : String → Option Value
iterationOrder✝ : List String
typed : before.heap self = some (Object.attributes entries✝ iterationOrder✝)
actual :
  replaceObject before.heap self
      (Object.attributes (fun current => if current = name then some value else entries✝ current)
        (if entries✝ name = none then iterationOrder✝ ++ [name] else iterationOrder✝)) =
    after.heap
⊢ SnapshotPayloadFrame before after

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfLoopRegistrationMemory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfLoopRegistrationMemory.log
