Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[263/263] Compile LNF.Reducible.SourceTreeParentChildReverse
LNF/Reducible/SourceTreeParentChildReverse.lean:27:13: error: unsolved goals
children : Int → Option (List Value)
parents : Int → Option Value
node root : Int
rootValues : List Value
reverse : SnapshotParentChildReverse children parents
childAbsent : children node = none
rootData : children root = some rootValues
different : node ≠ root
parent :
  (fun current => if current = node then some (Value.integer root) else parents current) node =
    some (Value.integer root)
⊢ rootValues ++ [Value.integer node] = ?m.112
LNF/Reducible/SourceTreeParentChildReverse.lean:27:46: error: `simp` made no progress
LNF/Reducible/SourceTreeParentChildReverse.lean:35:15: error: unsolved goals
children : Int → Option (List Value)
parents : Int → Option Value
node root : Int
rootValues : List Value
reverse : SnapshotParentChildReverse children parents
childAbsent : children node = none
rootData : children root = some rootValues
different : node ≠ root
target : Int
fresh : ¬target = node
parent :
  (fun current => if current = node then some (Value.integer root) else parents current) target =
    some (Value.integer root)
oldParent : parents target = some (Value.integer root)
notNode : root ≠ node
member : Value.integer target ∈ rootValues
row : children root = some rootValues
⊢ [Value.integer node] = ?m.232
LNF/Reducible/SourceTreeParentChildReverse.lean:54:15: error: unsolved goals
children : Int → Option (List Value)
parents : Int → Option Value
root source target : Int
rootValues sourceValues : List Value
reverse : SnapshotParentChildReverse children parents
rootData : children root = some rootValues
sourceData : children source = some sourceValues
virtual : ¬source = root
actual : snapshotAddEdgeParents parents root source target target = some (Value.integer source)
⊢ sourceValues ++ [Value.integer target] = ?m.77
LNF/Reducible/SourceTreeParentChildReverse.lean:54:80: error: `simp` made no progress
LNF/Reducible/SourceTreeParentChildReverse.lean:62:17: error: unsolved goals
children : Int → Option (List Value)
parents : Int → Option Value
root source target : Int
rootValues sourceValues : List Value
reverse : SnapshotParentChildReverse children parents
rootData : children root = some rootValues
sourceData : children source = some sourceValues
virtual : ¬source = root
child : Int
changed : ¬child = target
actual : snapshotAddEdgeParents parents root source target child = some (Value.integer source)
oldParent : parents child = some (Value.integer source)
member : Value.integer child ∈ sourceValues
row : children source = some sourceValues
⊢ [Value.integer target] = ?m.163

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceTreeParentChildReverse; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceTreeParentChildReverse.log
