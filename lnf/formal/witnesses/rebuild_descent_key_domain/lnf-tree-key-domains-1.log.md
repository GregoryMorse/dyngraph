Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[437/437] Compile LNF.Reducible.SourceTreeKeyDomains
LNF/Reducible/SourceTreeKeyDomains.lean:22:90: error(lean.unknownIdentifier): Unknown identifier `ne_self`
LNF/Reducible/SourceTreeKeyDomains.lean:22:4: error: unsolved goals
case pos
children : Int → Option (List Value)
node root : Int
rootValues : List Value
rootData : children root = some rootValues
key : Int
atRoot : ¬key = root
atNode : key = node
⊢ (if node = root then some (rootValues ++ [Value.integer node]) else some []) = none ↔
    node ≠ node ∧ children node = none
LNF/Reducible/SourceTreeKeyDomains.lean:23:4: error: unsolved goals
case neg
children : Int → Option (List Value)
node root : Int
rootValues : List Value
rootData : children root = some rootValues
key : Int
atRoot : ¬key = root
atNode : ¬key = node
⊢ children key = none ↔ key ≠ node ∧ children key = none
LNF/Reducible/SourceTreeKeyDomains.lean:22:37: warning: This simp argument is unused:
  atRoot

Hint: Omit it from the simp argument list.
  [apply] simp only [snapshotListDataSet, ite_false, atNode, ite_true, Option.some_ne_none, ne_self, false_and]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceTreeKeyDomains.lean:22:44: warning: This simp argument is unused:
  ite_false

Hint: Omit it from the simp argument list.
  [apply] simp only [snapshotListDataSet, atRoot, atNode, ite_true, Option.some_ne_none, ne_self, false_and]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceTreeKeyDomains.lean:22:70: warning: This simp argument is unused:
  Option.some_ne_none

Hint: Omit it from the simp argument list.
  [apply] simp only [snapshotListDataSet, atRoot, ite_false, atNode, ite_true, ne_self, false_and]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceTreeKeyDomains.lean:22:98: warning: This simp argument is unused:
  false_and

Hint: Omit it from the simp argument list.
  [apply] simp only [snapshotListDataSet, atRoot, ite_false, atNode, ite_true, Option.some_ne_none, ne_self]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceTreeKeyDomains.lean:23:61: warning: This simp argument is unused:
  true_and

Hint: Omit it from the simp argument list.
  [apply] simp only [snapshotListDataSet, atRoot, atNode, ite_false]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceTreeKeyDomains.lean:33:4: error: unsolved goals
case pos
children : Int → Option (List Value)
root source target : Int
rootValues sourceValues : List Value
rootData : children root = some rootValues
sourceData : children source = some sourceValues
key : Int
virtual : ¬source = root
atSource : key = source
⊢ some (sourceValues ++ [Value.integer target]) = none ↔ some sourceValues = none
LNF/Reducible/SourceTreeKeyDomains.lean:35:6: error: unsolved goals
case pos
children : Int → Option (List Value)
root source target : Int
rootValues sourceValues : List Value
rootData : children root = some rootValues
sourceData : children source = some sourceValues
key : Int
virtual : ¬source = root
atSource : ¬key = source
atRoot : key = root
⊢ (if root = source then some (sourceValues ++ [Value.integer target])
      else some (rootValues.erase (Value.integer target))) =
      none ↔
    some rootValues = none
LNF/Reducible/SourceTreeKeyDomains.lean:35:81: warning: This simp argument is unused:
  atSource

Hint: Omit it from the simp argument list.
  [apply] simp only [snapshotAddEdgeChildren, virtual, ite_false, snapshotListDataSet, atRoot, ite_true, rootData]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceTreeKeyDomains.lean:45:4: error: unsolved goals
case pos
parents : Int → Option Value
root source target : Int
unparented : parents target = some (Value.integer root)
key : Int
virtual : ¬source = root
atTarget : key = target
⊢ some (Value.integer source) = none ↔ some (Value.integer root) = none

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceTreeKeyDomains; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceTreeKeyDomains.log
