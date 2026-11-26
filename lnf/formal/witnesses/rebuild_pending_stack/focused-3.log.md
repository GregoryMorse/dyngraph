Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[439/439] Compile LNF.Reducible.SourceRebuildPendingStack
LNF/Reducible/SourceRebuildPendingStack.lean:93:51: error: Type mismatch: After simplification, term
  nodeRead
 has type
  (match
      replaceObject before.heap stack (Object.array (List.map (fun entry => Value.reference entry.fst) rest).reverse)
        row.fst with
    | some (Object.dictionary entries iterationOrder) => entries 0
    | some (Object.array entries) => entries[0]?
    | x => none) =
    some (Value.integer node)
but is expected to have type
  row.snd.fst = node
LNF/Reducible/SourceRebuildPendingStack.lean:95:32: error: Type mismatch: After simplification, term
  preRead
 has type
  (match
      replaceObject before.heap stack (Object.array (List.map (fun entry => Value.reference entry.fst) rest).reverse)
        row.fst with
    | some (Object.dictionary entries iterationOrder) => entries 1
    | some (Object.array entries) => entries[1]?
    | x => none) =
    some pre
but is expected to have type
  row.snd.snd = pre
LNF/Reducible/SourceRebuildPendingStack.lean:118:6: error: Type mismatch: After simplification, term
  decomposition
 has type
  rows = rest.reverse ++ [row]
but is expected to have type
  rows = rest.reverse ++ [(row.fst, node, pre)]

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildPendingStack; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildPendingStack.log
