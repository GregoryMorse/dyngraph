Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[535/535] Compile LNF.Reducible.SourceUfSweepForestItems
LNF/Reducible/SourceUfSweepForestItems.lean:49:22: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
tree children intervals reverse graph pred parents types self forest : Nat
accepted : Bool
storage : MaintainedBackendStorage before tree children intervals reverse graph
registry : GraphCellRegistry before pred
prefixed✝ : OwnedHeap
indices✝ : List Int
prefixRun : SourceUfSweepSeedDsuPrefixRun pred parents types self forest before prefixed✝
keys✝ : sourceOfflineDictKeys prefixed✝.heap reverse = some indices✝
outer : SourceUfSweepOuterRun self pred tree intervals reverse parents types indices✝.reverse prefixed✝ after accepted
left✝⁷ : MaintainedBackendStorage prefixed✝ tree children intervals reverse graph
left✝⁶ : GraphCellRegistry prefixed✝ pred
left✝⁵ : readAttribute prefixed✝.heap (Value.reference self) "djs_forest" = some (Value.reference forest)
predEntries : Int → Option Value
keys parentOrder typeOrder : List Int
entries : Int → Option Value
order : List Int
left✝⁴ : before.heap pred = some (Object.dictionary predEntries keys)
left✝³ : prefixed✝.heap pred = some (Object.dictionary predEntries keys)
left✝² :
  prefixed✝.heap parents =
    some (Object.dictionary (fun key => if key = 0 ∨ key ∈ keys then some (Value.integer 0) else none) parentOrder)
left✝¹ :
  prefixed✝.heap types =
    some (Object.dictionary (fun key => if key = 0 ∨ key ∈ keys then some (Value.integer 0) else none) typeOrder)
typed : prefixed✝.heap forest = some (Object.dictionary entries order)
left✝ : ∀ (key : Int), entries key = none ↔ ¬key ∈ keys
valid :
  ∀ (key : Int) (value : Value),
    entries key = some value → ∃ item, value = Value.reference item ∧ UfInitialItemReads prefixed✝.heap key item
distinct : forest ≠ parents ∧ forest ≠ types
key : Int
item : Nat
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfSweepForestItems; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfSweepForestItems.log
