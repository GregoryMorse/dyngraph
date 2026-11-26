Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[261/261] Compile LNF.Reducible.SourceUfItemOrder
LNF/Reducible/SourceUfItemOrder.lean:26:11: error: don't know how to synthesize implicit argument `b`
  @And.intro
    (replaceObject before.heap item
        (Object.attributes (fun current => if current = name then some value else fields current)
          (if fields name = none then order ++ [name] else order))
        item =
      some (Object.attributes ?m.90 order))
    (?m.90 "parent" ≠ none ∧ ?m.90 "rank" ≠ none) ?m.93 ⟨?m.96, ?m.97⟩
context:
before after : OwnedHeap
item : Nat
order : List String
name : String
value : Value
named : name = "parent" ∨ name = "rank"
fields : String → Option Value
typed : before.heap item = some (Object.attributes fields order)
parentPresent : fields "parent" ≠ none
rankPresent : fields "rank" ≠ none
run : ownedTreeAttributeAssign before item name value = some after
present : fields name ≠ none
⊢ Prop
LNF/Reducible/SourceUfItemOrder.lean:26:11: error: don't know how to synthesize implicit argument `a`
  @And.intro
    (replaceObject before.heap item
        (Object.attributes (fun current => if current = name then some value else fields current)
          (if fields name = none then order ++ [name] else order))
        item =
      some (Object.attributes ?m.90 order))
    (?m.90 "parent" ≠ none ∧ ?m.90 "rank" ≠ none) ?m.93 ⟨?m.96, ?m.97⟩
context:
before after : OwnedHeap
item : Nat
order : List String
name : String
value : Value
named : name = "parent" ∨ name = "rank"
fields : String → Option Value
typed : before.heap item = some (Object.attributes fields order)
parentPresent : fields "parent" ≠ none
rankPresent : fields "rank" ≠ none
run : ownedTreeAttributeAssign before item name value = some after
present : fields name ≠ none
⊢ Prop
LNF/Reducible/SourceUfItemOrder.lean:26:11: error: don't know how to synthesize implicit argument `b`
  @And.intro (?m.90 "parent" ≠ none) (?m.90 "rank" ≠ none) ?m.96 ?m.97
context:
before after : OwnedHeap
item : Nat
order : List String
name : String
value : Value
named : name = "parent" ∨ name = "rank"
fields : String → Option Value
typed : before.heap item = some (Object.attributes fields order)
parentPresent : fields "parent" ≠ none
rankPresent : fields "rank" ≠ none
run : ownedTreeAttributeAssign before item name value = some after
present : fields name ≠ none
⊢ Prop
LNF/Reducible/SourceUfItemOrder.lean:26:11: error: don't know how to synthesize implicit argument `a`
  @And.intro (?m.90 "parent" ≠ none) (?m.90 "rank" ≠ none) ?m.96 ?m.97
context:
before after : OwnedHeap
item : Nat
order : List String
name : String
value : Value
named : name = "parent" ∨ name = "rank"
fields : String → Option Value
typed : before.heap item = some (Object.attributes fields order)
parentPresent : fields "parent" ≠ none
rankPresent : fields "rank" ≠ none
run : ownedTreeAttributeAssign before item name value = some after
present : fields name ≠ none
⊢ Prop
LNF/Reducible/SourceUfItemOrder.lean:26:12: error: don't know how to synthesize placeholder for argument `w`
context:
before after : OwnedHeap
item : Nat
order : List String
name : String
value : Value
named : name = "parent" ∨ name = "rank"
fields : String → Option Value
typed : before.heap item = some (Object.attributes fields order)
parentPresent : fields "parent" ≠ none
rankPresent : fields "rank" ≠ none
run : ownedTreeAttributeAssign before item name value = some after
present : fields name ≠ none
⊢ String → Option Value

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfItemOrder; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfItemOrder.log
