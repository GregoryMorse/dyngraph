Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[1/1] Compile LNF.Reducible.SourceUfRejectionWitness
LNF/Reducible/SourceUfRejectionWitness.lean:47:56: error: unexpected identifier; expected '}'
LNF/Reducible/SourceUfRejectionWitness.lean:54:53: error: unexpected identifier; expected '}'
LNF/Reducible/SourceUfRejectionWitness.lean:196:45: error: unexpected identifier; expected '}'
LNF/Reducible/SourceUfRejectionWitness.lean:315:64: error: Tactic `decide` failed to reduce
  @decide (prefixParent2 = some (some 4)) (prefixParent2.instDecidableEq (some (some 4)))
to `true` or `false`.

After unfolding the instances `instDecidableEqBool`, `instDecidableEqNat`, `Bool.decEq`, `Nat.decEq`, and `Option.instDecidableEq`, reduction got stuck at
  match prefixParent2 with
  | none =>
    match some (some 4) with
    | none => isTrue ⋯
    | some val => isFalse ⋯
  | some a =>
    match some (some 4) with
    | none => isFalse ⋯
    | some b =>
      match (fun a b => a.instDecidableEq b) a b with
      | { decide := true, reflects_decide := h } => isTrue ⋯
      | { decide := false, reflects_decide := n } => isFalse ⋯
LNF/Reducible/SourceUfRejectionWitness.lean:316:66: error: Tactic `decide` failed to reduce
  @decide (resultParent2 = some (some 1)) (resultParent2.instDecidableEq (some (some 1)))
to `true` or `false`.

After unfolding the instances `instDecidableEqBool`, `instDecidableEqNat`, `Bool.decEq`, `Nat.decEq`, and `Option.instDecidableEq`, reduction got stuck at
  match resultParent2 with
  | none =>
    match some (some 1) with
    | none => isTrue ⋯
    | some val => isFalse ⋯
  | some a =>
    match some (some 1) with
    | none => isFalse ⋯
    | some b =>
      match (fun a b => a.instDecidableEq b) a b with
      | { decide := true, reflects_decide := h } => isTrue ⋯
      | { decide := false, reflects_decide := n } => isFalse ⋯
LNF/Reducible/SourceUfRejectionWitness.lean:317:69: error: Tactic `decide` failed to reduce
  @decide (Option.map Prod.fst replay = some false) ((Option.map Prod.fst replay).instDecidableEq (some false))
to `true` or `false`.

After unfolding the instances `instDecidableEqBool`, `instDecidableEqNat`, `Bool.decEq`, `Nat.decEq`, and `Option.instDecidableEq`, reduction got stuck at
  match Option.map Prod.fst replay with
  | none =>
    match some false with
    | none => isTrue ⋯
    | some val => isFalse ⋯
  | some a =>
    match some false with
    | none => isFalse ⋯
    | some b =>
      match instDecidableEqBool a b with
      | { decide := true, reflects_decide := h } => isTrue ⋯
      | { decide := false, reflects_decide := n } => isFalse ⋯
LNF/Reducible/SourceUfRejectionWitness.lean:318:103: error: Tactic `decide` failed to reduce
  @decide (Option.map (fun r => r.snd.graph) replay = Option.map State.graph acceptedPrefix)
    ((Option.map (fun r => r.snd.graph) replay).instDecidableEq (Option.map State.graph acceptedPrefix))
to `true` or `false`.

After unfolding the instances `instDecidableEqBool`, `instDecidableEqNat`, `Bool.decEq`, `Nat.decEq`, and `Option.instDecidableEq`, reduction got stuck at
  match Option.map (fun r => r.snd.graph) replay with
  | none =>
    match Option.map State.graph acceptedPrefix with
    | none => isTrue ⋯
    | some val => isFalse ⋯
  | some a =>
    match Option.map State.graph acceptedPrefix with
    | none => isFalse ⋯
    | some b =>
      match (fun a b => instDecidableEqList a b) a b with
      | { decide := true, reflects_decide := h } => isTrue ⋯
      | { decide := false, reflects_decide := n } => isFalse ⋯
LNF/Reducible/SourceUfRejectionWitness.lean:319:118: error: Tactic `decide` failed to reduce
  @decide (Option.map (fun r => r.snd.d.intervals) replay ≠ Option.map (fun s => s.d.intervals) acceptedPrefix)
    instDecidableNot
to `true` or `false`.

After unfolding the instances `instDecidableEqBool`, `instDecidableEqNat`, `instDecidableNot`, `Bool.decEq`, `Nat.decEq`, and `Option.instDecidableEq`, reduction got stuck at
  match Option.map (fun r => r.snd.d.intervals) replay with
  | none =>
    match Option.map (fun s => s.d.intervals) acceptedPrefix with
    | none => isTrue ⋯
    | some val => isFalse ⋯
  | some a =>
    match Option.map (fun s => s.d.intervals) acceptedPrefix with
    | none => isFalse ⋯
    | some b =>
      match (fun a b => instDecidableEqList a b) a b with
      | { decide := true, reflects_decide := h } => isTrue ⋯
      | { decide := false, reflects_decide := n } => isFalse ⋯
LNF/Reducible/SourceUfRejectionWitness.lean:320:112: error: Tactic `decide` failed to reduce
  @decide (Option.map (fun r => r.snd.d.reverse) replay ≠ Option.map (fun s => s.d.reverse) acceptedPrefix)
    instDecidableNot
to `true` or `false`.

After unfolding the instances `instDecidableEqBool`, `instDecidableEqNat`, `instDecidableNot`, `Bool.decEq`, `Nat.decEq`, and `Option.instDecidableEq`, reduction got stuck at
  match Option.map (fun r => r.snd.d.reverse) replay with
  | none =>
    match Option.map (fun s => s.d.reverse) acceptedPrefix with
    | none => isTrue ⋯
    | some val => isFalse ⋯
  | some a =>
    match Option.map (fun s => s.d.reverse) acceptedPrefix with
    | none => isFalse ⋯
    | some b =>
      match (fun a b => instDecidableEqList a b) a b with
      | { decide := true, reflects_decide := h } => isTrue ⋯
      | { decide := false, reflects_decide := n } => isFalse ⋯
LNF/Reducible/SourceUfRejectionWitness.lean:336:4: error: Tactic `decide` failed to reduce
  @decide
    (acceptedPrefix = some beforeWitness ∧
      replay = some (false, afterWitness) ∧
        insert beforeWitness 3 5 = some (false, afterWitness) ∧
          parent beforeWitness.d 2 = some 4 ∧ parent afterWitness.d 2 = some 1)
    instDecidableAnd
to `true` or `false`.

After unfolding the instances `instDecidableAnd`, `instDecidableEqBool`, `instDecidableEqNat`, `Bool.decEq`, `Nat.decEq`, and `Option.instDecidableEq`, reduction got stuck at
  match acceptedPrefix with
  | none =>
    match some beforeWitness with
    | none => isTrue ⋯
    | some val => isFalse ⋯
  | some a =>
    match some beforeWitness with
    | none => isFalse ⋯
    | some b =>
      match instDecidableEqState a b with
      | { decide := true, reflects_decide := h } => isTrue ⋯
      | { decide := false, reflects_decide := n } => isFalse ⋯

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 24, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 52, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRejectionWitness; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRejectionWitness.log
