Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[1/1] Compile LNF.Reducible.SourceUfRejectionWitness
LNF/Reducible/SourceUfRejectionWitness.lean:46:66: error: unexpected token '('; expected '}'
LNF/Reducible/SourceUfRejectionWitness.lean:53:69: error: unexpected token '('; expected '}'
LNF/Reducible/SourceUfRejectionWitness.lean:196:45: error: unexpected identifier; expected '}'
LNF/Reducible/SourceUfRejectionWitness.lean:219:8: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.error` could not be determined

Hint: Using one of these would be unambiguous:
  [apply] `Except.error`
  [apply] `EST.Out.error`
  [apply] `EStateM.Result.error`
  [apply] `Lean.Macro.Exception.error`
  [apply] `Std.Internal.Parsec.ParseResult.error`
  [apply] `Std.Http.Protocol.H1.Machine.error`
  [apply] `Std.Tactic.BVDecide.LRAT.Internal.PropagateResult.error`
LNF/Reducible/SourceUfRejectionWitness.lean:226:52: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.ok` could not be determined

Hint: Using one of these would be unambiguous:
  [apply] `Except.ok`
  [apply] `EST.Out.ok`
  [apply] `EStateM.Result.ok`
  [apply] `Std.Http.Response.ok`
  [apply] `Std.Http.Status.ok`
LNF/Reducible/SourceUfRejectionWitness.lean:228:6: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.error` could not be determined

Hint: Using one of these would be unambiguous:
  [apply] `Except.error`
  [apply] `EST.Out.error`
  [apply] `EStateM.Result.error`
  [apply] `Lean.Macro.Exception.error`
  [apply] `Std.Internal.Parsec.ParseResult.error`
  [apply] `Std.Http.Protocol.H1.Machine.error`
  [apply] `Std.Tactic.BVDecide.LRAT.Internal.PropagateResult.error`
LNF/Reducible/SourceUfRejectionWitness.lean:294:75: error: unexpected identifier; expected '}'
LNF/Reducible/SourceUfRejectionWitness.lean:302:3: error: unexpected token 'prefix'; expected identifier
LNF/Reducible/SourceUfRejectionWitness.lean:309:9: error: unexpected token 'prefix'; expected identifier or term
LNF/Reducible/SourceUfRejectionWitness.lean:309:6: error: don't know how to synthesize placeholder
context:
⊢ Type
LNF/Reducible/SourceUfRejectionWitness.lean:309:16: error: unexpected identifier; expected ':'
LNF/Reducible/SourceUfRejectionWitness.lean:312:44: error(lean.unknownIdentifier): Unknown identifier `«prefix».map`
LNF/Reducible/SourceUfRejectionWitness.lean:315:64: error: Tactic `decide` failed to reduce
  @decide (prefixParent2 = some (some 4)) (prefixParent2.instDecidableEq (some (some 4)))
to `true` or `false`.

After unfolding the instance `Option.instDecidableEq`, reduction got stuck at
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

After unfolding the instance `Option.instDecidableEq`, reduction got stuck at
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

After unfolding the instance `Option.instDecidableEq`, reduction got stuck at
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
LNF/Reducible/SourceUfRejectionWitness.lean:318:66: error(lean.unknownIdentifier): Unknown identifier `«prefix».map`
LNF/Reducible/SourceUfRejectionWitness.lean:319:68: error(lean.unknownIdentifier): Unknown identifier `«prefix».map`
LNF/Reducible/SourceUfRejectionWitness.lean:320:64: error(lean.unknownIdentifier): Unknown identifier `«prefix».map`
LNF/Reducible/SourceUfRejectionWitness.lean:330:31: error: unexpected token 'prefix'; expected term
LNF/Reducible/SourceUfRejectionWitness.lean:330:7: error: Missing cases:
LNF/Reducible/SourceUfRejectionWitness.lean:328:60: error: unsolved goals
h : RollbackClaim
⊢ False
LNF/Reducible/SourceUfRejectionWitness.lean:330:38: error: unexpected token '='; expected ':'

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 24, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 52, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRejectionWitness; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRejectionWitness.log
