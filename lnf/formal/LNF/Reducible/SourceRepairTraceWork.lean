module

public import LNF.Reducible.SourceRepairTrace

public section

/-! Primitive counts of the SAME source repair run, including rejection.
These counts cover seed validation, pops, partial incoming slots and enqueue
attempts. Header walks, physical hash/container operations, seed construction
and the other rehang phases still need their separate cost refinements. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourceRepairSeedWork (rows : List (Option V × List V × List V × List (V × List V × List V))) : Nat :=
  vertexWeightSum (fun row => row.2.1.length) rows

@[expose] def sourceRepairHeadWork (I : CollapseInputs V)
    (rows : List (Option V × List V × List V × List (V × List V × List V))) : Nat :=
  vertexWeightSum (fun row => match row.1 with | none => 0 | some head => inDegree I head) rows

@[expose] def sourceRepairBodyWork (rows : List (Option V × List V × List V × List (V × List V × List V))) : Nat :=
  vertexWeightSum (fun row => row.2.2.1.length + sourceScannedSlots row.2.2.2 + sourceEnqueueAttempts row.2.2.2) rows

theorem sourceRepairTraceRun_head_work (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)}
    (run : SourceRepairTraceRun I registered headers incoming representation candidates overlay proper rows envelopes result) :
    sourceRepairHeadWork I rows = vertexWeightSum (inDegree I) (realRecordHeads envelopes) := by
  induction run with
  | done => rfl
  | @seedless head rest overlay proper rows envelopes result empty tail ih =>
    exact congrArg (Nat.add (inDegree I head)) ih
  | rejected => rfl
  | @collected head rest overlay proper seeds pops body scans rows envelopes result seeded unique seedRepresentation run tail ih =>
    exact congrArg (Nat.add (inDegree I head)) ih

theorem sourceRepairTraceRun_seed_work (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)}
    (run : SourceRepairTraceRun I registered headers incoming representation candidates overlay proper rows envelopes result) :
    sourceRepairSeedWork rows ≤ sourceRepairHeadWork I rows := by
  induction run with
  | done => exact Nat.le_refl 0
  | @seedless head rest overlay proper rows envelopes result empty tail ih =>
    simp only [sourceRepairSeedWork, sourceRepairHeadWork, vertexWeightSum_cons, List.length_nil] at *
    omega
  | @rejected head rest overlay proper seeds pops scans seeded unique seedRepresentation run =>
    have bound := sourceRepairRun_seed_scanned I headers overlay proper head seeds unique seedRepresentation
    simpa only [sourceRepairSeedWork, sourceRepairHeadWork, vertexWeightSum_cons, vertexWeightSum_nil, Nat.add_zero] using bound
  | @collected head rest overlay proper seeds pops body scans rows envelopes result seeded unique seedRepresentation run tail ih =>
    have bound := sourceRepairRun_seed_scanned I headers overlay proper head seeds unique seedRepresentation
    simp only [sourceRepairSeedWork, sourceRepairHeadWork, vertexWeightSum_cons] at *
    omega

theorem sourceRepairTraceRun_body_work (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ key, key ∈ I.vertices) (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup)
    {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)}
    (run : SourceRepairTraceRun I registered headers incoming representation candidates overlay proper rows envelopes result) :
    sourceRepairBodyWork rows ≤ 3 * closureRecordWork (inDegree I) envelopes := by
  induction run with
  | done => exact Nat.le_refl 0
  | @seedless head rest overlay proper rows envelopes result empty tail ih =>
    simpa only [sourceRepairBodyWork, closureRecordWork, sourceScannedSlots, sourceEnqueueAttempts,
      vertexWeightSum_cons, vertexWeightSum_nil, List.length_nil, Nat.zero_add] using ih
  | @rejected head rest overlay proper seeds pops scans seeded seedUnique seedRepresentation run =>
    have bound := sourceRepairRun_body_operations I valid registered headers overlay proper head incoming representation unique seeds seedRepresentation run
    simpa only [sourceRepairBodyWork, closureRecordWork, vertexWeightSum_cons, vertexWeightSum_nil, Nat.add_zero] using bound
  | @collected head rest overlay proper seeds pops body scans rows envelopes result seeded seedUnique seedRepresentation run tail ih =>
    have bound := sourceRepairRun_body_operations I valid registered headers overlay proper head incoming representation unique seeds seedRepresentation run
    simp only [sourceRepairBodyWork, closureRecordWork, vertexWeightSum_cons] at *
    omega

theorem sourceRepairTraceRun_reference_work (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ key, key ∈ I.vertices) (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup)
    {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)}
    (run : SourceRepairTraceRun I registered headers incoming representation candidates overlay proper rows envelopes result) :
    sourceRepairSeedWork rows + sourceRepairBodyWork rows ≤
      vertexWeightSum (inDegree I) (realRecordHeads (repairStructuralTrace I registered headers candidates overlay proper).1) +
      3 * closureRecordWork (inDegree I) (repairStructuralTrace I registered headers candidates overlay proper).1 := by
  have seed := sourceRepairTraceRun_seed_work I registered headers incoming representation run
  have body := sourceRepairTraceRun_body_work I valid registered headers incoming representation unique run
  rw [sourceRepairTraceRun_head_work I registered headers incoming representation run,
    (sourceRepairTraceRun_same_initial I registered headers incoming representation run).2] at seed
  rw [(sourceRepairTraceRun_same_initial I registered headers incoming representation run).2] at body
  exact Nat.add_le_add seed body

end LNF.Reducible
