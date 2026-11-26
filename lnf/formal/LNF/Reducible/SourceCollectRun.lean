module

public import LNF.CheckedWorklistRun
public import LNF.Reducible.SourceSeedScan
public import LNF.Reducible.IncomingScan

public section

/-! The whole source-shaped collector, with arbitrary physical seed,
pending-pop and incoming-list orders. One row records the actual partial
scan and enqueue attempts at each pop, including the final rejected pop.
The graph, lift and effective headers stay frozen throughout this query.
No wanted body, family, accepted outcome or cost certificate is an input.
Hash/container operation costs and the outer repair caller are separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourceScanRow (I : CollectInputs V) (incoming : V → List V)
    (remaining : List V) (node : V) : V × List V × List V :=
  let scan := incomingScan I (without remaining node) node (incoming node)
  (node, scan.1, scan.2.1)

@[expose] def sourceNextPending (I : CollectInputs V) (incoming : V → List V)
    (remaining : List V) (pending : V → Bool) (node key : V) : Bool :=
  (if key = node then false else pending key) ||
    decide (key ∈ (incomingScan I (without remaining node) node (incoming node)).2.1)

inductive SourceCollectLoopRun (I : CollectInputs V) (incoming : V → List V) :
    List V → (V → Bool) → List V → List (V × List V × List V) → Option (List V) → Prop where
  | stop {remaining : List V} {pending : V → Bool} :
      (∀ key, pending key = false) →
      SourceCollectLoopRun I incoming remaining pending [] [] (some [])
  | reject {remaining : List V} {pending : V → Bool} {node : V} :
      node ∈ remaining → pending node = true →
      (incomingScan I (without remaining node) node (incoming node)).2.2 = false →
      SourceCollectLoopRun I incoming remaining pending [node]
        [sourceScanRow I incoming remaining node] none
  | pop {remaining : List V} {pending : V → Bool} {node : V}
      {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)} :
      node ∈ remaining → pending node = true →
      (incomingScan I (without remaining node) node (incoming node)).2.2 = true →
      SourceCollectLoopRun I incoming (without remaining node)
        (sourceNextPending I incoming remaining pending node) pops rows result →
      SourceCollectLoopRun I incoming remaining pending (node :: pops)
        (sourceScanRow I incoming remaining node :: rows) (result.map (List.cons node))

inductive SourceCollectRun (I : CollectInputs V) (incoming : V → List V) (seeds : List V) :
    List V → List (V × List V × List V) → Option (List V) → Prop where
  | rejectSeed : (sourceSeedScan I seeds).2 = false → SourceCollectRun I incoming seeds [] [] none
  | start {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)} :
      (sourceSeedScan I seeds).2 = true →
      SourceCollectLoopRun I incoming I.vertices I.seeds pops rows result →
      SourceCollectRun I incoming seeds pops rows result

private theorem sourceScan_enqueued_unseen (I : CollectInputs V) (remaining : List V)
    (node : V) (sources : List V) (key : V)
    (included : key ∈ (incomingScan I remaining node sources).2.1) : key ∈ remaining := by
  induction sources with
  | nil => simp only [incomingScan, List.not_mem_nil] at included
  | cons source rest ih =>
    by_cases raw : rawCandidate I source node = true
    · by_cases allowed : I.allowed (I.lift source) = true
      · by_cases queued : enqueueAt I remaining (I.lift source) = true
        · simp only [incomingScan, ite_eq_left raw, ite_eq_left allowed, ite_eq_left queued] at included
          rcases List.mem_cons.mp included with same | later
          · subst key
            exact ((enqueueAt_iff I remaining (I.lift source)).mp queued).2.2
          · exact ih later
        · simp only [incomingScan, ite_eq_left raw, ite_eq_left allowed, ite_eq_right queued] at included
          exact ih included
      · simp only [incomingScan, ite_eq_left raw, ite_eq_right allowed, List.not_mem_nil] at included
    · simp only [incomingScan, ite_eq_right raw] at included
      exact ih included

theorem sourceNextPending_remaining (I : CollectInputs V) (incoming : V → List V)
    (remaining : List V) (pending : V → Bool) (node : V)
    (confined : ∀ key, pending key = true → key ∈ remaining) (key : V)
    (active : sourceNextPending I incoming remaining pending node key = true) : key ∈ without remaining node := by
  have alternatives : (if key = node then false else pending key) = true ∨
      key ∈ (incomingScan I (without remaining node) node (incoming node)).2.1 := by
    simpa only [sourceNextPending, Bool.or_eq_true, decide_eq_true_eq] using active
  rcases alternatives with prior | queued
  · by_cases same : key = node
    · simp only [ite_eq_left same, Bool.false_eq_true] at prior
    · have before : pending key = true := by simpa only [ite_eq_right same] using prior
      exact (mem_without remaining node key).mpr ⟨confined key before, same⟩
  · exact sourceScan_enqueued_unseen I (without remaining node) node (incoming node) key queued

theorem sourceCollectLoopRun_exists (I : CollectInputs V) (incoming : V → List V)
    (remaining : List V) (pending : V → Bool)
    (confined : ∀ key, pending key = true → key ∈ remaining) :
    ∃ pops rows result, SourceCollectLoopRun I incoming remaining pending pops rows result := by
  match picked : remaining.filter pending with
  | [] =>
    refine ⟨[], [], some [], SourceCollectLoopRun.stop ?_⟩
    intro key
    apply Bool.eq_false_iff.mpr
    intro active
    have included := List.mem_filter.mpr ⟨confined key active, active⟩
    rw [picked] at included
    exact List.not_mem_nil included
  | node :: rest =>
    have selected : node ∈ remaining.filter pending := by rw [picked]; exact List.mem_cons_self
    have chosen := List.mem_filter.mp selected
    by_cases passed : (incomingScan I (without remaining node) node (incoming node)).2.2 = true
    · obtain ⟨pops, rows, result, tail⟩ := sourceCollectLoopRun_exists I incoming (without remaining node)
        (sourceNextPending I incoming remaining pending node)
        (sourceNextPending_remaining I incoming remaining pending node confined)
      exact ⟨node :: pops, sourceScanRow I incoming remaining node :: rows, result.map (List.cons node),
        SourceCollectLoopRun.pop chosen.1 chosen.2 passed tail⟩
    · exact ⟨[node], [sourceScanRow I incoming remaining node], none,
        SourceCollectLoopRun.reject chosen.1 chosen.2 (Bool.eq_false_iff.mpr passed)⟩
termination_by remaining.length
decreasing_by
  apply without_length_lt
  exact (List.mem_filter.mp (by rw [picked]; exact List.mem_cons_self)).1

theorem sourceCollectRun_exists (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (seeds : List V) :
    ∃ pops rows result, SourceCollectRun I incoming seeds pops rows result := by
  by_cases passed : (sourceSeedScan I seeds).2 = true
  · obtain ⟨pops, rows, result, loop⟩ := sourceCollectLoopRun_exists I incoming I.vertices I.seeds
      (fun key _ => registered key)
    exact ⟨pops, rows, result, SourceCollectRun.start passed loop⟩
  · exact ⟨[], [], none, SourceCollectRun.rejectSeed (Bool.eq_false_iff.mpr passed)⟩

theorem sourceNextPending_agrees (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (remaining : List V) (pending : V → Bool) (node : V)
    (passed : (incomingScan I (without remaining node) node (incoming node)).2.2 = true)
    (key : V) (unseen : key ∈ without remaining node) :
    sourceNextPending I incoming remaining pending node key = addPredecessors (expand I) pending node key := by
  have different := ((mem_without remaining node key).mp unseen).2
  simpa only [sourceNextPending, ite_eq_right different] using
    incomingScan_pending I registered (without remaining node) node (incoming node)
      (representation node) passed pending key unseen

theorem sourceCollectLoopRun_checked (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {remaining : List V} {pending : V → Bool} {pops : List V}
    {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectLoopRun I incoming remaining pending pops rows result) :
    CheckedWorklistRun (expand I) (checkAt I) remaining pending pops result := by
  induction run with
  | stop empty => exact CheckedWorklistRun.stop (fun key _ => empty key)
  | @reject remaining pending node present active invalid =>
    apply CheckedWorklistRun.reject present active
    exact (incomingScan_checkAt I registered (without remaining node) node (incoming node)
      (representation node)).symm.trans invalid
  | @pop remaining pending node pops rows result present active passed _ ih =>
    apply CheckedWorklistRun.pop present active
      ((incomingScan_checkAt I registered (without remaining node) node (incoming node)
        (representation node)).symm.trans passed)
    apply checkedWorklistRun_pending_congr ih (addPredecessors (expand I) pending node)
    intro key unseen
    exact sourceNextPending_agrees I registered incoming representation remaining pending node passed key unseen

theorem sourceCollectLoopRun_rows {I : CollectInputs V} {incoming : V → List V}
    {remaining : List V} {pending : V → Bool} {pops : List V}
    {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectLoopRun I incoming remaining pending pops rows result) : rows.map Prod.fst = pops := by
  induction run with
  | stop _ => rfl
  | reject _ _ _ => rfl
  | pop _ _ _ _ ih => simpa only [List.map_cons, sourceScanRow] using congrArg (List.cons _) ih

theorem sourceCollectRun_single_pop (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {seeds pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun I incoming seeds pops rows result) :
    pops.Nodup ∧ pops ⊆ I.vertices ∧ pops.length ≤ I.vertices.length := by
  cases run with
  | rejectSeed _ => simp
  | start _ loop => exact checkedWorklistRun_single_pop (sourceCollectLoopRun_checked I registered incoming representation loop)

theorem sourceCollectRun_acceptance (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (seeds : List V) (seedRepresentation : ∀ key, key ∈ seeds ↔ I.seeds key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun I incoming seeds pops rows result) : result.isSome = (collectValidate I).isSome := by
  cases run with
  | rejectSeed invalid =>
    have failed := (sourceSeedScan_check I registered seeds seedRepresentation).symm.trans invalid
    simp only [collectValidate, ite_eq_right (Bool.eq_false_iff.mp failed)]
  | start passed loop =>
    have validated := (sourceSeedScan_check I registered seeds seedRepresentation).symm.trans passed
    simpa only [collectValidate, ite_eq_left validated] using
      checkedWorklistRun_acceptance registered (sourceCollectLoopRun_checked I registered incoming representation loop)

private theorem sourceCollectRun_admissible (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (seeds : List V) (seedRepresentation : ∀ key, key ∈ seeds ↔ I.seeds key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (passed : (sourceSeedScan I seeds).2 = true)
    (run : SourceCollectLoopRun I incoming I.vertices I.seeds pops rows result) :
    CheckedWorklistRun (admissibleExpand I) (checkAt I) I.vertices (admissibleSeeds I) pops result := by
  have validated := (sourceSeedScan_check I registered seeds seedRepresentation).symm.trans passed
  have checked := sourceCollectLoopRun_checked I registered incoming representation run
  have filtered := checkedWorklistRun_step_congr checked (admissibleExpand I) (checkAt_admissibleExpand I registered)
  rw [admissibleSeeds_eq_of_validation I registered validated]
  exact filtered

theorem sourceCollectRun_structural_subset (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (seeds : List V) (seedRepresentation : ∀ key, key ∈ seeds ↔ I.seeds key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun I incoming seeds pops rows result) : pops ⊆ structuralCollectBody I := by
  cases run with
  | rejectSeed _ => simp
  | start passed loop =>
    have filtered := sourceCollectRun_admissible I registered incoming representation seeds seedRepresentation passed loop
    intro key included
    apply (structuralCollectBody_exact I registered key).mpr
    have closure := checkedWorklistRun_sound registered filtered key included
    simpa only [admissiblePredClosure, admissibleSeeds_iff] using closure

theorem sourceCollectRun_success_structural_members (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (seeds : List V) (seedRepresentation : ∀ key, key ∈ seeds ↔ I.seeds key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun I incoming seeds pops rows result) (body : List V) (success : result = some body)
    (key : V) : key ∈ body ↔ key ∈ structuralCollectBody I := by
  cases run with
  | rejectSeed _ => contradiction
  | start passed loop =>
    have filtered := sourceCollectRun_admissible I registered incoming representation seeds seedRepresentation passed loop
    rw [structuralCollectBody_exact I registered key]
    have exactBody := checkedWorklistRun_success_exact_registered registered filtered body success key
    simpa only [admissiblePredClosure, admissibleSeeds_iff] using exactBody

theorem sourceCollectRun_structural_weight (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (seeds : List V) (seedRepresentation : ∀ key, key ∈ seeds ↔ I.seeds key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun I incoming seeds pops rows result) (weight : V → Nat) :
    vertexWeightSum weight pops ≤ vertexWeightSum weight (structuralCollectBody I) :=
  vertexWeightSum_le_of_nodup_subset weight (sourceCollectRun_single_pop I registered incoming representation run).1
    (sourceCollectRun_structural_subset I registered incoming representation seeds seedRepresentation run)

@[expose] def sourceScannedSlots (rows : List (V × List V × List V)) : Nat :=
  vertexWeightSum (fun row => row.2.1.length) rows

@[expose] def sourceEnqueueAttempts (rows : List (V × List V × List V)) : Nat :=
  vertexWeightSum (fun row => row.2.2.length) rows

theorem sourceCollectLoopRun_scanned_degree (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (unique : ∀ node, (incoming node).Nodup)
    (sound : ∀ node source, source ∈ incoming node → I.edge source node = true)
    {remaining : List V} {pending : V → Bool} {pops : List V}
    {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectLoopRun I incoming remaining pending pops rows result) :
    sourceScannedSlots rows ≤ vertexWeightSum (incomingDegree I) pops := by
  induction run with
  | stop _ => exact Nat.le_refl 0
  | @reject remaining pending node _ _ _ =>
    simpa only [sourceScannedSlots, vertexWeightSum_cons, vertexWeightSum_nil, sourceScanRow, Nat.add_zero] using
      incomingScan_scans_le_degree I registered (without remaining node) node (incoming node) (unique node) (sound node)
  | @pop remaining pending node pops rows result _ _ _ _ ih =>
    change (incomingScan I (without remaining node) node (incoming node)).1.length + sourceScannedSlots rows ≤
      incomingDegree I node + vertexWeightSum (incomingDegree I) pops
    exact Nat.add_le_add
      (incomingScan_scans_le_degree I registered (without remaining node) node (incoming node) (unique node) (sound node)) ih

theorem sourceCollectLoopRun_enqueue_scanned {I : CollectInputs V} {incoming : V → List V}
    {remaining : List V} {pending : V → Bool} {pops : List V}
    {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectLoopRun I incoming remaining pending pops rows result) :
    sourceEnqueueAttempts rows ≤ sourceScannedSlots rows := by
  induction run with
  | stop _ => exact Nat.le_refl 0
  | @reject remaining pending node _ _ _ =>
    simpa only [sourceEnqueueAttempts, sourceScannedSlots, vertexWeightSum_cons, vertexWeightSum_nil,
      sourceScanRow, Nat.add_zero] using incomingScan_queue_length I (without remaining node) node (incoming node)
  | @pop remaining pending node pops rows result _ _ _ _ ih =>
    change (incomingScan I (without remaining node) node (incoming node)).2.1.length + sourceEnqueueAttempts rows ≤
      (incomingScan I (without remaining node) node (incoming node)).1.length + sourceScannedSlots rows
    exact Nat.add_le_add (incomingScan_queue_length I (without remaining node) node (incoming node)) ih

theorem sourceCollectRun_scanned_structural (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup)
    (seeds : List V) (seedRepresentation : ∀ key, key ∈ seeds ↔ I.seeds key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun I incoming seeds pops rows result) :
    sourceScannedSlots rows ≤ vertexWeightSum (incomingDegree I) (structuralCollectBody I) := by
  have bodyBound := sourceCollectRun_structural_weight I registered incoming representation seeds seedRepresentation run (incomingDegree I)
  cases run with
  | rejectSeed _ => exact Nat.zero_le _
  | start _ loop =>
    exact Nat.le_trans (sourceCollectLoopRun_scanned_degree I registered incoming unique
      (fun node source included => (representation node source).mp included) loop) bodyBound

theorem sourceCollectRun_enqueue_structural (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup)
    (seeds : List V) (seedRepresentation : ∀ key, key ∈ seeds ↔ I.seeds key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun I incoming seeds pops rows result) :
    sourceEnqueueAttempts rows ≤ vertexWeightSum (incomingDegree I) (structuralCollectBody I) := by
  have scanned := sourceCollectRun_scanned_structural I registered incoming representation unique seeds seedRepresentation run
  cases run with
  | rejectSeed _ => exact Nat.zero_le _
  | start _ loop => exact Nat.le_trans (sourceCollectLoopRun_enqueue_scanned loop) scanned

theorem sourceCollectRun_combined_scans (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup)
    (seeds : List V) (seedRepresentation : ∀ key, key ∈ seeds ↔ I.seeds key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun I incoming seeds pops rows result) :
    sourceScannedSlots rows + sourceEnqueueAttempts rows ≤
      2 * vertexWeightSum (incomingDegree I) (structuralCollectBody I) := by
  have scanned := sourceCollectRun_scanned_structural I registered incoming representation unique seeds seedRepresentation run
  have enqueued := sourceCollectRun_enqueue_structural I registered incoming representation unique seeds seedRepresentation run
  omega

theorem sourceCollectRun_write_heads (I : CollectInputs V) (registered : ∀ key, key ∈ I.vertices)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (seeds : List V) (seedRepresentation : ∀ key, key ∈ seeds ↔ I.seeds key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun I incoming seeds pops rows result) (body : List V) (success : result = some body)
    (overlay : Overlay V) :
    (writeBody overlay I.head body).heads = (writeBody overlay I.head (structuralCollectBody I)).heads := by
  funext key
  have members := sourceCollectRun_success_structural_members I registered incoming representation seeds seedRepresentation run body success key
  by_cases included : key ∈ body
  · simp only [writeBody, ite_eq_left included, ite_eq_left (members.mp included)]
  · have outside : key ∉ structuralCollectBody I := fun member => included (members.mpr member)
    simp only [writeBody, ite_eq_right included, ite_eq_right outside]

end LNF.Reducible
