module

public import LNF.Reducible.SourceCollectProgram
public import LNF.Reducible.SourceOverlayFrame

public section

/-! Literal collector events refine the SAME source pop/partial-scan run.
The visited-body frame is initialized from the registry and preserved on
each actual pop. Successful writes may enumerate the physical body in any
legal order. Rejected runs perform no overlay writes or record append. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

def sourceCollectPopEvents (node : V) : List (SourceCollectEvent V) :=
  [.worklistLen, .comparison, .worklistPop node, .bodyAdd node, .predRead node]

inductive SourceCollectLoopPrimitiveRun (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V) :
    List V → (V → Bool) → List V → List V → List (V × List V × List V) → Option (List V) →
      List (SourceCollectEvent V) → Prop where
  | stop {remaining visited : List V} {pending : V → Bool} :
      (∀ key, pending key = false) →
      SourceCollectLoopPrimitiveRun I headers overlay proper head incoming remaining pending visited
        [] [] (some []) [.worklistLen, .comparison]
  | reject {remaining visited : List V} {pending : V → Bool} {node : V} :
      node ∈ remaining → pending node = true →
      (sourceCollectIncomingProgram I headers overlay proper head node (node :: visited) (incoming node)).1.2.2 = false →
      SourceCollectLoopPrimitiveRun I headers overlay proper head incoming remaining pending visited
        [node] [sourceScanRow (repairCollection I headers overlay proper head) incoming remaining node] none
        (sourceCollectPopEvents node ++
          (sourceCollectIncomingProgram I headers overlay proper head node (node :: visited) (incoming node)).2)
  | pop {remaining visited : List V} {pending : V → Bool} {node : V}
      {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
      {events : List (SourceCollectEvent V)} :
      node ∈ remaining → pending node = true →
      (sourceCollectIncomingProgram I headers overlay proper head node (node :: visited) (incoming node)).1.2.2 = true →
      SourceCollectLoopPrimitiveRun I headers overlay proper head incoming (without remaining node)
        (sourceNextPending (repairCollection I headers overlay proper head) incoming remaining pending node)
        (node :: visited) pops rows result events →
      SourceCollectLoopPrimitiveRun I headers overlay proper head incoming remaining pending visited
        (node :: pops) (sourceScanRow (repairCollection I headers overlay proper head) incoming remaining node :: rows)
        (result.map (List.cons node))
        (sourceCollectPopEvents node ++
          (sourceCollectIncomingProgram I headers overlay proper head node (node :: visited) (incoming node)).2 ++ events)

theorem sourceCollectLoopPrimitiveRun_source (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {remaining visited pops : List V} {pending : V → Bool} {rows : List (V × List V × List V)}
    {result : Option (List V)} {events : List (SourceCollectEvent V)}
    (run : SourceCollectLoopPrimitiveRun I headers overlay proper head incoming remaining pending visited pops rows result events)
    (frame : SourceVisitedFrame remaining visited) :
    SourceCollectLoopRun (repairCollection I headers overlay proper head) incoming remaining pending pops rows result := by
  induction run with
  | stop empty => exact SourceCollectLoopRun.stop empty
  | @reject remaining visited pending node present active invalid =>
    have same := sourceCollectIncomingProgram_value I headers overlay proper head node
      (without remaining node) (node :: visited) (sourceVisitedFrame_pop remaining visited node frame)
      (incoming node) (fun source included => (representation node source).mp included)
    rw [same] at invalid
    exact SourceCollectLoopRun.reject present active invalid
  | @pop remaining visited pending node pops rows result events present active passed tail ih =>
    have next := sourceVisitedFrame_pop remaining visited node frame
    have same := sourceCollectIncomingProgram_value I headers overlay proper head node
      (without remaining node) (node :: visited) next (incoming node)
      (fun source included => (representation node source).mp included)
    rw [same] at passed
    exact SourceCollectLoopRun.pop present active passed (ih next)

theorem sourceCollectLoopPrimitiveRun_exists (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {remaining pops : List V} {pending : V → Bool} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectLoopRun (repairCollection I headers overlay proper head) incoming remaining pending pops rows result)
    (visited : List V) (frame : SourceVisitedFrame remaining visited) :
    ∃ events, SourceCollectLoopPrimitiveRun I headers overlay proper head incoming remaining pending visited pops rows result events := by
  induction run generalizing visited with
  | stop empty => exact ⟨_, SourceCollectLoopPrimitiveRun.stop empty⟩
  | @reject remaining pending node present active invalid =>
    have same := sourceCollectIncomingProgram_value I headers overlay proper head node
      (without remaining node) (node :: visited) (sourceVisitedFrame_pop remaining visited node frame)
      (incoming node) (fun source included => (representation node source).mp included)
    exact ⟨_, SourceCollectLoopPrimitiveRun.reject present active (by rw [same]; exact invalid)⟩
  | @pop remaining pending node pops rows result present active passed tail ih =>
    have next := sourceVisitedFrame_pop remaining visited node frame
    obtain ⟨events, literal⟩ := ih (node :: visited) next
    have same := sourceCollectIncomingProgram_value I headers overlay proper head node
      (without remaining node) (node :: visited) next (incoming node)
      (fun source included => (representation node source).mp included)
    exact ⟨_, SourceCollectLoopPrimitiveRun.pop present active (by rw [same]; exact passed) literal⟩

theorem sourceCollectLoopPrimitiveRun_work (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {remaining visited pops : List V} {pending : V → Bool} {rows : List (V × List V × List V)}
    {result : Option (List V)} {events : List (SourceCollectEvent V)}
    (run : SourceCollectLoopPrimitiveRun I headers overlay proper head incoming remaining pending visited pops rows result events)
    (frame : SourceVisitedFrame remaining visited) :
    events.length ≤ 2 + 6 * pops.length +
      (44 + 25 * jungleDepth I.jungle I.vertices) * sourceScannedSlots rows := by
  induction run with
  | stop => simp [sourceScannedSlots, vertexWeightSum]
  | @reject remaining visited pending node present active invalid =>
    have same := sourceCollectIncomingProgram_value I headers overlay proper head node
      (without remaining node) (node :: visited) (sourceVisitedFrame_pop remaining visited node frame)
      (incoming node) (fun source included => (representation node source).mp included)
    have scan := sourceCollectIncomingProgram_work I registered headers overlay proper head node
      (node :: visited) (incoming node)
    rw [same] at scan
    simp only [sourceCollectPopEvents, List.length_append, List.length_cons, List.length_nil,
      sourceScannedSlots, sourceScanRow, vertexWeightSum_cons, vertexWeightSum_nil, Nat.add_zero]
    omega
  | @pop remaining visited pending node pops rows result events present active passed tail ih =>
    have next := sourceVisitedFrame_pop remaining visited node frame
    have same := sourceCollectIncomingProgram_value I headers overlay proper head node
      (without remaining node) (node :: visited) next (incoming node)
      (fun source included => (representation node source).mp included)
    have scan := sourceCollectIncomingProgram_work I registered headers overlay proper head node
      (node :: visited) (incoming node)
    rw [same] at scan
    have after := ih next
    simp only [sourceScannedSlots] at after
    simp only [sourceCollectPopEvents, List.length_append, List.length_cons, List.length_nil,
      sourceScannedSlots, sourceScanRow, vertexWeightSum_cons, Nat.mul_add, Nat.mul_one]
    omega

def sourceCollectInitEvents (seeds : List V) : List (SourceCollectEvent V) :=
  [.createBody, .copySeeds] ++ seeds.map .copySeed

def sourceCollectCommitProgram : List V → List (SourceCollectEvent V)
  | [] => [.bodyStop, .makeRecord, .recordAppend, .returnBody]
  | node :: rest => [.bodySlot node, .writeOverlay node] ++ sourceCollectCommitProgram rest

def sourceCollectWriteHeads (head : V) : List V → (V → Option (Option V)) → (V → Option (Option V))
  | [], heads => heads
  | node :: rest, heads => sourceCollectWriteHeads head rest
      (fun key => if key = node then some (some head) else heads key)

theorem sourceCollectWriteHeads_value (head : V) (body : List V) (heads : V → Option (Option V)) (key : V) :
    sourceCollectWriteHeads head body heads key = if key ∈ body then some (some head) else heads key := by
  induction body generalizing heads with
  | nil => simp [sourceCollectWriteHeads]
  | cons node rest ih =>
    rw [sourceCollectWriteHeads, ih]
    by_cases included : key ∈ rest <;> by_cases same : key = node <;> simp [included, same]

theorem sourceCollectCommitProgram_heads (overlay : Overlay V) (head : V) (body order : List V)
    (enumeration : order.Perm body) :
    sourceCollectWriteHeads head order overlay.heads = (writeBody overlay head body).heads := by
  funext key
  simp only [sourceCollectWriteHeads_value, enumeration.mem_iff, writeBody]

/-- Literal sequential dictionary writes followed by the actual record
append; the physical set may enumerate its body in any legal order. -/
def sourceCollectCommitOverlay (overlay : Overlay V) (head : V) (order : List V) : Overlay V where
  heads := sourceCollectWriteHeads head order overlay.heads
  records := overlay.records ++ [(some head, order)]

theorem sourceCollectCommitOverlay_value (overlay : Overlay V) (head : V) (order : List V) :
    sourceCollectCommitOverlay overlay head order = writeBody overlay head order := by
  unfold sourceCollectCommitOverlay
  rw [sourceCollectCommitProgram_heads overlay head order order (List.Perm.refl order)]
  rfl

theorem sourceCollectCommitOverlay_equivalent (overlay : Overlay V) (head : V) (body order : List V)
    (enumeration : order.Perm body) :
    SourceOverlayEquivalent (sourceCollectCommitOverlay overlay head order) (writeBody overlay head body) := by
  rw [sourceCollectCommitOverlay_value]
  exact sourceOverlayEquivalent_write (sourceOverlayEquivalent_refl overlay) head order body enumeration

omit [DecidableEq V] in
theorem sourceCollectCommitProgram_work (body : List V) :
    (sourceCollectCommitProgram body).length = 2 * body.length + 4 := by
  induction body with
  | nil => rfl
  | cons node rest ih => simp [sourceCollectCommitProgram, ih]; omega

/-- Literal source calls, including construction, mutation and commit.
A successful body may use ANY physical set-enumeration order. -/
inductive SourceCollectPrimitiveRun (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    (incoming : V → List V) (seeds : List V)
    (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true) :
    List V → List (V × List V × List V) → Option (List V) → List (SourceCollectEvent V) → Prop where
  | rejectSeed : (sourceCollectSeedProgram I headers overlay proper head seeds).1 = false →
      SourceCollectPrimitiveRun I headers overlay proper head incoming seeds seedRepresentation [] [] none
        ([.collapseCall] ++ (sourceCollectSeedProgram I headers overlay proper head seeds).2)
  | rejectLoop {pops : List V} {rows : List (V × List V × List V)} {events : List (SourceCollectEvent V)} :
      (sourceCollectSeedProgram I headers overlay proper head seeds).1 = true →
      SourceCollectLoopPrimitiveRun I headers overlay proper head incoming I.vertices
        (repairCollection I headers overlay proper head).seeds [] pops rows none events →
      SourceCollectPrimitiveRun I headers overlay proper head incoming seeds seedRepresentation pops rows none
        ([.collapseCall] ++ (sourceCollectSeedProgram I headers overlay proper head seeds).2 ++
          sourceCollectInitEvents seeds ++ events)
  | acceptLoop {pops body : List V} {rows : List (V × List V × List V)} {events : List (SourceCollectEvent V)}
      (order : List V) :
      (sourceCollectSeedProgram I headers overlay proper head seeds).1 = true →
      SourceCollectLoopPrimitiveRun I headers overlay proper head incoming I.vertices
        (repairCollection I headers overlay proper head).seeds [] pops rows (some body) events →
      order.Perm body →
      SourceCollectPrimitiveRun I headers overlay proper head incoming seeds seedRepresentation pops rows (some body)
        ([.collapseCall] ++ (sourceCollectSeedProgram I headers overlay proper head seeds).2 ++
          sourceCollectInitEvents seeds ++ events ++ sourceCollectCommitProgram order)

theorem sourceCollectPrimitiveRun_source (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (seeds : List V)
    (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    {events : List (SourceCollectEvent V)}
    (run : SourceCollectPrimitiveRun I headers overlay proper head incoming seeds seedRepresentation pops rows result events) :
    SourceCollectRun (repairCollection I headers overlay proper head) incoming seeds pops rows result := by
  cases run with
  | rejectSeed invalid =>
    exact SourceCollectRun.rejectSeed ((sourceCollectSeedProgram_value I headers overlay proper head seeds).symm.trans invalid)
  | rejectLoop passed loop =>
    exact SourceCollectRun.start ((sourceCollectSeedProgram_value I headers overlay proper head seeds).symm.trans passed)
      (sourceCollectLoopPrimitiveRun_source I headers overlay proper head incoming representation loop
        (sourceVisitedFrame_initial I registered))
  | acceptLoop order passed loop enumeration =>
    exact SourceCollectRun.start ((sourceCollectSeedProgram_value I headers overlay proper head seeds).symm.trans passed)
      (sourceCollectLoopPrimitiveRun_source I headers overlay proper head incoming representation loop
        (sourceVisitedFrame_initial I registered))

theorem sourceCollectPrimitiveRun_exists (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (seeds : List V)
    (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun (repairCollection I headers overlay proper head) incoming seeds pops rows result) :
    ∃ events, SourceCollectPrimitiveRun I headers overlay proper head incoming seeds seedRepresentation pops rows result events := by
  cases run with
  | rejectSeed invalid =>
    exact ⟨_, SourceCollectPrimitiveRun.rejectSeed
      ((sourceCollectSeedProgram_value I headers overlay proper head seeds).trans invalid)⟩
  | start passed loop =>
    obtain ⟨events, literal⟩ := sourceCollectLoopPrimitiveRun_exists I headers overlay proper head incoming
      representation loop [] (sourceVisitedFrame_initial I registered)
    have validated := (sourceCollectSeedProgram_value I headers overlay proper head seeds).trans passed
    cases result with
    | none => exact ⟨_, SourceCollectPrimitiveRun.rejectLoop validated literal⟩
    | some body => exact ⟨_, SourceCollectPrimitiveRun.acceptLoop body validated literal (List.Perm.refl body)⟩

theorem sourceCollectPrimitiveRun_work (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (seeds : List V)
    (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    {events : List (SourceCollectEvent V)}
    (run : SourceCollectPrimitiveRun I headers overlay proper head incoming seeds seedRepresentation pops rows result events) :
    events.length ≤ 10 + 16 * (sourceSeedScan (repairCollection I headers overlay proper head) seeds).1.length +
      8 * pops.length + (44 + 25 * jungleDepth I.jungle I.vertices) * sourceScannedSlots rows := by
  have seed := sourceCollectSeedProgram_work I headers overlay proper head seeds
  cases run with
  | rejectSeed invalid =>
    simp only [List.length_append, List.length_cons, List.length_nil, sourceScannedSlots,
      vertexWeightSum_nil, Nat.mul_zero, Nat.add_zero]
    omega
  | @rejectLoop pops rows events passed loop =>
    have work := sourceCollectLoopPrimitiveRun_work I registered headers overlay proper head incoming representation loop
      (sourceVisitedFrame_initial I registered)
    have scanned := sourceSeedScan_success_scanned (repairCollection I headers overlay proper head) seeds
      ((sourceCollectSeedProgram_value I headers overlay proper head seeds).symm.trans passed)
    rw [scanned] at seed ⊢
    simp only [List.length_append, List.length_cons, List.length_nil, sourceCollectInitEvents, List.length_map]
    omega
  | @acceptLoop pops body rows events order passed loop enumeration =>
    have work := sourceCollectLoopPrimitiveRun_work I registered headers overlay proper head incoming representation loop
      (sourceVisitedFrame_initial I registered)
    have scanned := sourceSeedScan_success_scanned (repairCollection I headers overlay proper head) seeds
      ((sourceCollectSeedProgram_value I headers overlay proper head seeds).symm.trans passed)
    have source : SourceCollectRun (repairCollection I headers overlay proper head) incoming seeds pops rows (some body) :=
      SourceCollectRun.start ((sourceCollectSeedProgram_value I headers overlay proper head seeds).symm.trans passed)
        (sourceCollectLoopPrimitiveRun_source I headers overlay proper head incoming representation loop
          (sourceVisitedFrame_initial I registered))
    have shape := (sourceCollectRun_success_shape _ registered incoming representation source body rfl).1
    have length : order.length = pops.length := enumeration.length_eq.trans (congrArg List.length shape.symm)
    rw [scanned] at seed ⊢
    simp only [List.length_append, List.length_cons, List.length_nil, sourceCollectInitEvents,
      List.length_map, sourceCollectCommitProgram_work, length]
    omega

theorem sourceCollectPrimitiveRun_envelope_work (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ key, key ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup) (seeds : List V) (seedUnique : seeds.Nodup)
    (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    {events : List (SourceCollectEvent V)}
    (run : SourceCollectPrimitiveRun I headers overlay proper head incoming seeds seedRepresentation pops rows result events) :
    events.length ≤ 10 + 16 * inDegree I head + (52 + 25 * jungleDepth I.jungle I.vertices) *
      vertexWeightSum (inDegree I) (repairStructuralBody I headers overlay proper head) := by
  have source := sourceCollectPrimitiveRun_source I registered headers overlay proper head incoming representation seeds seedRepresentation run
  have work := sourceCollectPrimitiveRun_work I registered headers overlay proper head incoming representation seeds seedRepresentation run
  have seed := sourceRepairRun_seed_scanned I headers overlay proper head seeds seedUnique seedRepresentation
  have pops := sourceRepairRun_pop_degree I valid registered headers overlay proper head incoming representation seeds seedRepresentation source
  have scans := sourceRepairRun_scanned_degree I registered headers overlay proper head incoming representation unique seeds seedRepresentation source
  have scaled := Nat.mul_le_mul_left (44 + 25 * jungleDepth I.jungle I.vertices) scans
  simp only [Nat.add_mul] at work scaled ⊢
  omega

end LNF.Reducible
