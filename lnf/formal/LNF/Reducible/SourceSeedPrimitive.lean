module

public import LNF.Reducible.SourceHeaderProgram
import LNF.Reducible.SourceSeedProgramTrace

public section

/-! Expand the SAME literal seed-program events into shipped helper
operations, preserving both conditional lift calls and phase filters.
The generated primitive list counts API/scalar/helper events. Hash probes,
resizing and machine runtime are not assigned unit cost by this model. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive SourceSeedPrimitiveEvent (V : Type u) where
  | header : SourceHeaderEvent V → SourceSeedPrimitiveEvent V
  | seed : SourceSeedEvent V → SourceSeedPrimitiveEvent V

@[expose] def sourceLiteralQueryWork (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head source : V) : Nat :=
  (sourceHeaderProgram I.jungle headers overlay
    (properEffective_strict I.jungle headers overlay proper) source head).2.length

@[expose] def sourceExpandSeedEvent (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V) :
    SourceSeedEvent V → List (SourceSeedPrimitiveEvent V)
  | .effRead key => (sourceEffTrace headers overlay key).map .header
  | .liftCall source => (sourceHeaderProgram I.jungle headers overlay
      (properEffective_strict I.jungle headers overlay proper) source head).2.map .header
  | .ancestorTest key => (sourceAncestorProgram I.jungle (some head) key).2.map .header
  | .backTest source => (sourceBackProgram I source head).2.map .header
  | event => [.seed event]

def sourceSeedPrimitiveWeight (units : V → Nat) : SourceSeedEvent V → Nat
  | .effRead _ => 4
  | .liftCall source => units source
  | .ancestorTest _ => 12
  | .backTest _ => 16
  | _ => 1

def sourceSeedPrimitiveWork (units : V → Nat) (events : List (SourceSeedEvent V)) : Nat :=
  vertexWeightSum (sourceSeedPrimitiveWeight units) events

@[expose] def sourceSeedPrimitiveProgram (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (sources order : List V) (excludeHead : Bool) :
    List V × List (SourceSeedPrimitiveEvent V) :=
  let program := sourceSeedProgram I headers overlay proper head sources order excludeHead
  (program.1, program.2.flatMap (sourceExpandSeedEvent I headers overlay proper head))

theorem sourceExpandSeedEvent_work (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    (event : SourceSeedEvent V) :
    (sourceExpandSeedEvent I headers overlay proper head event).length ≤
      sourceSeedPrimitiveWeight (sourceLiteralQueryWork I headers overlay proper head) event := by
  cases event with
  | effRead key => simp [sourceExpandSeedEvent, sourceSeedPrimitiveWeight, sourceEffTrace_operations]
  | liftCall source => simp [sourceExpandSeedEvent, sourceSeedPrimitiveWeight, sourceLiteralQueryWork]
  | ancestorTest key =>
    simpa only [sourceExpandSeedEvent, sourceSeedPrimitiveWeight, List.length_map] using
      sourceAncestorProgram_operations I.jungle (some head) key
  | backTest source =>
    simpa only [sourceExpandSeedEvent, sourceSeedPrimitiveWeight, List.length_map] using
      sourceBackProgram_operations I source head
  | _ => simp [sourceExpandSeedEvent, sourceSeedPrimitiveWeight]

theorem sourceExpandSeedEvents_work (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    (events : List (SourceSeedEvent V)) :
    (events.flatMap (sourceExpandSeedEvent I headers overlay proper head)).length ≤
      sourceSeedPrimitiveWork (sourceLiteralQueryWork I headers overlay proper head) events := by
  induction events with
  | nil => simp [sourceSeedPrimitiveWork, vertexWeightSum]
  | cons event rest ih =>
    have work := sourceExpandSeedEvent_work I headers overlay proper head event
    simp only [List.flatMap_cons, List.length_append, sourceSeedPrimitiveWork, vertexWeightSum_cons] at *
    omega

theorem sourceSeedFirstSlot_primitive_work (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head source : V) (units : V → Nat) :
    sourceSeedPrimitiveWork units (sourceSeedFirstSlot I headers overlay proper head source).2 ≤
      36 + 2 * units source := by
  by_cases same : source = head
  · simp only [sourceSeedFirstSlot, ite_eq_left same, sourceSeedPrimitiveWork,
      vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedPrimitiveWeight]
    omega
  · by_cases back : staticBack I source head = true
    · by_cases unheaded : effectiveHeaders headers overlay.heads source = none
      · simp only [sourceSeedFirstSlot, ite_eq_right same, ite_eq_left back, ite_eq_left unheaded,
          sourceSeedPrimitiveWork, vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedPrimitiveWeight]
        omega
      · by_cases ancestor : intervalAncestor I.jungle head (repairQuery I headers overlay proper head source)
        · simp only [sourceSeedFirstSlot, ite_eq_right same, ite_eq_left back, ite_eq_right unheaded,
            ite_eq_left ancestor, sourceSeedPrimitiveWork, vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedPrimitiveWeight]
          omega
        · simp only [sourceSeedFirstSlot, ite_eq_right same, ite_eq_left back, ite_eq_right unheaded,
            ite_eq_right ancestor, sourceSeedPrimitiveWork, vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedPrimitiveWeight]
          omega
    · simp only [sourceSeedFirstSlot, ite_eq_right same, ite_eq_right back,
        sourceSeedPrimitiveWork, vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedPrimitiveWeight]
      omega

theorem sourceSeedFirstPass_primitive_work (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (sources keys : List V) (units : V → Nat) :
    sourceSeedPrimitiveWork units (sourceSeedFirstPass I headers overlay proper head sources keys).2 ≤
      1 + 36 * sources.length + 2 * vertexWeightSum units sources := by
  induction sources generalizing keys with
  | nil => simp [sourceSeedFirstPass, sourceSeedPrimitiveWork, vertexWeightSum, sourceSeedPrimitiveWeight]
  | cons source rest ih =>
    let next := match (sourceSeedFirstSlot I headers overlay proper head source).1 with
      | none => keys | some key => sourceSeedSetInsert key keys
    have slot := sourceSeedFirstSlot_primitive_work I headers overlay proper head source units
    have tail := ih next
    calc
      _ = sourceSeedPrimitiveWork units (sourceSeedFirstSlot I headers overlay proper head source).2 +
          sourceSeedPrimitiveWork units (sourceSeedFirstPass I headers overlay proper head rest next).2 := by
        simp only [sourceSeedFirstPass, sourceSeedPrimitiveWork, vertexWeightSum_append, next]
        rfl
      _ ≤ (36 + 2 * units source) +
          (1 + 36 * rest.length + 2 * vertexWeightSum units rest) := Nat.add_le_add slot tail
      _ = _ := by simp only [List.length_cons, vertexWeightSum_cons]; omega

theorem sourceSeedSecondSlot_primitive_work (headers : V → Option V) (overlay : Overlay V)
    (head : V) (excludeHead : Bool) (key : V) (units : V → Nat) :
    sourceSeedPrimitiveWork units (sourceSeedSecondSlot headers overlay head excludeHead key).2 ≤ 8 := by
  by_cases member : effectiveHeaders headers overlay.heads key = some head
  · simp only [sourceSeedSecondSlot, ite_eq_left member, sourceSeedPrimitiveWork,
      vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedPrimitiveWeight]
    omega
  · simp only [sourceSeedSecondSlot, ite_eq_right member]
    cases excludeHead with
    | false => simp [sourceSeedPrimitiveWork, vertexWeightSum, sourceSeedPrimitiveWeight]
    | true =>
      by_cases same : key = head
      · simp only [ite_true, ite_eq_left same,
          sourceSeedPrimitiveWork, vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedPrimitiveWeight]
        omega
      · simp only [ite_true, ite_eq_right same,
          sourceSeedPrimitiveWork, vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedPrimitiveWeight]
        omega

theorem sourceSeedSecondPass_primitive_work (headers : V → Option V) (overlay : Overlay V)
    (head : V) (excludeHead : Bool) (keys : List V) (units : V → Nat) :
    sourceSeedPrimitiveWork units (sourceSeedSecondPass headers overlay head excludeHead keys).2 ≤
      1 + 8 * keys.length := by
  induction keys with
  | nil => simp [sourceSeedSecondPass, sourceSeedPrimitiveWork, vertexWeightSum, sourceSeedPrimitiveWeight]
  | cons key rest ih =>
    have slot := sourceSeedSecondSlot_primitive_work headers overlay head excludeHead key units
    simp only [sourceSeedSecondPass, sourceSeedPrimitiveWork, vertexWeightSum_append]
    simp only [sourceSeedPrimitiveWork] at slot ih
    simp only [List.length_cons]
    omega

theorem sourceSeedProgram_primitive_work (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (sources order : List V) (excludeHead : Bool)
    (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head sources []).1)
    (units : V → Nat) :
    sourceSeedPrimitiveWork units (sourceSeedProgram I headers overlay proper head sources order excludeHead).2 ≤
      5 + 44 * sources.length + 2 * vertexWeightSum units sources := by
  have first := sourceSeedFirstPass_primitive_work I headers overlay proper head sources [] units
  have second := sourceSeedSecondPass_primitive_work headers overlay head excludeHead order units
  have count := sourceSeedFirstPass_length I headers overlay proper head sources []
  have lengths := enumeration.length_eq
  simp only [List.length_nil, Nat.zero_add] at count
  simp only [sourceSeedProgram, sourceSeedPrimitiveWork, vertexWeightSum_append,
    vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedPrimitiveWeight]
  simp only [sourceSeedPrimitiveWork] at first second
  omega


omit [DecidableEq V] in
theorem sourceLiteralQueryWork_sum (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    {sources : List V} {steps : List Nat}
    (walks : SourceSeedWalks I headers overlay proper head sources steps) :
    vertexWeightSum (sourceLiteralQueryWork I headers overlay proper head) sources ≤
      25 * vertexWeightSum (fun count => count + 1) steps := by
  induction walks with
  | nil => simp [vertexWeightSum]
  | @cons source rest count tail run _ ih =>
    have work := sourceHeaderProgram_operations I headers overlay proper source head
    rw [sourceQueryInspections_walk I headers overlay proper head source run] at work
    change sourceLiteralQueryWork I headers overlay proper head source ≤ _ at work
    simp only [vertexWeightSum_cons, Nat.mul_add]
    omega

theorem sourceSeedPrimitiveProgram_walk_work (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (sources order : List V) (excludeHead : Bool)
    (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head sources []).1)
    {steps : List Nat} (walks : SourceSeedWalks I headers overlay proper head sources steps) :
    (sourceSeedPrimitiveProgram I headers overlay proper head sources order excludeHead).2.length ≤
      5 + 44 * sources.length + 50 * vertexWeightSum (fun count => count + 1) steps := by
  have expanded := sourceExpandSeedEvents_work I headers overlay proper head
    (sourceSeedProgram I headers overlay proper head sources order excludeHead).2
  have work := sourceSeedProgram_primitive_work I headers overlay proper head sources order excludeHead enumeration
    (sourceLiteralQueryWork I headers overlay proper head)
  have climbs := sourceLiteralQueryWork_sum I headers overlay proper head walks
  change _ ≤ _ at expanded
  change ((sourceSeedProgram I headers overlay proper head sources order excludeHead).2.flatMap
    (sourceExpandSeedEvent I headers overlay proper head)).length ≤ _
  omega

theorem sourceSeedPrimitiveProgram_degree_work (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (unique : (incoming head).Nodup) (order : List V)
    (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1)
    (excludeHead : Bool) {steps : List Nat}
    (walks : SourceSeedWalks I headers overlay proper head (incoming head) steps) :
    (sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order excludeHead).2.length ≤
      5 + 44 * inDegree I head + 50 * inDegree I head * jungleDepth I.jungle I.vertices := by
  have work := sourceSeedPrimitiveProgram_walk_work I headers overlay proper head (incoming head) order excludeHead enumeration walks
  have slots := sourceRepairIncoming_length_le_degree I registered head incoming unique representation
  have climbs := sourceSeedWalks_bound I registered headers overlay proper head walks
  have larger := Nat.mul_le_mul_right (jungleDepth I.jungle I.vertices) slots
  have scaled := Nat.mul_le_mul_left 50 (Nat.le_trans climbs larger)
  simp only [Nat.mul_assoc] at scaled ⊢
  omega

theorem sourceSeedPrimitiveProgram_permutation (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (order : List V)
    (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1)
    (excludeHead : Bool) :
    (sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order excludeHead).1.Perm
      (sourceRepairSeedBuild I headers overlay proper head (incoming head)) :=
  sourceSeedProgram_permutation I registered headers overlay proper head incoming representation order enumeration excludeHead

end LNF.Reducible
