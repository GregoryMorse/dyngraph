module

public import LNF.Reducible.SourceAffectedProgram
import LNF.Reducible.SourceRepairProgram

public section

/-! Literal frozen-OLD-header clearing, CURRENT ancestor tests, conditional
writes and NONE record appends. The two source passes keep the dictionary
root key and the short-circuit moved/overlay guards. Physical hashing and
allocation costs remain separate from generated API/scalar/helper events. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourceClearGuard (new : Jungle V) (affected : List V) (node : V) :
    Option V → Bool × List (SourcePreparationEvent V)
  | none => (false, [.zeroTest])
  | some header =>
    if header ∈ affected then (true, [.zeroTest, .affectedContains header])
    else
      let ancestor := sourceAncestorProgram new (some header) node
      (!ancestor.1, [.zeroTest, .affectedContains header] ++ ancestor.2.map .header ++ [.negate])

theorem sourceClearGuard_value (new : Jungle V) (affected : List V) (node header : V) :
    (sourceClearGuard new affected node (some header)).1 = decide (ClearSkip new affected node header) := by
  by_cases included : header ∈ affected
  · simp [sourceClearGuard, included, ClearSkip]
  · simp [sourceClearGuard, included, sourcePreparationAncestor_value, ClearSkip]

theorem sourceClearGuard_work (new : Jungle V) (affected : List V) (node : V) (current : Option V) :
    (sourceClearGuard new affected node current).2.length ≤ 15 := by
  cases current with
  | none => simp [sourceClearGuard]
  | some header =>
    have ancestor := sourceAncestorProgram_operations new (some header) node
    by_cases included : header ∈ affected
    · simp [sourceClearGuard, included]
    · simp only [sourceClearGuard, ite_eq_right included, List.length_append, List.length_map,
        List.length_cons, List.length_nil]
      omega

@[expose] def sourceClearClimbProgram (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected : List V) (node : V) (current : Option V) :
    Option V × List (SourcePreparationEvent V) :=
  match current with
  | none => (none, (sourceClearGuard new affected node none).2)
  | some header =>
    let guard := sourceClearGuard new affected node (some header)
    if guard.1 then
      match next : headers header with
      | none => (none, guard.2 ++ [.readHeader header, .assignHeader, .zeroTest])
      | some parent =>
        let tail := sourceClearClimbProgram old new headers strict affected node (some parent)
        (tail.1, guard.2 ++ [.readHeader header, .assignHeader] ++ tail.2)
    else (some header, guard.2)
termination_by match current with | none => 0 | some header => old.pre (some header)
decreasing_by exact strict header parent next

theorem sourceClearClimbProgram_value (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected : List V) (node : V) (current : Option V) :
    (sourceClearClimbProgram old new headers strict affected node current).1 =
      clearClimb old new headers strict affected node current := by
  cases current with
  | none => rw [sourceClearClimbProgram, clearClimb]
  | some header =>
    rw [sourceClearClimbProgram, clearClimb]
    simp only [sourceClearGuard_value, decide_eq_true_eq]
    by_cases skip : ClearSkip new affected node header
    · simp only [ite_eq_left skip]
      cases next : headers header with
      | none => simp only [next]
      | some parent =>
        simp only [next]
        exact sourceClearClimbProgram_value old new headers strict affected node (some parent)
    · simp only [ite_eq_right skip]
termination_by match current with | none => 0 | some header => old.pre (some header)
decreasing_by exact strict header parent next

theorem sourceClearClimbProgram_run_work (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected : List V) (node : V) (current : Option V) :
    ∃ skipped, ClearRun new headers affected node current
        (sourceClearClimbProgram old new headers strict affected node current).1 skipped ∧
      (sourceClearClimbProgram old new headers strict affected node current).2.length ≤ 17 * (skipped.length + 1) := by
  cases current with
  | none =>
    rw [sourceClearClimbProgram]
    exact ⟨[], ClearRun.empty, by simp [sourceClearGuard]⟩
  | some header =>
    have guard := sourceClearGuard_work new affected node (some header)
    rw [sourceClearClimbProgram]
    simp only [sourceClearGuard_value, decide_eq_true_eq]
    by_cases skip : ClearSkip new affected node header
    · simp only [ite_eq_left skip]
      cases next : headers header with
      | none =>
        simp only [next]
        refine ⟨[header], ClearRun.drop skip (by rw [next]; exact ClearRun.empty), ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      | some parent =>
        simp only [next]
        obtain ⟨skipped, run, work⟩ := sourceClearClimbProgram_run_work old new headers strict affected node (some parent)
        refine ⟨header :: skipped, ClearRun.drop skip (by rw [next]; exact run), ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
    · simp only [ite_eq_right skip]
      exact ⟨[], ClearRun.keep skip, by simp only [List.length_nil]; omega⟩
termination_by match current with | none => 0 | some header => old.pre (some header)
decreasing_by exact strict header parent next

@[expose] def sourceClearLiftProgram (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected : List V) (node : V) (overlay : Overlay V) :
    Overlay V × List (SourcePreparationEvent V) :=
  let walk := sourceClearClimbProgram old new headers strict affected node (headers node)
  let before := [.liftCall node, .getHeader node, .assignHeader, .assignHeader] ++ walk.2 ++ [.comparison]
  if walk.1 = headers node then (overlay, before ++ [.liftReturn])
  else (⟨fun key => if key = node then some walk.1 else overlay.heads key,
      overlay.records ++ [(none, [node])]⟩,
    before ++ [.writeLift node, .createSingleton, .singletonInsert node, .makeNoneRecord, .recordAppend, .liftReturn])

theorem sourceClearLiftProgram_value (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected : List V) (node : V) (overlay : Overlay V) :
    (sourceClearLiftProgram old new headers strict affected node overlay).1 =
      writeLift old new headers strict affected overlay node := by
  by_cases same : clearClimb old new headers strict affected node (headers node) = headers node
  · simp only [sourceClearLiftProgram, sourceClearClimbProgram_value, writeLift, clearLift, ite_eq_left same]
    exact (ite_eq_left same).symm
  · simp only [sourceClearLiftProgram, sourceClearClimbProgram_value, writeLift, clearLift, ite_eq_right same]
    exact (ite_eq_right same).symm

theorem sourceClearLiftProgram_work (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    (affected : List V) (node : V) (overlay : Overlay V) :
    (sourceClearLiftProgram old new headers strict affected node overlay).2.length ≤ 28 * parentDepth old (some node) := by
  obtain ⟨skipped, run, work⟩ := sourceClearClimbProgram_run_work old new headers strict affected node (headers node)
  have budget := clearRun_from_source_old_inspections_bound old headers links run
  have positive : 1 ≤ skipped.length + 1 := by omega
  have scaled := Nat.mul_le_mul_left 28 budget
  simp only [sourceClearLiftProgram]
  by_cases same : (sourceClearClimbProgram old new headers strict affected node (headers node)).1 = headers node
  · simp only [ite_eq_left same, List.length_append, List.length_cons, List.length_nil]
    omega
  · simp only [ite_eq_right same, List.length_append, List.length_cons, List.length_nil]
    omega

@[expose] def sourceClearMovedPass (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected : List V) :
    List V → Overlay V → Overlay V × List (SourcePreparationEvent V)
  | [], overlay => (overlay, [.movedStop])
  | node :: rest, overlay =>
    let slot := sourceClearLiftProgram old new headers strict affected node overlay
    let tail := sourceClearMovedPass old new headers strict affected rest slot.1
    (tail.1, [.movedSlot node] ++ slot.2 ++ tail.2)

theorem sourceClearMovedPass_value (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected selected : List V) (overlay : Overlay V) :
    (sourceClearMovedPass old new headers strict affected selected overlay).1 =
      clearPass old new headers strict affected selected overlay := by
  induction selected generalizing overlay with
  | nil => rfl
  | cons node rest ih =>
    simp only [sourceClearMovedPass, sourceClearLiftProgram_value, clearPass, ih]

theorem sourceClearMovedPass_work (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    (affected selected : List V) (overlay : Overlay V) :
    (sourceClearMovedPass old new headers strict affected selected overlay).2.length ≤
      1 + selected.length + 28 * vertexWeightSum (fun node => parentDepth old (some node)) selected := by
  induction selected generalizing overlay with
  | nil => simp [sourceClearMovedPass, vertexWeightSum]
  | cons node rest ih =>
    have slot := sourceClearLiftProgram_work old new headers strict links affected node overlay
    have tail := ih (sourceClearLiftProgram old new headers strict affected node overlay).1
    simp only [sourceClearMovedPass, List.length_append, List.length_cons, List.length_nil,
      vertexWeightSum_cons, Nat.mul_add]
    omega

/-- Remove the virtual root and moved keys in source order. -/
@[expose] def sourceClearSweepKeys (moved : List V) (keys : List (Option V)) : List V :=
  keys.filterMap (fun key => match key with | none => none | some node => if node ∈ moved then none else some node)

@[expose] def sourceClearSweep (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected moved : List V) :
    List (Option V) → Overlay V → Overlay V × List (SourcePreparationEvent V)
  | [], overlay => (overlay, [.dictionaryStop])
  | none :: rest, overlay =>
    let tail := sourceClearSweep old new headers strict affected moved rest overlay
    (tail.1, [.dictionarySlot none, .zeroTest, .continueSlot] ++ tail.2)
  | some node :: rest, overlay =>
    if node ∈ moved then
      let tail := sourceClearSweep old new headers strict affected moved rest overlay
      (tail.1, [.dictionarySlot (some node), .zeroTest, .movedContains node, .continueSlot] ++ tail.2)
    else if overlay.heads node ≠ none then
      let tail := sourceClearSweep old new headers strict affected moved rest overlay
      (tail.1, [.dictionarySlot (some node), .zeroTest, .movedContains node, .overlayContains node, .continueSlot] ++ tail.2)
    else
      let slot := sourceClearLiftProgram old new headers strict affected node overlay
      let tail := sourceClearSweep old new headers strict affected moved rest slot.1
      (tail.1, [.dictionarySlot (some node), .zeroTest, .movedContains node, .overlayContains node] ++ slot.2 ++ tail.2)

/-- Freshness is a temporary representation frame for the remaining
physical dictionary keys. The full preparation derives it from its writes. -/
@[expose] def SourceClearSweepFresh (moved : List V) (keys : List (Option V)) (overlay : Overlay V) : Prop :=
  ∀ node, some node ∈ keys → node ∉ moved → overlay.heads node = none

omit [DecidableEq V] in
theorem sourceClearSweepFresh_tail (moved : List V) (key : Option V) (keys : List (Option V)) (overlay : Overlay V)
    (fresh : SourceClearSweepFresh moved (key :: keys) overlay) : SourceClearSweepFresh moved keys overlay := by
  intro node present outside
  exact fresh node (List.mem_cons_of_mem key present) outside

theorem sourceClearSweepFresh_write (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected moved : List V) (node : V) (keys : List (Option V)) (overlay : Overlay V)
    (unique : (some node :: keys).Nodup) (fresh : SourceClearSweepFresh moved (some node :: keys) overlay) :
    SourceClearSweepFresh moved keys (writeLift old new headers strict affected overlay node) := by
  intro other present outside
  have different : other ≠ node := by
    intro equal
    subst other
    exact (List.nodup_cons.mp unique).1 present
  rw [writeLift_heads]
  simp only [different, false_and, ite_false]
  exact fresh other (List.mem_cons_of_mem (some node) present) outside

theorem sourceClearSweep_value (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected moved : List V) (keys : List (Option V)) (overlay : Overlay V)
    (unique : keys.Nodup) (fresh : SourceClearSweepFresh moved keys overlay) :
    (sourceClearSweep old new headers strict affected moved keys overlay).1 =
      clearPass old new headers strict affected (sourceClearSweepKeys moved keys) overlay := by
  induction keys generalizing overlay with
  | nil => rfl
  | cons key rest ih =>
    have tailUnique := (List.nodup_cons.mp unique).2
    cases key with
    | none =>
      simpa only [sourceClearSweep, sourceClearSweepKeys, List.filterMap_cons] using
        ih overlay tailUnique (sourceClearSweepFresh_tail moved none rest overlay fresh)
    | some node =>
      by_cases inMoved : node ∈ moved
      · simpa only [sourceClearSweep, ite_eq_left inMoved, sourceClearSweepKeys, List.filterMap_cons] using
          ih overlay tailUnique (sourceClearSweepFresh_tail moved (some node) rest overlay fresh)
      · have absent := fresh node List.mem_cons_self inMoved
        have available : ¬ overlay.heads node ≠ none := by rw [absent]; simp
        simp only [sourceClearSweep, ite_eq_right inMoved, ite_eq_right available,
          sourceClearLiftProgram_value, sourceClearSweepKeys, List.filterMap_cons, clearPass]
        exact ih _ tailUnique (sourceClearSweepFresh_write old new headers strict affected moved node rest overlay unique fresh)

theorem sourceClearSweep_work (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    (affected moved : List V) (keys : List (Option V)) (overlay : Overlay V) :
    (sourceClearSweep old new headers strict affected moved keys overlay).2.length ≤ 1 + 5 * keys.length +
      28 * vertexWeightSum (fun node => parentDepth old (some node)) (sourceClearSweepKeys moved keys) := by
  induction keys generalizing overlay with
  | nil => simp [sourceClearSweep, sourceClearSweepKeys, vertexWeightSum]
  | cons key rest ih =>
    cases key with
    | none =>
      have tail := ih overlay
      simp only [sourceClearSweepKeys] at tail
      simp only [sourceClearSweep, sourceClearSweepKeys, List.filterMap_cons, List.length_append,
        List.length_cons, List.length_nil]
      omega
    | some node =>
      by_cases inMoved : node ∈ moved
      · have tail := ih overlay
        simp only [sourceClearSweepKeys] at tail
        simp only [sourceClearSweep, ite_eq_left inMoved, sourceClearSweepKeys, List.filterMap_cons,
          List.length_append, List.length_cons, List.length_nil]
        omega
      · by_cases overridden : overlay.heads node ≠ none
        · have tail := ih overlay
          simp only [sourceClearSweepKeys] at tail
          simp only [sourceClearSweep, ite_eq_right inMoved, ite_eq_left overridden, sourceClearSweepKeys,
            List.filterMap_cons, vertexWeightSum_cons, List.length_append, List.length_cons, List.length_nil]
          omega
        · have slot := sourceClearLiftProgram_work old new headers strict links affected node overlay
          have tail := ih (sourceClearLiftProgram old new headers strict affected node overlay).1
          simp only [sourceClearSweepKeys] at tail
          simp only [sourceClearSweep, ite_eq_right inMoved, ite_eq_right overridden, sourceClearSweepKeys,
            List.filterMap_cons, vertexWeightSum_cons, List.length_append, List.length_cons, List.length_nil, Nat.mul_add]
          omega

end LNF.Reducible
