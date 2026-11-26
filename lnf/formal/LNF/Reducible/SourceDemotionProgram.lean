module

public import LNF.Reducible.SourceCandidateProgram

public section

/-! The literal committed-head set and final demotion list, with None
record filtering and type/membership short circuits. This final program
is invoked only after all query phases succeed. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive SourceDemotionEvent (V : Type u) where
  | createHeads : SourceDemotionEvent V
  | recordSlot : SourceDemotionEvent V
  | unpackRecord : SourceDemotionEvent V
  | pythonNoneTest : SourceDemotionEvent V
  | insertHead : V → SourceDemotionEvent V
  | recordsStop : SourceDemotionEvent V
  | createList : SourceDemotionEvent V
  | affectedSlot : V → SourceDemotionEvent V
  | typeRead : V → SourceDemotionEvent V
  | comparison : SourceDemotionEvent V
  | newHeadsContains : V → SourceDemotionEvent V
  | negate : SourceDemotionEvent V
  | listAppend : V → SourceDemotionEvent V
  | affectedStop : SourceDemotionEvent V
  | returnList : SourceDemotionEvent V

@[expose] def sourceCommittedHeadsEvents : List (Option V × List V) → List (SourceDemotionEvent V)
  | [] => [.recordsStop]
  | (none, _) :: rest => [.recordSlot, .unpackRecord, .pythonNoneTest] ++ sourceCommittedHeadsEvents rest
  | (some head, _) :: rest => [.recordSlot, .unpackRecord, .pythonNoneTest, .insertHead head] ++ sourceCommittedHeadsEvents rest

@[expose] def sourceCommittedHeadsProgram (records : List (Option V × List V)) : List V × List (SourceDemotionEvent V) :=
  (sourcePreparationSetAdds (realRecordHeads records) [], [.createHeads] ++ sourceCommittedHeadsEvents records)

theorem sourceCommittedHeadsProgram_mem (records : List (Option V × List V)) (head : V) :
    head ∈ (sourceCommittedHeadsProgram records).1 ↔ ∃ body, (some head, body) ∈ records := by
  simp only [sourceCommittedHeadsProgram, sourcePreparationSetAdds_mem, List.not_mem_nil, false_or,
    realRecordHeads, List.mem_filterMap]
  constructor
  · rintro ⟨⟨header, body⟩, present, same⟩
    simp only [Prod.fst] at same
    subst header
    exact ⟨body, present⟩
  · rintro ⟨body, present⟩
    exact ⟨(some head, body), present, rfl⟩

theorem sourceCommittedHeadsProgram_nodup (records : List (Option V × List V)) :
    (sourceCommittedHeadsProgram records).1.Nodup := sourcePreparationSetAdds_nodup [] _ List.nodup_nil

theorem sourceCommittedHeadsEvents_work (records : List (Option V × List V)) :
    (sourceCommittedHeadsEvents records).length ≤ 1 + 4 * records.length := by
  induction records with
  | nil => simp [sourceCommittedHeadsEvents]
  | cons record rest ih =>
    rcases record with ⟨head, body⟩
    cases head <;> simp only [sourceCommittedHeadsEvents, List.length_append, List.length_cons, List.length_nil] <;> omega

@[expose] def sourceDemotionFilterProgram (types : V → LoopType) (newHeads : List V) : List V → List V × List (SourceDemotionEvent V)
  | [] => ([], [.affectedStop])
  | head :: rest =>
    let tail := sourceDemotionFilterProgram types newHeads rest
    let before := [.affectedSlot head, .typeRead head, .comparison]
    if types head = .reducible then
      if head ∈ newHeads then (tail.1, before ++ [.newHeadsContains head, .negate] ++ tail.2)
      else (head :: tail.1, before ++ [.newHeadsContains head, .negate, .listAppend head] ++ tail.2)
    else (tail.1, before ++ tail.2)

theorem sourceDemotionFilterProgram_value (types : V → LoopType) (newHeads affected : List V) :
    (sourceDemotionFilterProgram types newHeads affected).1 =
      affected.filter (fun head => decide (types head = .reducible ∧ head ∉ newHeads)) := by
  induction affected with
  | nil => rfl
  | cons head rest ih =>
    by_cases reducible : types head = .reducible
    · by_cases recorded : head ∈ newHeads <;> simp [sourceDemotionFilterProgram, reducible, recorded, ih]
    · simp [sourceDemotionFilterProgram, reducible, ih]

theorem sourceDemotionFilterProgram_work (types : V → LoopType) (newHeads affected : List V) :
    (sourceDemotionFilterProgram types newHeads affected).2.length ≤ 1 + 6 * affected.length := by
  induction affected with
  | nil => simp [sourceDemotionFilterProgram]
  | cons head rest ih =>
    by_cases reducible : types head = .reducible
    · by_cases recorded : head ∈ newHeads
      · simp only [sourceDemotionFilterProgram, ite_eq_left reducible, ite_eq_left recorded,
          List.length_append, List.length_cons, List.length_nil]
        omega
      · simp only [sourceDemotionFilterProgram, ite_eq_left reducible, ite_eq_right recorded,
          List.length_append, List.length_cons, List.length_nil]
        omega
    · simp only [sourceDemotionFilterProgram, ite_eq_right reducible, List.length_append, List.length_cons, List.length_nil]
      omega

@[expose] def sourceDemotionProgram (affected : List V) (types : V → LoopType) (overlay : Overlay V) :
    List V × List (SourceDemotionEvent V) :=
  let heads := sourceCommittedHeadsProgram overlay.records
  let filtered := sourceDemotionFilterProgram types heads.1 affected
  (filtered.1, heads.2 ++ [.createList] ++ filtered.2 ++ [.returnList])

theorem sourceDemotionProgram_value (affected : List V) (types : V → LoopType) (overlay : Overlay V) :
    (sourceDemotionProgram affected types overlay).1 = demotedHeaders affected types overlay := by
  simp only [sourceDemotionProgram, sourceDemotionFilterProgram_value, demotedHeaders]
  apply List.filter_congr
  intro head included
  by_cases recorded : recordedHeader overlay head = true
  · have present := (sourceCommittedHeadsProgram_mem overlay.records head).mpr ((recordedHeader_iff overlay head).mp recorded)
    simp [recorded, present]
  · have absent : head ∉ (sourceCommittedHeadsProgram overlay.records).1 := by
      intro present
      exact recorded ((recordedHeader_iff overlay head).mpr ((sourceCommittedHeadsProgram_mem overlay.records head).mp present))
    have noRecord : recordedHeader overlay head = false := Bool.eq_false_iff.mpr recorded
    simp [noRecord, absent]

theorem sourceDemotionProgram_work (affected : List V) (types : V → LoopType) (overlay : Overlay V) :
    (sourceDemotionProgram affected types overlay).2.length ≤ 5 + 4 * overlay.records.length + 6 * affected.length := by
  have records := sourceCommittedHeadsEvents_work overlay.records
  have filtered := sourceDemotionFilterProgram_work types (sourceCommittedHeadsProgram overlay.records).1 affected
  simp only [sourceDemotionProgram, sourceCommittedHeadsProgram, List.length_append, List.length_cons, List.length_nil] at *
  omega

theorem sourceDemotionProgram_permutation (left right : List V) (enumeration : left.Perm right)
    (types : V → LoopType) (overlay : Overlay V) :
    (sourceDemotionProgram left types overlay).1.Perm (demotedHeaders right types overlay) := by
  rw [sourceDemotionProgram_value]
  exact enumeration.filter _

end LNF.Reducible
