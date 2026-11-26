module
public import PaperInitializerMean
public import PaperCacheJoinMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3, LEX:thm:correct / thm:complexity / extra:mixed_sequences.
Transport the already paid fringe reset through the existing call. These
lemmas add no program, representation, allocator or computational-model gate.
The complete next-call target was frozen in CALL_SCRATCH_TARGETS.json. -/
namespace DynamicLexBFS.PaperCallScratchBase
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram

theorem same_lookup {width : Nat} (seed : PaperAffineHash.Seed width)
    (state : PaperLinearDictionary.State) (left right : List Entry)
    (hl : PaperLinearDictionary.Model seed state left)
    (hr : PaperLinearDictionary.Model seed state right) (q : Nat) :
    lookup left q=lookup right q := by
  have a := PaperRowLookup.rows_lookup (PaperLinearCursor.route state.cursor seed)
    state.table left hl.rows hl.words.1 q
  have b := PaperRowLookup.rows_lookup (PaperLinearCursor.route state.cursor seed)
    state.table right hr.rows hr.words.1 q
  exact a.symm.trans b

theorem represented_memo {width : Nat} (bits : Nat) (seed : PaperAffineHash.Seed width)
    (state : PaperLinearDictionary.State) (left right : List Entry)
    (hl : PaperLinearDictionary.Model seed state left)
    (hr : PaperLinearDictionary.Model seed state right)
    (memo : PaperPositionWordModel.Rep bits left (fun _ => none)) :
    PaperPositionWordModel.Rep bits right (fun _ => none) := by
  intro v hv
  rw [←same_lookup seed state left right hl hr]
  exact memo v hv

theorem reclaim_frame (bits : Nat) (before after : List Entry)
    (frame : PaperReclaimMeanBase.Frame bits before after) :
    PaperInitializerMemoCells.Frame bits before after := by
  rintro q ⟨v,hv,rfl⟩
  apply frame
  rintro ⟨i,f,hi,hf,equal⟩
  exact PaperWordKeys.pack_tag_ne bits 3 0 v 7 i f
    (Nat.two_pow_pos bits) hv hi hf (by decide) equal

theorem run_memo {width : Nat} {α : Type} (bits : Nat)
    (seed : PaperAffineHash.Seed width) (p : Program width α)
    (old : PaperLinearDictionary.State) (records after : List Entry)
    (hold : PaperLinearDictionary.Model seed old records) (hw : 2≤width)
    (room : records.length+(meaning p old.cursor records).calls<2^(width-2))
    (memo : PaperPositionWordModel.Rep bits records (fun _ => none))
    (frame : PaperInitializerMemoCells.Frame bits records (meaning p old.cursor records).records)
    (post : PaperLinearDictionary.Model seed (run seed p old).value.2 after) :
    PaperPositionWordModel.Rep bits after (fun _ => none) := by
  have actual := PaperRequestCorrect.loop_correct hw seed p ⟨old,0,0⟩ records hold room
  have next := PaperRegistrationPart.memo_transport bits records _ (fun _ => none) memo frame
  exact represented_memo bits seed (run seed p old).value.2 _ after actual.1 post next

end DynamicLexBFS.PaperCallScratchBase
