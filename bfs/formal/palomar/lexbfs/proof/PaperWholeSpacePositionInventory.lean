module
public import PaperWholeSpaceDoneInventory
public import PaperPositionWordProgram
public import CleanupPositionFrame
public import PaperWholeSpaceDictionaryProgram

@[expose] public section

set_option maxHeartbeats 1000000

/-! LEX:extra:cache and S04.space. The position table uses the same
one-key-per-vertex fields as the done table, in a separate dictionary.
Writes and erasures leave exactly the positions of the selected order. -/
namespace DynamicLexBFS.PaperWholeSpacePositionInventory
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperWordKeys PaperRequestProgram PaperVerifierMeter
open PaperWholeSpaceDoneInventory

theorem clears_only {width : Nat} (bits : Nat) (dead : List Nat) (records : List Entry) (c : Cursor)
    (only : OnlyDone bits records) :
    OnlyDone bits (meaning (PaperPositionWordProgram.clears width bits dead) c records).records := by
  induction dead generalizing records c with
  | nil => exact only
  | cons v rest ih =>
    let action := PaperPositionWordModel.action width bits v none
    let afterErase := after records action
    have stays : OnlyDone bits afterErase := by
      intro q h
      change q ∈ (dropRecords (key width bits 3 0 v).val records).map Prod.fst at h
      obtain ⟨entry,present,rfl⟩ := List.mem_map.mp h
      exact only _ (List.mem_map.mpr ⟨entry,PaperHashHistory.drop_subset _ _ present,rfl⟩)
    change OnlyDone bits (meaning (PaperPositionWordProgram.clears width bits rest) _ afterErase).records
    exact ih afterErase _ stays

theorem writes_only {width : Nat} (bits time : Nat) (suffix dead : List Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+2≤width) (hs : ∀ v ∈ suffix,v<2^bits) (only : OnlyDone bits records) :
    OnlyDone bits (meaning (PaperPositionWordProgram.writes width bits time suffix dead) c records).records := by
  induction suffix generalizing time records c with
  | nil => exact clears_only (width:=width) bits dead records c only
  | cons v rest ih =>
    let action := PaperPositionWordModel.action width bits v (some time)
    let afterWrite := after records action
    have stays : OnlyDone bits afterWrite := write_only (width:=width) bits v time records c hw (hs v List.mem_cons_self) only
    change OnlyDone bits (meaning (PaperPositionWordProgram.writes width bits (time+1) rest dead) _ afterWrite).records
    exact ih (time+1) afterWrite _ (fun x hx => hs x (List.mem_cons_of_mem _ hx)) stays

theorem position_bound {width : Nat} (bits : Nat) (order : List Nat) (records : List Entry)
    (positions : PositionStore.Store Nat) (hp : PrefixVisited.Positions positions order)
    (hr : PaperPositionWordModel.Rep bits records positions)
    (wf : PaperHashHistory.WellFormed width records) (only : OnlyDone bits records) :
    records.length≤order.length := by
  have supported : records.map Prod.fst ⊆ order.map (pack bits 3 0) := by
    intro q present
    obtain ⟨v,hv,rfl⟩ := only q present
    by_cases mem : v∈order
    · exact List.mem_map.mpr ⟨v,mem,rfl⟩
    · have absent : lookup records (pack bits 3 0 v)=none := (hr v hv).trans (by rw [hp v,ite_eq_right mem])
      exact ((PaperRowLookup.none_iff records _).mp absent present).elim
  simpa only [List.length_map] using List.Nodup.length_le_of_subset wf.1 supported

theorem finish_inventory {width : Nat} (bits : Nat) (kept oldSuffix suffix dead : List Nat)
    (records : List Entry) (c : Cursor) (positions : PositionStore.Store Nat)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (models : ∀ seed,PaperLinearDictionary.Model seed (old seed) records)
    (cursors : ∀ seed,(old seed).cursor=c)
    (hp : PrefixVisited.Positions positions (kept++oldSuffix)) (rep : PaperPositionWordModel.Rep bits records positions)
    (only : OnlyDone bits records) (distinctOld : (kept++oldSuffix).Nodup) (distinctNew : (kept++suffix).Nodup)
    (deleted : ∀ v,v∈dead ↔ v∈oldSuffix ∧ v∉suffix)
    (hw : 2*bits+2≤width) (hs : ∀ v∈suffix,v<2^bits) (hd : ∀ v∈dead,v<2^bits)
    (htime : kept.length+1+suffix.length≤2^width) (room : records.length+suffix.length+dead.length<2^(width-2)) :
    let p := PaperPositionWordProgram.finish width bits kept.length suffix dead
    let view := meaning p c records
    let final := (PositionStore.replace positions kept.length oldSuffix suffix).1
    PrefixVisited.Positions final (kept++suffix) ∧ PaperPositionWordModel.Rep bits view.records final ∧
      OnlyDone bits view.records ∧ view.records.length≤(kept++suffix).length ∧ view.calls=suffix.length+dead.length ∧
      (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 view.records ∧
        (run seed p (old seed)).value.2.cursor=view.cursor) ∧
      (∀ seed point,point∈PaperWholeSpaceDictionary.programPoints seed p (old seed) →
        point≤128*(records.length+suffix.length+dead.length+1)) ∧
      PaperAffineHash.mean (fun seed => units (run seed p (old seed)))≤
        (16*suffix.length+12*dead.length+24+262144*(suffix.length+dead.length+1))*PaperAffineHash.samples width := by
  let p := PaperPositionWordProgram.finish width bits kept.length suffix dead
  let view := meaning p c records
  have result := PaperPositionWordProgram.correct_mean bits kept.length suffix dead c records positions old models cursors
    rep hw hs hd htime room
  have ops := PaperPositionWordProgram.writes_meaning (width:=width) bits (kept.length+1) suffix dead c records positions
    rep hw hs hd htime
  have calls : view.calls=suffix.length+dead.length := ops.2.1
  have cap : records.length+view.calls<2^(width-2) := by
    rw [calls,←Nat.add_assoc]
    exact room
  have native := PaperRequestMean.correct_mean (by omega : 2≤width) p old c records models cursors cap
  have source : (PaperPositionOps.finish positions kept.length suffix dead).cells =
      (PositionStore.replace positions kept.length oldSuffix suffix).1 := by
    have frame := CleanupPositionFrame.clear_after_write positions kept.length oldSuffix suffix dead
      (List.nodup_append.mp distinctNew).2.1 deleted
    exact (congrArg Prod.fst (PaperPositionOps.finish_refines positions kept.length suffix dead)).trans frame
  have position := (PositionStore.replace_correct_cost positions kept.length kept oldSuffix suffix rfl hp distinctOld distinctNew).1
  have represented : PaperPositionWordModel.Rep bits view.records (PositionStore.replace positions kept.length oldSuffix suffix).1 := by
    rw [←source]
    exact result.2.1
  have packed := writes_only (width:=width) bits (kept.length+1) suffix dead records c hw hs only
  have wf := meaning_wellFormed p c records (models (PaperAffineHash.sample width 0 0)).words
  refine ⟨position,represented,packed,position_bound bits _ view.records _ position represented wf packed,calls,?_,?_,result.2.2⟩
  · intro seed
    exact ⟨(native.1 seed).1,(native.1 seed).2.2⟩
  · intro seed point visible
    have available : records.length+(meaning p (old seed).cursor records).calls<2^(width-2) := by
      rw [cursors seed]
      exact cap
    have bounded := PaperWholeSpaceDictionaryProgram.program_bound (by omega) seed p (old seed) records (models seed) available point visible
    rw [cursors seed] at bounded
    change point≤128*(records.length+view.calls+1) at bounded
    rw [calls,Nat.add_assoc records.length] at bounded
    simpa only [Nat.add_assoc] using bounded

end DynamicLexBFS.PaperWholeSpacePositionInventory
