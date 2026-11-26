module
public import PaperWholeSpacePositionPeak
public import PaperWholeSpaceCorrectionPoints
public import PaperWholeSpacePositionActive

@[expose] public section

/-! LEX:complexity:certificate_space. Observe the complete dictionary
lifetime of the active positioned replay. The position bank remains
resident until maintenance edits it. Normalization carries the new
position bank. The incoming/outgoing banks in the continuation's
observer give a conservative additional charge. The enclosing call
accounts for native caller records and for the head and publication. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open PaperBankProgram
open PaperWholeSpaceCorrectionPoints (Within within_append)
open PaperWholeSpaceCacheMaintenance
open PaperCertificateSpaceModel (dictionaryWords)

def resumePoints {width : Nat} (bits T next slot r pivot y registered : Nat) (ins : Bool) (input : List Nat)
    (outgoing incoming : PaperRowWordModel.Native) (seed : PaperAffineHash.Seed width) (old : Stores) : List Nat :=
  let corrected := correct bits T next slot input ins pivot y seed (certificateBanks old)
  let ready := PaperStoredResumeMean.install old corrected.value.banks.certificate corrected.value.banks.done
  let program := PaperWholeSpaceStoredFinish.finish width bits r outgoing incoming registered (T+1)
    corrected.value.nextNode corrected.value.nextSlot
  PaperWholeSpaceCorrectionPoints.correct bits T next slot input ins pivot y seed (certificateBanks old) ++
    PaperWholeSpaceBank.points seed program ready

def positionedPoints {width : Nat} (bits T next slot r pivot y registered oldTip oldCount : Nat)
    (ins : Bool) (input : List Nat) (outgoing incoming : PaperRowWordModel.Native)
    (seed : PaperAffineHash.Seed width) (old : Stores) (position : PaperLinearDictionary.State) : List Nat :=
  let before := ascent bits T (registered+3) oldTip seed old
  let after := resume bits T next slot r pivot y registered ins input outgoing incoming seed before.value.2
  let index := PaperWholeSpacePositionInventory.maintain bits T (oldCount-T) registered after.value.1.1
    seed after.value.2 position
  let retained := dictionaryWords position
  let indexed := dictionaryWords index.value.2.2
  (ascentPoints bits T (registered+3) oldTip seed old ++
    resumePoints bits T next slot r pivot y registered ins input outgoing incoming seed before.value.2).map
    (retained + ·) ++
    PaperWholeSpacePositionInventory.maintainPoints bits T (oldCount-T) registered after.value.1.1
      seed after.value.2 position ++
    (normalizePoints bits (registered+3) before.value.1 after.value.1.2.2 seed index.value.2.1).map
      (indexed + ·)

theorem positioned_bank_intervals {width : Nat} (bits T next slot r pivot y registered oldTip oldCount limit : Nat)
    (ins : Bool) (input : List Nat) (outgoing incoming : PaperRowWordModel.Native)
    (seed : PaperAffineHash.Seed width) (old : Stores) (position : PaperLinearDictionary.State) :
    let before := ascent bits T (registered+3) oldTip seed old
    let after := resume bits T next slot r pivot y registered ins input outgoing incoming seed before.value.2
    let index := PaperWholeSpacePositionInventory.maintain bits T (oldCount-T) registered after.value.1.1
      seed after.value.2 position
    let retained := dictionaryWords position
    let indexed := dictionaryWords index.value.2.2
    Within limit (positionedPoints bits T next slot r pivot y registered oldTip oldCount ins input
      outgoing incoming seed old position) ↔
      (∀ p ∈ ascentPoints bits T (registered+3) oldTip seed old, retained+p≤limit) ∧
      (∀ p ∈ resumePoints bits T next slot r pivot y registered ins input outgoing incoming seed before.value.2,
        retained+p≤limit) ∧
      Within limit (PaperWholeSpacePositionInventory.maintainPoints bits T (oldCount-T) registered after.value.1.1
        seed after.value.2 position) ∧
      (∀ p ∈ normalizePoints bits (registered+3) before.value.1 after.value.1.2.2 seed index.value.2.1, indexed+p≤limit) := by
  unfold positionedPoints Within
  dsimp only
  simp only [List.map_append,List.mem_append,List.mem_map]
  constructor
  · intro bound
    exact ⟨(fun p hp => bound _ (Or.inl (Or.inl (Or.inl ⟨p,hp,rfl⟩)))),
      (fun p hp => bound _ (Or.inl (Or.inl (Or.inr ⟨p,hp,rfl⟩)))),
      (fun p hp => bound _ (Or.inl (Or.inr hp))),
      (fun p hp => bound _ (Or.inr ⟨p,hp,rfl⟩))⟩
  · rintro ⟨ascentBound,resumeBound,indexBound,normalizeBound⟩ point member
    rcases member with ((up | search) | maintenance) | down
    · obtain ⟨used,located,rfl⟩ := up
      exact ascentBound used located
    · obtain ⟨used,located,rfl⟩ := search
      exact resumeBound used located
    · exact indexBound point maintenance
    · obtain ⟨used,located,rfl⟩ := down
      exact normalizeBound used located

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram
