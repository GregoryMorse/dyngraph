module
public import PaperWholeSpaceTreePaid
public import PaperWholeSpaceSuffixPositionPeak
public import PaperWholeSpaceCachePeak

@[expose] public section

/-! LEX:complexity:certificate_space. In the actual tree tail, the
position and done banks migrate at separate points. The certificate
bank remains resident, and the returned position bank stays resident
during reverse cleanup. -/
namespace DynamicLexBFS.PaperWholeSpaceTreeTail
open PaperBankProgram PaperWholeSpaceBoundaryProgram PaperHashBuckets
open PaperCertificateSpaceModel (dictionaryWords)
open PaperWholeSpaceCorrectionPoints (Within)

def tailBankPoints {width : Nat} (bits r T : Nat) (outgoing : PaperRowWordModel.Native)
    (seed : PaperAffineHash.Seed width) (p : PositionedReturn) (tree : PaperTreeWordState.State) : List Nat :=
  let start : PaperFirstHitSuffixState.State := ⟨⟨tree,p.position⟩,p.banks .outgoing,outgoing⟩
  let pass := PaperSuffixMeanProgram.finish bits r T p.suffix seed start
  let cleanup : PaperCleanupRunMean.State := ⟨pass.value.replay.tree,p.banks .done⟩
  let retained := dictionaryWords (p.banks .certificate)
  (PaperSuffixMeanProgram.positionPoints bits r T p.suffix seed start).map
    (retained + dictionaryWords (p.banks .done) + ·) ++
    (PaperCleanupRunMean.donePoints bits r p.dead seed cleanup).map
      (retained + dictionaryWords pass.value.replay.position + ·)

theorem tree_tail_bank_peak {width : Nat} (bits r T : Nat) (outgoing : PaperRowWordModel.Native)
    (seed : PaperAffineHash.Seed width) (p : PositionedReturn) (tree : PaperTreeWordState.State)
    (positions certificates live : List Entry)
    (pos : PaperLinearDictionary.Model seed p.position positions)
    (cert : PaperLinearDictionary.Model seed (p.banks .certificate) certificates)
    (done : PaperLinearDictionary.Model seed (p.banks .done) live)
    (hw : 2≤width) (positionRoom : positions.length+1<2^(width-2))
    (certRoom : certificates.length<2^(width-2)) (doneRoom : live.length+1<2^(width-2)) :
    Within (128*(positions.length+certificates.length+live.length+4)) (tailBankPoints bits r T outgoing seed p tree) := by
  let start : PaperFirstHitSuffixState.State := ⟨⟨tree,p.position⟩,p.banks .outgoing,outgoing⟩
  let pass := PaperSuffixMeanProgram.finish bits r T p.suffix seed start
  let cleanup : PaperCleanupRunMean.State := ⟨pass.value.replay.tree,p.banks .done⟩
  have positionsHeld := PaperSuffixMeanProgram.finish_position_peak bits r T p.suffix seed start positions pos hw positionRoom
  have doneHeld := PaperCleanupRunMean.done_peak bits r p.dead seed cleanup live done hw doneRoom
  have certBits := PaperLinearDictionary.room_bits seed (p.banks .certificate) certificates cert hw certRoom
  have certSize := (PaperCertificateSpaceDictionary.bound seed (p.banks .certificate) certificates cert (by omega)).1
  have doneBits := PaperLinearDictionary.room_bits seed (p.banks .done) live done hw (by omega)
  have doneSize := (PaperCertificateSpaceDictionary.bound seed (p.banks .done) live done (by omega)).1
  have positionBits := PaperLinearDictionary.room_bits seed pass.value.replay.position positions positionsHeld.1 hw (by omega)
  have positionSize := (PaperCertificateSpaceDictionary.bound seed pass.value.replay.position positions positionsHeld.1 (by omega)).1
  change Within _ ((PaperSuffixMeanProgram.positionPoints bits r T p.suffix seed start).map
    (dictionaryWords (p.banks .certificate) + dictionaryWords (p.banks .done) + ·) ++
    (PaperCleanupRunMean.donePoints bits r p.dead seed cleanup).map
      (dictionaryWords (p.banks .certificate) + dictionaryWords pass.value.replay.position + ·))
  apply PaperWholeSpaceCorrectionPoints.within_append
  · intro point member
    obtain ⟨foot,inside,rfl⟩ := List.mem_map.mp member
    have visible := positionsHeld.2 foot inside
    omega
  · intro point member
    obtain ⟨foot,inside,rfl⟩ := List.mem_map.mp member
    have visible := doneHeld foot inside
    omega

end DynamicLexBFS.PaperWholeSpaceTreeTail
