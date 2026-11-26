module
public import PaperFirstHitFlagsWord

@[expose] public section

namespace DynamicLexBFS.PaperFirstHitPositionJoin
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperFirstHitWordState

theorem correct_mean {width : Nat} (bits v : Nat) (tree : CircularTree.State Nat)
    (position : PositionStore.Store Nat) (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions : List Entry)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions (old seed) tree marked hit bounds)
    (hm : PaperPositionWordModel.Rep bits positions position)
    (hw : 2*bits+2≤width) (hv : v<2^bits)
    (hroom : records.scalar.length<2^(width-2)) (proom : positions.length+1<2^(width-2)) :
    (∀ seed,Post bits seed records c (PaperLinearPolicy.choose pc positions.length) positions
        (queries (.halt () 0) (PaperPrefixScanWord.read width bits v) seed (old seed)).value.2 tree marked hit bounds ∧
      (queries (.halt () 0) (PaperPrefixScanWord.read width bits v) seed (old seed)).value.1.2=position v) ∧
      PaperRowPointerDomain.Pointer width (position v) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
        (queries (.halt () 0) (PaperPrefixScanWord.read width bits v) seed (old seed)))≤
        2097152*PaperAffineHash.samples width := by
  have hs : meaning (.halt () 0 : Program width Unit) c.scalar records.scalar=⟨(),records.scalar,c.scalar,0,0⟩ := rfl
  have hp := PaperPrefixScanWord.read_correct (width:=width) bits v positions position pc hm hw hv
  have hq := queries_correct_mean bits (.halt () 0) (PaperPrefixScanWord.read width bits v)
    tree marked hit bounds records c pc positions old hold (by omega)
    (by rw [hs]) (by rw [hp])
    (by change records.scalar.length+0<2^(width-2);simpa only [Nat.add_zero] using hroom)
    (by rw [hp];exact proom)
  refine ⟨?_,position_words bits _ _ positions position (hold (PaperAffineHash.sample width 0 0)).position hm v hv,?_⟩
  · intro seed
    refine ⟨(hq.1 seed).1,?_⟩
    have answer := congrArg (fun pair : Unit×Option Nat => pair.2) (hq.1 seed).2
    simpa only [hp] using answer
  · have hmean := hq.2
    simp only [hs,hp] at hmean
    omega

end DynamicLexBFS.PaperFirstHitPositionJoin
