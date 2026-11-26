module
public import PaperCleanupRunMean
public import PaperWholeSpaceClearPeak

@[expose] public section

/-! LEX:complexity:certificate_space. Cleanup reads the done dictionary
at every stale vertex. Both branches consume the same read result and
leave the dictionary's keys unchanged. The auxiliary tree may change,
but it does not retain old done-bank migrations. -/
namespace DynamicLexBFS.PaperCleanupRunMean
open PaperHashBuckets PaperRequestProgram
open PaperCertificateSpaceModel (dictionaryWords)
open PaperWholeSpaceCorrectionPoints (Within within_append)

def donePoints {width : Nat} (bits r : Nat) : List Nat → PaperAffineHash.Seed width → State → List Nat
  | [],_,old => [dictionaryWords old.done]
  | v::vs,seed,old =>
    PaperWholeSpaceDictionary.programPoints seed (PaperPrefixScanWord.read width bits v) old.done ++
      donePoints bits r vs seed (step bits r v seed old).value

theorem done_return {width : Nat} (bits r v : Nat) (seed : PaperAffineHash.Seed width) (old : State) :
    (step bits r v seed old).value.done =
      (PaperRequestProgram.run seed (PaperPrefixScanWord.read width bits v) old.done).value.2 := by
  dsimp only [step]
  split <;> rfl

theorem read_peak_preserves {width : Nat} (bits v : Nat) (seed : PaperAffineHash.Seed width)
    (old : PaperLinearDictionary.State) (records : List Entry) (model : PaperLinearDictionary.Model seed old records)
    (hw : 2≤width) (room : records.length+1<2^(width-2)) :
    let client := PaperPrefixScanWord.read width bits v
    PaperLinearDictionary.Model seed (PaperRequestProgram.run seed client old).value.2 records ∧
      Within (128*(records.length+2)) (PaperWholeSpaceDictionary.programPoints seed client old) := by
  let client := PaperPrefixScanWord.read width bits v
  let view := meaning client old.cursor records
  have calls : view.calls=1 := rfl
  have unchanged : view.records=records := rfl
  have size : records.length+view.calls<2^(width-2) := by rw [calls]; exact room
  have returned := PaperWholeSpaceDictionaryProgram.correct_space hw seed client old records model size
  refine ⟨?_,?_⟩
  · have final : PaperLinearDictionary.Model seed (PaperRequestProgram.run seed client old).value.2 view.records := returned.1
    rwa [unchanged] at final
  · intro point member
    have bound := returned.2.2 point member
    change point≤128*(records.length+view.calls+1) at bound
    rw [calls] at bound
    exact bound

theorem done_peak {width : Nat} (bits r : Nat) (dead : List Nat) (seed : PaperAffineHash.Seed width)
    (old : State) (records : List Entry) (model : PaperLinearDictionary.Model seed old.done records)
    (hw : 2≤width) (room : records.length+1<2^(width-2)) :
    Within (128*(records.length+2)) (donePoints bits r dead seed old) := by
  induction dead generalizing old with
  | nil =>
    intro point member
    change point∈[dictionaryWords old.done] at member
    rw [List.mem_singleton.mp member]
    have legal := PaperLinearDictionary.room_bits seed old.done records model hw (by omega)
    have bound := (PaperCertificateSpaceDictionary.bound seed old.done records model (by omega)).1
    omega
  | cons v vs ih =>
    let client := PaperPrefixScanWord.read width bits v
    have returned := read_peak_preserves bits v seed old.done records model hw room
    have next : PaperLinearDictionary.Model seed (step bits r v seed old).value.done records := by
      rw [done_return]
      exact returned.1
    change Within _ (PaperWholeSpaceDictionary.programPoints seed client old.done ++
      donePoints bits r vs seed (step bits r v seed old).value)
    exact within_append returned.2 (ih (step bits r v seed old).value next)

end DynamicLexBFS.PaperCleanupRunMean
