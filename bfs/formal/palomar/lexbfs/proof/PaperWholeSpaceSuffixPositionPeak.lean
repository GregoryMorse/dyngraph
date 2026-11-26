module
public import PaperSuffixMeanProgram
public import PaperWholeSpaceCleanupPeak

@[expose] public section

set_option maxRecDepth 2048

/-! LEX:complexity:certificate_space. The stored suffix's tree pass
reads at most two positions per neighbor, threads the returned cursor,
and runs its flag reset without touching the position bank. The
certificate-owned position data stays live throughout. -/
namespace DynamicLexBFS.PaperSuffixMeanProgram
open PaperHashBuckets PaperFirstHitSuffixState
open PaperCertificateSpaceModel (dictionaryWords)
open PaperWholeSpaceCorrectionPoints (Within within_append)
open PaperCleanupRunMean (read_peak_preserves)

def neighborPositionPoints {width : Nat} (bits r T v : Nat) (seed : PaperAffineHash.Seed width)
    (old : PaperFirstHitWordState.State) : List Nat :=
  let guard := PaperFirstHitFlagsWord.guard bits T v seed old
  PaperWholeSpaceDictionary.programPoints seed (PaperPrefixScanWord.read width bits v) old.position ++
    if guard.value.1 then [dictionaryWords guard.value.2.position] else
      let seen := PaperFirstHitSettledWord.inspect bits r v seed guard.value.2
      PaperWholeSpaceDictionary.programPoints seed
        (PaperPrefixScanWord.read width bits (seen.value.1.1.getD r)) seen.value.2.position

theorem neighbor_position_peak {width : Nat} (bits r T p v : Nat) (seed : PaperAffineHash.Seed width)
    (old : PaperFirstHitWordState.State) (records : List Entry)
    (model : PaperLinearDictionary.Model seed old.position records)
    (hw : 2≤width) (room : records.length+1<2^(width-2)) :
    PaperLinearDictionary.Model seed (PaperFirstHitStepWord.step bits r T p v seed old).value.position records ∧
      Within (128*(records.length+2)) (neighborPositionPoints bits r T v seed old) := by
  let guard := PaperFirstHitFlagsWord.guard bits T v seed old
  have first := read_peak_preserves bits v seed old.position records model hw room
  have held : PaperLinearDictionary.Model seed guard.value.2.position records := first.1
  constructor
  · unfold PaperFirstHitStepWord.step
    dsimp only
    split
    · exact held
    · let seen := PaperFirstHitSettledWord.inspect bits r v seed guard.value.2
      let parent := seen.value.1.1.getD r
      have fromGuard : PaperLinearDictionary.Model seed seen.value.2.position records := held
      have second := read_peak_preserves bits parent seed seen.value.2.position records fromGuard hw room
      have after : PaperLinearDictionary.Model seed
          (PaperFirstHitSettledWord.settled bits r T v seed guard.value.2).value.2.position records := second.1
      split <;> exact after
  · unfold neighborPositionPoints
    dsimp only
    apply within_append first.2
    split
    · intro point member
      rw [List.mem_singleton.mp member]
      have legal := PaperLinearDictionary.room_bits seed guard.value.2.position records held hw (by omega)
      have resident := (PaperCertificateSpaceDictionary.bound seed guard.value.2.position records held (by omega)).1
      change dictionaryWords guard.value.2.position≤128*(records.length+2)
      omega
    · let seen := PaperFirstHitSettledWord.inspect bits r v seed guard.value.2
      have fromGuard : PaperLinearDictionary.Model seed seen.value.2.position records := held
      exact (read_peak_preserves bits (seen.value.1.1.getD r) seed seen.value.2.position records fromGuard hw room).2

def rowPositionPoints {width : Nat} (bits r T p : Nat) :
    List Nat → PaperAffineHash.Seed width → PaperFirstHitWordState.State → List Nat
  | [],_,old => [dictionaryWords old.position]
  | v::vs,seed,old =>
    neighborPositionPoints bits r T v seed old ++
      rowPositionPoints bits r T p vs seed (PaperFirstHitStepWord.step bits r T p v seed old).value

theorem row_position_peak {width : Nat} (bits r T p : Nat) (row : List Nat) (seed : PaperAffineHash.Seed width)
    (old : PaperFirstHitWordState.State) (records : List Entry)
    (model : PaperLinearDictionary.Model seed old.position records)
    (hw : 2≤width) (room : records.length+1<2^(width-2)) :
    PaperLinearDictionary.Model seed (PaperFirstHitRowWord.row bits r T p row seed old).value.position records ∧
      Within (128*(records.length+2)) (rowPositionPoints bits r T p row seed old) := by
  induction row generalizing old with
  | nil =>
    refine ⟨model,?_⟩
    intro point member
    change point ∈ [dictionaryWords old.position] at member
    rw [List.mem_singleton.mp member]
    have legal := PaperLinearDictionary.room_bits seed old.position records model hw (by omega)
    have bound := (PaperCertificateSpaceDictionary.bound seed old.position records model (by omega)).1
    omega
  | cons v vs ih =>
    have next := neighbor_position_peak bits r T p v seed old records model hw room
    have tail := ih (PaperFirstHitStepWord.step bits r T p v seed old).value next.1
    exact ⟨tail.1,within_append next.2 tail.2⟩

def positionPoints {width : Nat} (bits r T : Nat) :
    List Nat → PaperAffineHash.Seed width → State → List Nat
  | [],_,old => [dictionaryWords old.replay.position]
  | p::ps,seed,old =>
    let marked := mark bits true true p seed old
    let adjacent := read bits p seed marked.value
    rowPositionPoints bits r T p adjacent.value.1 seed adjacent.value.2.replay ++
      positionPoints bits r T ps seed (step bits r T p seed old).value

theorem run_position_peak {width : Nat} (bits r T : Nat) (suffix : List Nat) (seed : PaperAffineHash.Seed width)
    (old : State) (records : List Entry) (model : PaperLinearDictionary.Model seed old.replay.position records)
    (hw : 2≤width) (room : records.length+1<2^(width-2)) :
    PaperLinearDictionary.Model seed (run bits r T suffix seed old).value.replay.position records ∧
      Within (128*(records.length+2)) (positionPoints bits r T suffix seed old) := by
  induction suffix generalizing old with
  | nil =>
    refine ⟨model,?_⟩
    intro point member
    change point ∈ [dictionaryWords old.replay.position] at member
    rw [List.mem_singleton.mp member]
    have legal := PaperLinearDictionary.room_bits seed old.replay.position records model hw (by omega)
    have bound := (PaperCertificateSpaceDictionary.bound seed old.replay.position records model (by omega)).1
    omega
  | cons p ps ih =>
    let marked := mark bits true true p seed old
    let adjacent := read bits p seed marked.value
    have incoming : PaperLinearDictionary.Model seed adjacent.value.2.replay.position records := model
    have first := row_position_peak bits r T p adjacent.value.1 seed adjacent.value.2.replay records incoming hw room
    have tail := ih (step bits r T p seed old).value first.1
    exact ⟨tail.1,within_append first.2 tail.2⟩

theorem reset_position_frame {width : Nat} (bits : Nat) (suffix : List Nat)
    (seed : PaperAffineHash.Seed width) (old : State) :
    (clear bits suffix seed old).value.replay.position=old.replay.position := by
  have flags (xs : List Nat) (start : State) :
      (PaperFirstHitSuffixFlags.clearFlags bits xs seed start).value.replay.position=start.replay.position := by
    induction xs generalizing start with
    | nil => rfl
    | cons v vs ih =>
      change (PaperFirstHitSuffixFlags.clearFlags bits vs seed (mark bits false false v seed start).value).value.replay.position=_
      exact ih _
  induction suffix generalizing old with
  | nil => rfl
  | cons p ps ih =>
    let marked := mark bits true false p seed old
    let adjacent := read bits p seed marked.value
    change (clear bits ps seed (PaperFirstHitSuffixFlags.clearFlags bits adjacent.value.1 seed adjacent.value.2).value).value.replay.position=_
    exact (ih _).trans (flags _ _)

theorem finish_position_peak {width : Nat} (bits r T : Nat) (suffix : List Nat) (seed : PaperAffineHash.Seed width)
    (old : State) (records : List Entry) (model : PaperLinearDictionary.Model seed old.replay.position records)
    (hw : 2≤width) (room : records.length+1<2^(width-2)) :
    PaperLinearDictionary.Model seed (finish bits r T suffix seed old).value.replay.position records ∧
      Within (128*(records.length+2)) (positionPoints bits r T suffix seed old) := by
  have body := run_position_peak bits r T suffix seed old records model hw room
  refine ⟨?_,body.2⟩
  change PaperLinearDictionary.Model seed (clear bits suffix seed (run bits r T suffix seed old).value).value.replay.position records
  rw [reset_position_frame]
  exact body.1

end DynamicLexBFS.PaperSuffixMeanProgram
