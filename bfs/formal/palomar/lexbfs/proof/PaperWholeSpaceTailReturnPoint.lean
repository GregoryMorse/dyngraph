module
public import PaperWholeSpaceTreeTailPeak

@[expose] public section

/-! LEX:complexity:certificate_space. Publication retains the banks
already observed at the cleanup return. Charge that exact snapshot. -/
namespace DynamicLexBFS.PaperCleanupRunMean
open PaperCertificateSpaceModel (dictionaryWords)

theorem done_return_point {width : Nat} (bits r : Nat) (dead : List Nat)
    (seed : PaperAffineHash.Seed width) (old : State) :
    dictionaryWords (run bits r dead seed old).value.done ∈ donePoints bits r dead seed old := by
  induction dead generalizing old with
  | nil => exact List.mem_singleton_self _
  | cons v rest ih =>
    exact List.mem_append.mpr (Or.inr (ih (step bits r v seed old).value))

end DynamicLexBFS.PaperCleanupRunMean

namespace DynamicLexBFS.PaperWholeSpaceTreeTail
open PaperVerifierMeter PaperWholeSpaceBoundaryProgram
open PaperCertificateSpaceModel (dictionaryWords)
open PaperWholeSpaceCorrectionPoints (resident)
open PaperWholeSpaceCacheMaintenance (certificateBanks)

theorem tail_return_point {width : Nat} (bits r T : Nat) (outgoing : PaperRowWordModel.Native)
    (seed : PaperAffineHash.Seed width) (p : Result PositionedReturn) (tree : PaperTreeWordState.State) :
    let returned := (execute bits r T outgoing seed p tree).value.index
    resident (certificateBanks returned.banks)+dictionaryWords returned.position ∈
      tailBankPoints bits r T outgoing seed p.value tree := by
  let pass := PaperSuffixMeanProgram.finish bits r T p.value.suffix seed
    ⟨⟨tree,p.value.position⟩,p.value.banks .outgoing,outgoing⟩
  let cleanup : PaperCleanupRunMean.State := ⟨pass.value.replay.tree,p.value.banks .done⟩
  let out := PaperCleanupRunMean.run bits r p.value.dead seed cleanup
  have member := PaperCleanupRunMean.done_return_point bits r p.value.dead seed cleanup
  change dictionaryWords (p.value.banks .certificate)+dictionaryWords out.value.done+
    dictionaryWords pass.value.replay.position ∈ _ ++
      (PaperCleanupRunMean.donePoints bits r p.value.dead seed cleanup).map
        (dictionaryWords (p.value.banks .certificate)+dictionaryWords pass.value.replay.position+ ·)
  refine List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨dictionaryWords out.value.done,member,?_⟩))
  exact Nat.add_right_comm _ _ _

end DynamicLexBFS.PaperWholeSpaceTreeTail
