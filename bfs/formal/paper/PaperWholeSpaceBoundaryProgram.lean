module
public import PaperWholeSpaceOuterDrain
public import PaperWholeSpaceStoredFinish
public import PaperStoredResumeMean

@[expose] public section

/-! D4 / LEX:lem:correction and LEX:complexity:certificate_space.
Keep the established reconstruction, collect, discovery, surgery and
reseeding clients. Install release at the actual drain and suffix steps.
Each client receives the preceding returns. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open PaperVerifierMeter PaperBankProgram

def prepare {width : Nat} (bits T nextNode nextSlot : Nat) (input : List Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperLeafFringeMean.Banks) :
    Result PaperCutCollectMean.Output :=
  let found := PaperLeafFringeMean.reconstruct bits T input seed old
  let drained := PaperRequestProgram.run seed (PaperWholeSpaceOuterDrain.program width bits input)
    found.value.2.certificate
  let afterDrain : PaperLeafFringeMean.Banks := ⟨drained.value.2,found.value.2.done⟩
  let collected := PaperCutCollectMean.collect bits nextNode found.value.1 nextSlot seed afterDrain
  ⟨collected.value,units found+units drained+units collected+128,0⟩

def correct {width : Nat} (bits T nextNode nextSlot : Nat) (input : List Nat) (ins : Bool) (pivot y : Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperLeafFringeMean.Banks) : Result PaperBoundaryForkMean.Registers :=
  let prepared := prepare bits T nextNode nextSlot input seed old
  let found := PaperBoundaryQuery.discover bits prepared.value.rows pivot y T seed prepared.value.banks
  let changed := PaperBoundaryApplyMean.apply bits nextNode prepared.value.nextSlot prepared.value.rows ins pivot y T
    found.value.1 seed found.value.2
  let seeded := PaperBoundarySeedMean.seed bits changed.value.rows seed changed.value.registers.banks
  ⟨⟨changed.value.registers.nextNode,changed.value.registers.nextSlot,seeded.value⟩,
    units prepared+units found+units changed+units seeded+256,0⟩

def resume {width : Nat} (bits T nextNode nextSlot r pivot y fuel : Nat) (ins : Bool) (input : List Nat)
    (outgoing incoming : PaperRowWordModel.Native) (seed : PaperAffineHash.Seed width) (old : Stores) :
    Result ((List Nat × (Nat × Nat)) × Stores) :=
  let corrected := correct bits T nextNode nextSlot input ins pivot y seed ⟨old .certificate,old .done⟩
  let banks := PaperStoredResumeMean.install old corrected.value.banks.certificate corrected.value.banks.done
  let finished := run seed (PaperWholeSpaceStoredFinish.finish width bits r outgoing incoming fuel (T+1)
    corrected.value.nextNode corrected.value.nextSlot) banks
  ⟨finished.value,units corrected+units finished+128,0⟩

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram
