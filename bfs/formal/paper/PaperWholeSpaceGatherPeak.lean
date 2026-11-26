module
public import PaperActiveGatherMean
public import PaperWholeSpaceCachePeak

@[expose] public section

/-! LEX:complexity:certificate_space. The actual correction input gather
reads the member/link layout without changing its keys. Both certificate
banks remain resident during the residue scan and its migration. -/
namespace DynamicLexBFS.PaperActiveGatherMean
open History CertificateHeap PaperBankProgram
open PaperWholeSpaceCacheMaintenance (certificateBanks model_certificate_banks)
open PaperWholeSpaceCorrectionPoints (Within certificate certificate_peak)

def gatherPoints {width : Nat} (bits fuel : Nat) (seed : PaperAffineHash.Seed width)
    (old : Stores) : List Nat :=
  certificate seed (PaperLiveEnumeration.residue width bits fuel) (certificateBanks old)

theorem gather_peak {width : Nat} (bits fuel : Nat) (state : LeafMachine.State Nat) (seen : List Nat) (h : Tree Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (logical : LeafMachine.Model state seen h)
    (machine : CertificateMachine.Model state.base cells order shape)
    (history : Equiv (interpret cells shape) h)
    (enough : (fringe (interpret cells shape)).flatten.length<fuel)
    (records : Records) (cursors : Cursors) (seed : PaperAffineHash.Seed width) (old : Stores)
    (model : Models seed old records cursors)
    (represented : PaperMachineWord.Rep bits (records .certificate) state.base)
    (closed : PaperMachineWord.Closed bits state.base)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (certRoom : (records .certificate).length+9*(fringe (interpret cells shape)).flatten.length+5<2^(width-2))
    (doneRoom : (records .done).length<2^(width-2)) :
    Within (128*((records .certificate).length+(records .done).length+
      9*(fringe (interpret cells shape)).flatten.length+7)) (gatherPoints bits fuel seed old) := by
  let residues := (fringe (interpret cells shape)).flatten
  let reader := PaperLiveEnumeration.residue width bits fuel
  have same := PartitionIdentity.leaf_fringe state seen h cells order shape logical machine history
  have scan := PartitionRead.residue_linear state.base.partition cells order fuel machine.partition
    (by rw [same]; exact enough)
  rw [same] at scan
  have encoded := PaperLiveEnumeration.residue_correct (width:=width) bits fuel (records .certificate)
    state.base.partition (cursors .certificate) represented.partition closed.partition closed.cells (by omega) (by omega)
  have calls : (PaperRequestProgram.meaning reader (cursors .certificate) (records .certificate)).calls≤9*residues.length+5 :=
    Nat.le_trans encoded.2.2.2 scan.2
  intro point member
  have peak := certificate_peak seed (certificateBanks old) reader (records .certificate) (records .done)
    (cursors .certificate) (cursors .done) (model_certificate_banks seed old records cursors model) (by omega)
    (9*residues.length+5) calls (by change (records .certificate).length+9*residues.length+5<2^(width-2); exact certRoom)
    doneRoom point member
  change point≤128*((records .certificate).length+(records .done).length+9*residues.length+7)
  omega

end DynamicLexBFS.PaperActiveGatherMean
