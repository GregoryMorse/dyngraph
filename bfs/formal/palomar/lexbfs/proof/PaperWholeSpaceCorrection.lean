module
public import PaperWholeSpaceBoundaryBound

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Boundary-phase temporary arena
reservation plus simultaneously borrowed input/prepared rows. Counts use the
actual returned preparation state consumed by StoredExecutable.correct.
Persistent certificate records and dictionary migration are caller terms. -/
namespace DynamicLexBFS.PaperWholeSpaceCorrection
open PaperWholeSpacePrepare PaperWholeSpaceBoundary

def words (source : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) (T : Nat)
    (supported : StoredExecutable.Supported source) (input : List Nat) (ins : Bool) (pivot y : Nat) : Nat :=
  let prepared:=StoredExecutable.prepare source done T supported input
  retained input prepared.rows+128+
    rebuildAlloc prepared.view prepared.partition prepared.rows ins pivot y T

end DynamicLexBFS.PaperWholeSpaceCorrection
