module
public import PaperWholeSpaceListRelease

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. The ordinary outer splice has
an insertion followed by a conditional detach. Release follows only the
detach, at its existing source slot. Reuse the ordinary no-detach branch. -/
namespace DynamicLexBFS.PaperWholeSpaceOuterSplice
open PaperRequestProgram PaperRequestBind

def program (width bits source fresh : Nat) (dropSource : Bool) : Program width Unit :=
  if dropSource then
    charge 64 (bind (PaperIndexedWordProgram.insertBefore width bits 0 (some 0) source fresh)
      (fun _ => PaperWholeSpaceListRelease.retire width bits 0 (some 0) source))
  else
    PaperOuterWordModel.outerProgram width bits (.splice false) source fresh

def heap (before : IndexedLinks.Heap Nat) (source fresh : Nat) (dropSource : Bool) : IndexedLinks.Heap Nat :=
  let out := (PaperRecordingLinks.splice before source fresh dropSource).value
  if dropSource then PaperWholeSpaceListRelease.clearFields out (some 0) source else out

end DynamicLexBFS.PaperWholeSpaceOuterSplice
