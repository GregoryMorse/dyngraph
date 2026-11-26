module
public import PaperWholeSpaceGroups

@[expose] public section

/-! Whole-call D4: actual source fringe phases with explicit scratch release.
Only scalar/node labels and output rows cross the leave event; memo, grouping
indices and procedure continuations remain local. These observations do not
run additional searches or allocate a runtime trace. -/
namespace DynamicLexBFS.PaperWholeSpaceFringe
open PaperWholeSpaceWalk

def inputPoints (source : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) :
    Nat → List Nat → List (Nat × Nat)
  | frames,[] => [(frames,0)]
  | frames,v::vs => (frames,0)::(inputPoints source done (frames+1) vs++
      [(frames,(LeafInput.prepare source done (v::vs)).1.length)])

inductive Point where
  | input (frames output : Nat)
  | walk (point : PaperWholeSpaceWalk.Point)
  | group (state : FringeGrouping.State Nat)
  | output (rows : List (Nat × List Nat))
  | leave (rows : List (Nat × List Nat))

def points (source : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) (T : Nat)
    (supported : StoredExecutable.Supported source) (input : List Nat) : List Point :=
  let prepared:=(LeafInput.prepare source done input).1
  let F:=StoredExecutable.forest source T supported
  let rows:=(FringeProgram.reconstruct F prepared).cells
  (inputPoints source done 0 input).map (fun p => Point.input p.1 p.2)++
    (batchPoints F (prepared.map Prod.snd) (fun _ => none)).map Point.walk++
    (groupPoints (PaperWholeSpaceGroupState.labels F prepared) FringeGrouping.empty).map Point.group++
    [Point.output rows,Point.leave rows]

def hasMemo : Point → Bool
  | .walk _ | .group _ | .output _ => true
  | .input _ _ | .leave _ => false

def exported : Point → Option (List (Nat × List Nat))
  | .output rows | .leave rows => some rows
  | _ => none

def migration (keys : Nat) : Nat := 16*(keys+1)+32

def words (source : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) (T : Nat)
    (supported : StoredExecutable.Supported source) (input : List Nat) : Point → Nat :=
  let prepared:=(LeafInput.prepare source done input).1
  let F:=StoredExecutable.forest source T supported
  let batch:=FringeProgram.batch F (prepared.map Prod.snd) (fun _ => none)
  let finalMemo:=(memoKeys source.certificate.next batch.memo).length
  let labels:=PaperWholeSpaceGroupState.labels F prepared
  let finalGroup:=FringeGrouping.accumulate labels FringeGrouping.empty
  fun point => match point with
  | .input frames output => 16*input.length+8*frames+8*output+64
  | .walk p => 32*input.length+walkWords source.certificate.next p+
      migration (memoKeys source.certificate.next p.memo).length
  | .group state => 32*input.length+PaperCertificateSpaceModel.indexWords finalMemo+
      PaperWholeSpaceGroupState.words state+migration state.keys.length
  | .output rows => 32*input.length+PaperCertificateSpaceModel.indexWords finalMemo+
      PaperWholeSpaceGroupState.words finalGroup+8*rows.length+8*(rows.map (fun row => row.2.length)).sum+
      migration finalGroup.keys.length+64
  | .leave rows => 16*input.length+8*rows.length+8*(rows.map (fun row => row.2.length)).sum+64

end DynamicLexBFS.PaperWholeSpaceFringe
