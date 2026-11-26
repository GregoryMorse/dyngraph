module
public import PaperWholeSpaceFringeBound

@[expose] public section

/-! D4 / LEX:complexity:certificate_space and extra:reclamation.
Scratch observations of the actual fringe/drain/collect preparation. The
existing mutable list and dictionary ADTs supply local field operations;
these observations count algorithmic continuation frames and held/output rows.
Input rows are retained conservatively. Shared members may be counted twice.
The lists of observations are ghost data, never constructed by the program. -/
namespace DynamicLexBFS.PaperWholeSpacePrepare
open History CertificateHeap PaperWholeSpaceOwned

abbrev Rows := List (Nat × List Nat)

def mass (rows : Rows) : Nat := (rows.map (fun row => row.2.length)).sum

structure CollectPoint where
  frames : Nat
  output : Rows

def collectWords (point : CollectPoint) : Nat :=
  8*point.frames+8*point.output.length+8*mass point.output+64

def collapseFrames (state : CollapseView.State Nat) (target : Nat) : List Nat :=
  match state.stores.heap target with
  | none => [0]
  | some _ => clearFrames 0 state.nextNode target state.stores++[0]

def collectPoints (frames : Nat) : Rows → CollapseView.State Nat → List CollectPoint
  | [],_ => [⟨frames,[]⟩]
  | (target,C)::rest,state =>
    let next:=(CollapseView.collapse state target).1
    ⟨frames,[]⟩::((collapseFrames state target).map (fun n => ⟨frames+1+n,[]⟩)++
      collectPoints (frames+1) rest next++[⟨frames,(CutCollect.execute ((target,C)::rest) state).rows⟩])

def drainFrames (frames : Nat) : List Nat → IndexedRefinement.State Nat → List Nat
  | [],_ => [frames]
  | _::rest,state =>
    let popped:=IndexedFront.pop state
    match popped.1 with
    | none => [frames]
    | some _ => frames::(drainFrames (frames+1) rest popped.2.1++[frames])

def insertFrames (frames target : Nat) : List Nat → IndexedCells.State Nat → List Nat
  | [],_ => [frames]
  | v::rest,state =>
    frames::(insertFrames (frames+1) target rest (IndexedCells.insert state v target).1++[frames])

def seedFrames (frames : Nat) : Rows → IndexedRefinement.State Nat → List Nat
  | [],_ => [frames]
  | (slot,C)::rest,state =>
    frames::(insertFrames (frames+1) slot C state.members++
      seedFrames (frames+1) rest (IndexedSeed.appendCell state slot C).1++[frames])

/-- Original input, held fringe rows and fixed caller locals. This does not
include the persistent certificate, which is counted by the caller. -/
def retained (input : List Nat) (rows : Rows) : Nat :=
  16*input.length+16*rows.length+8*mass rows+64

def points (source : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) (T : Nat)
    (supported : StoredExecutable.Supported source) (input : List Nat) : List Nat :=
  let found:=(StoredExecutable.reconstruct source done T supported input).cells
  let view:=CollapseView.ofMachine source done
  let out:=StoredExecutable.prepare source done T supported input
  let held:=retained input found
  (PaperWholeSpaceFringe.points source done T supported input).map
      (PaperWholeSpaceFringe.words source done T supported input)++
    (drainFrames 0 input source.partition).map (fun n => held+8*n+64)++
    (collectPoints 0 found view).map (fun point => held+collectWords point)++
    [held+16*out.rows.length+8*mass out.rows+64,
      16*input.length+16*out.rows.length+8*mass out.rows+64]

end DynamicLexBFS.PaperWholeSpacePrepare
