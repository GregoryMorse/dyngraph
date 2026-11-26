module
public import PaperCertificatePeakMean

@[expose] public section

/-! D4 / LEX:lem:size and complexity:certificate_space. Live standard
list/dictionary record layout, not support of unused total-function fields.
No ownership or desired space conclusion is an input to Resident.
The resize observations are ghost source-frame counts, not runtime lists. -/
namespace DynamicLexBFS.PaperCertificateSpaceModel
open History CertificateHeap IndexedCost PaperHashBuckets

def ownerKeys (V : List Nat) (state : LeafMachine.State Nat) : List Nat :=
  V.filter (fun v => (state.base.partition.members.owner v).isSome)
def doneKeys (V : List Nat) (state : LeafMachine.State Nat) : List Nat :=
  V.filter (fun v => (state.done v).isSome)
def cellKeys (state : LeafMachine.State Nat) : List Nat :=
  (List.range state.base.nextSlot).filter (fun c => (state.base.cellNode c).isSome)

/-- Three words per chained entry, at most two head slots per cursor capacity,
and three cursor/count words. Capacity and total chain length are proved below. -/
def indexWords (keys : Nat) : Nat := 3*keys+2*max 1 keys+3

/-- Node payloads; cell/member/outer links; cell/owner/done/member/node indices;
and a conservative per-registered-vertex member/residue allowance. All are
ordinary word records. This is resident certificate layout, not update scratch. -/
def words (V : List Nat) (state : LeafMachine.State Nat) : Nat :=
  let nodes:=(CertificateFootprint.allocated state.base.certificate).length
  let cells:=(cellKeys state).length
  7*nodes+4*cells+indexWords nodes+indexWords cells+
    indexWords (ownerKeys V state).length+indexWords (doneKeys V state).length+
    indexWords V.length+5*V.length+32

structure Resident (E : Nat → Nat → Bool) (V : List Nat) (state : LeafMachine.State Nat) : Prop where
  owner_support : ∀ v c,state.base.partition.members.owner v=some c → v∈V
  done_support : ∀ v i,state.done v=some i → v∈V
  cell_support : ∀ c i,state.base.cellNode c=some i → c<state.base.nextSlot
  payloads : ∃ cells order shape,CertificateMachine.Model state.base cells order shape ∧
    CertificateLeafMap.Rep state.done shape ∧ (vertices (interpret cells shape)).Perm V
  node_bound : (CertificateFootprint.allocated state.base.certificate).length≤2*PaperTimeClausesModel.graphSize E V+3
  word_bound : words V state≤64*PaperTimeClausesModel.graphSize E V+128

def ResidentTree {r : Nat} : {E : Nat → Nat → Bool} → {V : List Nat} → {source : PaperGrowingStored.State Nat} →
    {actions : List (PaperGrowingStored.Action Nat)} → {final : PaperGrowingStored.State Nat} → {cost work : Nat} →
    PaperRawHistoryModel.Schedule r E V source actions final cost work → Prop
  | E,V,source,_,_,_,_,.nil _ => Resident E V source.bfs.base.base.base.core.machine
  | E,V,source,_,_,_,_,@PaperRawHistoryModel.Schedule.cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tail =>
      Resident E V source.bfs.base.base.base.core.machine ∧ ResidentTree tail

def dictionaryWords (state : PaperLinearDictionary.State) : Nat :=
  3*mass (fun b => (state.table b).length) (List.range (2*PaperLinearCursor.capacity state.cursor))+
    2*PaperLinearCursor.capacity state.cursor+3

def partitionFrames {width : Nat} (c : PaperLinearCursor.Cursor) (seed : PaperAffineHash.Seed width) :
    Nat → List Entry → List (Nat × Nat)
  | frames,[] => [(frames,0)]
  | frames,entry::rest =>
    (frames,0)::(partitionFrames c seed (frames+1) rest++
      [(frames,(PaperLinearResize.partition c seed (entry::rest)).value.1.length+
        (PaperLinearResize.partition c seed (entry::rest)).value.2.length)])

def appendFrames : Nat → List Entry → List Entry → List (Nat × Nat)
  | frames,[],right => [(frames,right.length)]
  | frames,entry::rest,right =>
      (frames,0)::(appendFrames (frames+1) rest right++
        [(frames,(PaperLinearResize.append (entry::rest) right).value.length)])

def splitPoints {width : Nat} (state : PaperLinearDictionary.State) (seed : PaperAffineHash.Seed width) : List Nat :=
  (partitionFrames state.cursor seed 0 (state.table (PaperLinearCursor.capacity state.cursor))).map
    (fun point => dictionaryWords state+2*PaperLinearCursor.capacity (PaperLinearCursor.grow state.cursor)+3*point.1+3*point.2+16)

def mergePoints (state : PaperLinearDictionary.State) : List Nat :=
  let pivot:=PaperLinearCursor.capacity (PaperLinearCursor.shrink state.cursor)
  (appendFrames 0 (state.table (2*pivot)) (state.table (2*pivot+1))).map
    (fun point => dictionaryWords state+2*pivot+3*point.1+3*point.2+16)

end DynamicLexBFS.PaperCertificateSpaceModel
