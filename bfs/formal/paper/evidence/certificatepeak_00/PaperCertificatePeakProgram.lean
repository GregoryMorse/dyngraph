module
public import PaperTimeClausesMean

@[expose] public section

/-! D4 / LEX:complexity:certificate_space, extra:reclamation.
Ghost observations of the SAME source certificate-heap writes. No snapshot
list runs in the algorithm. limit is an enumeration bound for present nodes,
not an allocated array or the runtime counter during a multi-write fork.
Partition/tree/graph fields are separate; this packet proves node-heap peak,
not yet the complete certificate word/member/scratch space theorem. -/
namespace DynamicLexBFS.PaperCertificatePeakProgram
open History CertificateHeap

structure Snapshot where
  heap : Heap Nat
  limit : Nat

def observe (state : CertificateRecord.State Nat) : Snapshot := ⟨state.heap,state.next⟩
def nodes (state : Snapshot) : Nat :=
  ((List.range state.limit).filter (fun i => (state.heap i).isSome)).length
def bounded (state : Snapshot) : Prop := ∀ i,state.limit≤i → state.heap i=none
def subset (a b : Snapshot) : Prop := ∀ i,(a.heap i).isSome=true → (b.heap i).isSome=true

def fork (state : CertificateRecord.State Nat) (target : Nat) (kind : Kind Nat) (time : Nat)
    (left right : CertificateRecord.Child Nat) : List Snapshot :=
  match state.heap target with
  | none => [observe state]
  | some _ =>
    let first:=write state.heap state.next (some ⟨target,time,CertificateRecord.childData left⟩)
    let second:=write first (state.next+1) (some ⟨target,time,CertificateRecord.childData right⟩)
    [observe state,⟨first,state.next+2⟩,⟨second,state.next+2⟩,
      observe (CertificateRecord.fork state target kind time left right).1]

def replace (state : CertificateRecord.State Nat) (target : Nat) (data : Data Nat) : List Snapshot :=
  [observe state,observe (CertificateRecord.replaceData state target data).1]

def pop (state : CertificateMachine.State Nat) (source v time : Nat) : List Snapshot :=
  let target:=(state.cellNode source).getD 0
  let removed:=IndexedFront.pop state.partition
  if IndexedCells.emptyCell removed.2.1.members source then replace state.certificate target (.done v time)
  else fork state.certificate target (.pop v) time (.done v time) (.cell source)

def split (state : CertificateMachine.State Nat) (source pivot time : Nat) : List Snapshot :=
  fork state.certificate ((state.cellNode source).getD 0) (.hit pivot) time (.cell state.nextSlot) (.cell source)

def groups : List (Nat × List Nat) → Nat → Nat → CertificateMachine.State Nat → List Snapshot
  | [],_,_,state => [observe state.certificate]
  | (source,hits)::rest,pivot,time,state =>
      split state source pivot time++groups rest pivot time (CertificateMachine.split state source hits pivot time).1

def refine (state : CertificateMachine.State Nat) (neighbors : List Nat) (pivot time : Nat) : List Snapshot :=
  groups (NeighborGroups.groups state.partition.members.owner neighbors) pivot time state

def advance (succ : Nat → List Nat) (state : LeafMachine.State Nat) (source v time : Nat) : List Snapshot :=
  pop state.base source v time++refine (CertificateMachinePop.pop state.base source v time).1 (succ v) v time

def finish (succ pred : Nat → List Nat) (r : Nat) : Nat → Nat → LeafMachine.State Nat → List Snapshot
  | 0,_,state => [observe state.base.certificate]
  | fuel+1,time,state =>
    match (IndexedFront.peek state.base.partition).1 with
    | none => [observe state.base.certificate]
    | some (source,v) =>
      if (IndexedReach.test pred r state.visited v).1 then
        advance succ state source v time++finish succ pred r fuel (time+1) (LeafMachine.advance succ state source v time).1
      else [observe state.base.certificate]

def clear (limit : Nat) : Nat → Nat → CertificateReclaim.Stores Nat → List Snapshot
  | 0,_,state => [⟨state.heap,limit⟩]
  | fuel+1,i,state =>
    match state.heap i with
    | none => [⟨state.heap,limit⟩]
    | some node =>
      match node.data with
      | .branch _ _ left right =>
        let l:=CertificateReclaim.clear fuel left state
        let r:=CertificateReclaim.clear fuel right l.1
        ⟨state.heap,limit⟩::(clear limit fuel left state++clear limit fuel right l.1++
          [⟨(CertificateReclaim.eraseRoot r.1 i node.data).heap,limit⟩])
      | .cell _ | .done _ _ =>
        [⟨state.heap,limit⟩,⟨(CertificateReclaim.eraseRoot state i node.data).heap,limit⟩]

def collapse (state : CollapseView.State Nat) (target : Nat) : List Snapshot :=
  match state.stores.heap target with
  | none => [observe (CollapseView.certificate state)]
  | some _ => clear state.nextNode state.nextNode target state.stores++
      [observe (CollapseView.certificate (CollapseView.collapse state target).1)]

def collect : List (Nat × List Nat) → CollapseView.State Nat → List Snapshot
  | [],state => [observe (CollapseView.certificate state)]
  | (target,_)::rest,state => collapse state target++collect rest (CollapseView.collapse state target).1

def surgery (state : CollapseView.State Nat) (target : Nat) (ins : Bool) (pivot y time : Nat)
    (event : MemberLists.CellEvent Nat) : List Snapshot :=
  let held:=BoundaryLists.edit ins y event
  let cleared:=(CollapseView.collapse state target).1
  match held.1 with
  | .unsplit _ => collapse state target
  | .split _ _ => collapse state target++fork (CollapseView.certificate cleared) target (.hit pivot) time
      (.cell cleared.nextSlot) (.cell state.nextSlot)

def assemble (state : CollapseView.State Nat) (rows : List (Nat × List Nat)) (ins : Bool) (pivot y time : Nat) : List Snapshot :=
  match (BoundaryLocate.locate state rows pivot y time).1 with
  | none => [observe (CollapseView.certificate state)]
  | some (target,event) => surgery state target ins pivot y time event

def update (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) (T : Nat)
    (supported : StoredExecutable.Supported state) (input : List Nat) (ins : Bool) (pivot y r : Nat)
    (position : Nat → Option Nat) (succ pred : Nat → List Nat) (fuel : Nat) : List Snapshot :=
  let found:=StoredExecutable.reconstruct state done T supported input
  let prepared:=StoredExecutable.prepare state done T supported input
  let repaired:=StoredExecutable.correct state done T supported input ins pivot y
  collect found.cells (CollapseView.ofMachine state done)++assemble prepared.view prepared.rows ins pivot y T++
    finish succ pred r fuel (T+1) (StoredUpdate.start repaired position T)

def initial (succ pred : Nat → List Nat) (r : Nat) (V : List Nat) : List Snapshot :=
  let start:=InitialState.start r V
  let seed:=if (BoundaryLists.erase r V).1=[] then [observe (CertificateRecord.initial 1)]
    else fork (CertificateRecord.initial 1) 1 .root 0 (.cell 2) (.cell 1)
  let search:=match (IndexedFront.peek start.base.partition).1 with
    | none => [observe start.base.certificate]
    | some (source,v) => advance succ start source v 1++finish succ pred r V.length 2 (LeafMachine.advance succ start source v 1).1
  ⟨fun _ => none,2⟩::(seed++search)

def order (state : OrderCore.State Nat) (supported : StoredExecutable.Supported state.machine.base)
    (ins : Bool) (pivot y r : Nat) (succ pred : Nat → List Nat) : List Snapshot :=
  update state.machine.base state.machine.done ((state.globalOrder.position pivot).getD 0) supported
    (StoredEnumeration.build state.globalOrder state.machine pivot (state.registered+1)).input ins pivot y r
    state.globalOrder.position succ pred state.registered

end DynamicLexBFS.PaperCertificatePeakProgram
