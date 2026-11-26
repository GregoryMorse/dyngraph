module
public import PaperWholeSpaceHistoryAlignment
public import PaperActiveJoinSource

@[expose] public section

set_option maxRecDepth 2048

namespace DynamicLexBFS.PaperWholeSpaceHistoryAlignment
open History CertificateHeap PaperGrowingStored

theorem reference_search (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (actual reference : State Nat) (same : Aligned actual reference)
    (l : Model E r V (pre++x::post) actual) (rr : Model E r V (pre++x::post) reference)
    (root : r∈V) (unique : V.Nodup) (target : y∈V) (keep : y∉pre++[x])
    (supported : StoredExecutable.Supported reference.bfs.base.base.base.core.machine.base) :
    let a := actual.bfs.base.base
    let b := reference.bfs.base.base
    let old := b.base.core.machine
    let edited := (PaperGraphIndex.edit ins actual.graph x y).value
    PaperActiveJoinSource.search b supported ins r x y reference.graph =
      StoredExecutable.update old.base old.done (pre.length+1) supported (PaperActiveJoinSource.input a x)
        ins x y r a.base.core.globalOrder.position (PaperFirstHitPass.neighbors edited.outgoing)
        (PaperFirstHitPass.neighbors edited.incoming) V.length := by
  let a := actual.bfs.base.base
  let b := reference.bfs.base.base
  have left : CircularCore.Model E r V (pre++x::post) a := l.2.1.core
  have right : CircularCore.Model E r V (pre++x::post) b := rr.2.1.core
  obtain ⟨cells,order,shape,lCert,rCert⟩ := same.search.cells
  obtain ⟨otherCells,otherOrder,otherShape,old,recorded,_⟩ := left.core.core.core.machine.2
  have ghosts := PartitionIdentity.valid_unique a.base.core.machine.base.partition otherCells cells otherOrder order
    old.partition lCert.partition
  have shapes := CertificateIdentity.model_shape_unique a.base.core.machine.base otherCells cells otherOrder order
    otherShape shape old lCert
  rw [ghosts.1,shapes] at recorded
  have leftInput := (PaperActiveJoinSource.parameters ins E r x y V pre post a actual.graph
    left l.1 root unique target keep cells order shape lCert recorded).1
  have rightInput := (PaperActiveJoinSource.parameters ins E r x y V pre post b reference.graph
    right rr.1 root unique target keep cells order shape rCert recorded).1
  have chosen := GlobalOrder.pivot_position b.base.core.globalOrder pre post x right.core.core.core.globalOrder
  have registered : b.base.core.registered=V.length := right.core.core.core.registered
  have positions : a.base.core.globalOrder.position=b.base.core.globalOrder.position := congrArg (·.position) same.order
  change StoredExecutable.update b.base.core.machine.base b.base.core.machine.done
    ((b.base.core.globalOrder.position x).getD 0) supported (PaperActiveJoinSource.input b x)
    ins x y r b.base.core.globalOrder.position
    (PaperFirstHitPass.neighbors (PaperGraphIndex.edit ins reference.graph x y).value.outgoing)
    (PaperFirstHitPass.neighbors (PaperGraphIndex.edit ins reference.graph x y).value.incoming)
    b.base.core.registered = _
  rw [chosen,Option.getD_some,←positions,←same.graph,←(leftInput.trans rightInput.symm),registered]

end DynamicLexBFS.PaperWholeSpaceHistoryAlignment
