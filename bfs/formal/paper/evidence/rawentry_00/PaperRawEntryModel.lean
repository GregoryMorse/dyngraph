module
public import PaperRawEntryProgram

@[expose] public section

/-! D3 all-case caller specifications. The OLD invariant is assembled from
existing primitive interfaces. Domains are numeric OLD input margins, not
future represented states, selected orders, visit counts or total costs.
D4 must derive global finite domains and simultaneous model space. -/
namespace DynamicLexBFS.PaperRawEntryModel
open PaperVerifierMeter PaperBankProgram PaperGrowingStored Completion IndexedCost

def Native (given : PaperRawEntryProgram.State) (source : PaperStoredRegistration.State Nat) : Prop :=
  given.core.links=source.base.base.base.core.globalOrder.links ∧
  given.core.rank=source.base.base.base.rank ∧
  given.core.count=source.base.base.base.core.globalOrder.count ∧
  given.core.nextNode=source.base.base.base.core.machine.base.certificate.next ∧
  given.core.nextSlot=source.base.base.base.core.machine.base.nextSlot ∧
  given.boundaries=source.base.bounds ∧
  given.registered=source.base.base.base.core.registered ∧ given.tip=source.tip

structure Represented {width : Nat} (bits : Nat) (seed : PaperAffineHash.Seed width)
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List PaperHashBuckets.Entry) (pc : PaperLinearCursor.Cursor) (records : Records) (cursors : Cursors)
    (given : PaperRawEntryProgram.State) (source : PaperGrowingStored.State Nat) (bounds : Nat → Option Nat) : Prop where
  fields : PaperActiveJoinHead.Frame bits seed tr tc pr pc records cursors given.core.fields
    source.bfs.base.base.tree source.graph bounds
  native : Native given source.bfs

structure Invariant (bits : Nat) (V : List Nat) (source : PaperGrowingStored.State Nat)
    (records : Records) (pr : List PaperHashBuckets.Entry) (bounds : Nat → Option Nat) : Prop where
  machine : PaperStoredSearchRead.Post bits records source.bfs.base.base.base.core.machine source.graph
  memo : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none)
  position : PaperPositionWordModel.Rep bits pr source.bfs.base.base.base.core.globalOrder.position
  tree : PaperTreeWordState.Closed bits source.bfs.base.base.tree (fun _ => false) (fun _ => false) bounds
  outgoing : PaperRowWordModel.Closed bits source.graph.outgoing
  incoming : PaperRowWordModel.Closed bits source.graph.incoming
  labels : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v

def budget (action : Action Nat) (V order : List Nat) (source : PaperGrowingStored.State Nat) : Nat :=
  match action with
  | .register _ => 1
  | .arc ins x y =>
    let W := PaperEndpointRegistration.preparedVertices ins V x y
    let U := remaining W (order.take ((source.bfs.base.base.base.core.globalOrder.position x).getD 0))
    let graph := (PaperGraphIndex.edit ins source.graph x y).value
    U.length+mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) U+
      mass (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) U+1

def vertices : Action Nat → List Nat
  | .register v => [v]
  | .arc _ x y => [x,y]

def cutoff (action : Action Nat) (source : PaperGrowingStored.State Nat) : Nat :=
  match action with
  | .register _ => 0
  | .arc _ x _ => (source.bfs.base.base.base.core.globalOrder.position x).getD 0

def pivot (action : Action Nat) : Nat :=
  match action with | .register v => v | .arc _ x _ => x

structure Domains (width bits : Nat) (action : Action Nat) (V order : List Nat)
    (source : PaperGrowingStored.State Nat) (records : Records)
    (tr : PaperTreeWordState.Records) (pr : List PaperHashBuckets.Entry) : Prop where
  width_room : 2*bits+4≤width
  bits_room : 3≤bits
  universe_room : V.length+3<2^bits
  action_labels : ∀ v,v∈vertices action → PaperMemberWordModel.Vertex bits v
  outgoing_room : source.graph.outgoing.nextId+1<2^bits
  incoming_room : source.graph.incoming.nextId+1<2^bits
  level_room : (source.bfs.base.base.tree.level (pivot action)).getD 0+1<2^bits
  time_room : cutoff action source+1+budget action V order source<2^bits
  node_room : source.bfs.base.base.base.core.machine.base.certificate.next+2*budget action V order source+16<2^bits
  slot_room : PaperMemberWordModel.Cell bits
    (source.bfs.base.base.base.core.machine.base.nextSlot+2*budget action V order source+16)
  registered_room : source.bfs.base.base.base.core.registered+4<2^bits
  child_room : source.bfs.base.base.tree.children.nextId+8*budget action V order source+32<2^bits
  root_room : source.bfs.base.base.tree.roots.nextId+4*budget action V order source+16<2^bits
  dictionary_room : Room width records (1048576*budget action V order source+512)
  tree_room : PaperTreeCallGrowth.Room width tr (512*budget action V order source+64)
  position_room : pr.length+64*budget action V order source+8<2^(width-2)

end DynamicLexBFS.PaperRawEntryModel
