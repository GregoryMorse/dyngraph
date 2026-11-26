module
public import PaperCertificateSpaceMean

@[expose] public section

/-! Necessary whole-call D4 dependency / LEX:complexity:certificate_space.
An owned standard RAM layout: cell headers are inside node blocks; vertex
links and owner/done fields are inside registered vertex blocks. This is
neither a raw-bank encoding nor host allocation. The source total-function
values at unused addresses are not additional owned records.
The loop below is the actual reclaim child recursion with local block release. -/
namespace DynamicLexBFS.PaperWholeSpaceOwned
open History CertificateHeap

abbrev Address := IndexedCells.Address Nat

structure Header where
  nextMember : Address
  prevMember : Address
  nextCell : Nat
  prevCell : Nat

structure NodeBlock where
  payload : Node Nat
  header : Option Header

structure VertexBlock where
  next : Address
  prev : Address
  owner : Option Nat
  done : Option Nat

structure State where
  nodes : Nat → Option NodeBlock
  vertices : Nat → Option VertexBlock
  cell : CertificateCellMap.Map
  first : Nat
  last : Nat

def header (source : LeafMachine.State Nat) (c : Nat) : Header :=
  ⟨source.base.partition.members.links.next (.inl c),source.base.partition.members.links.prev (.inl c),
    source.base.partition.outer.next c,source.base.partition.outer.prev c⟩

def packNode (source : LeafMachine.State Nat) (node : Node Nat) : NodeBlock :=
  ⟨node,match node.data with | .cell c => some (header source c) | _ => none⟩

def packVertex (source : LeafMachine.State Nat) (v : Nat) : VertexBlock :=
  ⟨source.base.partition.members.links.next (.inr v),source.base.partition.members.links.prev (.inr v),
    source.base.partition.members.owner v,source.done v⟩

def pack (V : List Nat) (source : LeafMachine.State Nat) : State :=
  ⟨fun i => (source.base.certificate.heap i).map (packNode source),
    fun v => if v∈V then some (packVertex source v) else none,source.base.cellNode,
    source.base.partition.outer.next 0,source.base.partition.outer.prev 0⟩

def node (state : State) (i : Nat) : Option (Node Nat) := (state.nodes i).map NodeBlock.payload
def cellHeader (state : State) (c : Nat) : Option Header :=
  (state.cell c).bind (fun i => (state.nodes i).bind NodeBlock.header)
def memberNext (state : State) : Address → Option Address
  | .inl c => (cellHeader state c).map Header.nextMember
  | .inr v => (state.vertices v).map VertexBlock.next
def memberPrev (state : State) : Address → Option Address
  | .inl c => (cellHeader state c).map Header.prevMember
  | .inr v => (state.vertices v).map VertexBlock.prev
def outerNext (state : State) (c : Nat) : Option Nat :=
  if c=0 then some state.first else (cellHeader state c).map Header.nextCell
def outerPrev (state : State) (c : Nat) : Option Nat :=
  if c=0 then some state.last else (cellHeader state c).map Header.prevCell
def owner (state : State) (v : Nat) : Option Nat := (state.vertices v).bind VertexBlock.owner
def done (state : State) (v : Nat) : Option Nat := (state.vertices v).bind VertexBlock.done

def stores (source : LeafMachine.State Nat) : CertificateReclaim.Stores Nat :=
  ⟨source.base.certificate.heap,source.base.cellNode,source.done⟩
def withStores (source : LeafMachine.State Nat) (out : CertificateReclaim.Stores Nat) : LeafMachine.State Nat :=
  ⟨⟨source.base.partition,⟨out.heap,source.base.certificate.next⟩,out.cell,source.base.nextSlot⟩,source.visited,out.done⟩

def put {α : Type} (heap : Nat → Option α) (i : Nat) (value : Option α) : Nat → Option α :=
  fun j => if j=i then value else heap j

def eraseRoot (state : State) (i : Nat) (data : Data Nat) : State :=
  let removed:={state with nodes:=put state.nodes i none}
  match data with
  | .cell c => {removed with cell:=CertificateCellMap.put state.cell c none}
  | .done v _ => {removed with vertices:=put state.vertices v ((state.vertices v).map (fun vertex => {vertex with done:=none}))}
  | .branch _ _ _ _ => removed

def clear : Nat → Nat → State → State
  | 0,_,state => state
  | fuel+1,i,state =>
    match node state i with
    | none => state
    | some old =>
      match old.data with
      | .branch _ _ left right => eraseRoot (clear fuel right (clear fuel left state)) i old.data
      | .cell _ | .done _ _ => eraseRoot state i old.data

def clearFrames (frames : Nat) : Nat → Nat → CertificateReclaim.Stores Nat → List Nat
  | 0,_,_ => [frames]
  | fuel+1,i,state =>
    match state.heap i with
    | none => [frames]
    | some old =>
      match old.data with
      | .branch _ _ left right =>
        frames::(clearFrames (frames+1) fuel left state++
          clearFrames (frames+1) fuel right (CertificateReclaim.clear fuel left state).1++[frames])
      | .cell _ | .done _ _ => [frames]

def nodeKeys (limit : Nat) (state : State) : List Nat :=
  (List.range limit).filter (fun i => (state.nodes i).isSome)
def vertexKeys (V : List Nat) (state : State) : List Nat := V.filter (fun v => (state.vertices v).isSome)
def cellKeys (limit : Nat) (state : State) : List Nat :=
  (List.range limit).filter (fun c => (state.cell c).isSome)

/-- Fixed 32-word tagged node/vertex blocks, three sparse indices, scalar
fields. Tagged member addresses use at most two words. Reuse the existing
dictionary occupancy law; no new per-field bank implementation is required. -/
def words (nodeLimit slotLimit : Nat) (V : List Nat) (state : State) : Nat :=
  let nodes:=(nodeKeys nodeLimit state).length
  let vertices:=(vertexKeys V state).length
  let cells:=(cellKeys slotLimit state).length
  32*(nodes+vertices)+PaperCertificateSpaceModel.indexWords nodes+
    PaperCertificateSpaceModel.indexWords cells+PaperCertificateSpaceModel.indexWords vertices+8

end DynamicLexBFS.PaperWholeSpaceOwned
