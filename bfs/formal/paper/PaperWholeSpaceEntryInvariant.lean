module
public import PaperRawEntryModel
public import PaperWholeSpaceFinishInventory
public import PaperWholeSpaceGraphInventoryEdits
public import PaperWholeSpaceTaggedInventory

@[expose] public section

/-! D4.2 and D4.3. The same entry invariant is used for initialization,
active and inert updates, and registration. Counts and finite-word margins
are supplied by proofs about the current representation and its history. -/
namespace DynamicLexBFS.PaperWholeSpaceEntry
open PaperBankProgram PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish
open PaperWholeSpaceGraphInventory PaperWholeSpaceDoneInventory

structure Invariant (bits : Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (state : PaperGrowingStored.State Nat) (records : Records) (positions : List PaperHashBuckets.Entry)
    (bounds : Nat → Option Nat) : Prop where
  logical : PaperGrowingStored.Model E r V order state
  stored : ∃ live, StoredRep bits records state.bfs.base.base.base.core.machine state.graph live
  inventory : CertificateInventory bits V records state.bfs.base.base.base.core.machine
  scratch : PaperWholeSpaceScratch.Empty bits (records .certificate)
  doneKeys : OnlyDone bits (records .done)
  position : PaperPositionWordModel.Rep bits positions state.bfs.base.base.base.core.globalOrder.position
  positionKeys : OnlyDone bits positions
  positionCount : positions.length ≤ order.length
  tree : PaperTreeWordState.Closed bits state.bfs.base.base.tree (fun _ => false) (fun _ => false) bounds
  outgoing : PaperRowWordModel.Closed bits state.graph.outgoing
  incoming : PaperRowWordModel.Closed bits state.graph.incoming
  outgoingKeys : OnlyRows bits V (records .outgoing)
  incomingKeys : OnlyRows bits V (records .incoming)
  labels : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v

theorem raw {bits : Nat} {E : Nat → Nat → Bool} {r : Nat} {V order : List Nat}
    {state : PaperGrowingStored.State Nat} {records : Records} {positions : List PaperHashBuckets.Entry}
    {bounds : Nat → Option Nat} (h : Invariant bits E r V order state records positions bounds) :
    PaperRawEntryModel.Invariant bits V state records positions bounds := by
  obtain ⟨_, stored⟩ := h.stored
  exact ⟨stored.word,h.scratch.1,h.position,h.tree,h.outgoing,h.incoming,h.labels⟩

end DynamicLexBFS.PaperWholeSpaceEntry
