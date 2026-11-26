module
public import PaperRawHistoryProgram
public import PaperStoredHistory

@[expose] public section

/-! Proof-only bundles of the existing six returned indices, plus numeric
length envelopes. EntryRoom/Fits/Safe express finite-word legality only.
They contain no correctness, future represented tables, execution existence,
visit count, termination, total expected cost or simultaneous space premise.
D4 must derive their global finite-domain instantiation. -/
namespace DynamicLexBFS.PaperRawHistoryModel
open PaperGrowingStored PaperBankProgram

structure Witness where
  tree : PaperTreeWordState.Records
  treeCursor : PaperTreeWordState.Cursors
  position : List PaperHashBuckets.Entry
  positionCursor : PaperLinearCursor.Cursor
  records : Records
  cursors : Cursors

abbrev Represented {width : Nat} (bits : Nat) (seed : PaperAffineHash.Seed width)
    (data : Witness) (actual : PaperRawEntryProgram.State) (source : State Nat) (bounds : Nat → Option Nat) :=
  PaperRawEntryModel.Represented bits seed data.tree data.treeCursor data.position data.positionCursor
    data.records data.cursors actual source bounds

abbrev Invariant (bits : Nat) (V : List Nat) (source : State Nat) (data : Witness) (bounds : Nat → Option Nat) :=
  PaperRawEntryModel.Invariant bits V source data.records data.position bounds

structure Footprint where
  banks : Bank → Nat
  children : Nat
  roots : Nat
  scalar : Nat
  positions : Nat

def Below (data : Witness) (foot : Footprint) : Prop :=
  (∀ bank,(data.records bank).length≤foot.banks bank) ∧
    data.tree.children.length≤foot.children ∧ data.tree.roots.length≤foot.roots ∧
    data.tree.scalar.length≤foot.scalar ∧ data.position.length≤foot.positions

def advance (foot : Footprint) (B : Nat) : Footprint :=
  ⟨fun bank => foot.banks bank+131072*B+512,foot.children+256*B,
    foot.roots+256*B,foot.scalar+256*B,foot.positions+2*B⟩

def initialFootprint (graph : PaperGraphIndex.State Nat) (V : List Nat) (records : Records) : Footprint :=
  let B := PaperInitialSearchFacts.volume graph V
  ⟨fun bank => (PaperInitialSearchSeed.records records bank).length+65536*B,
    32*B+2,32*B+2,32*B+2,B⟩

structure EntryRoom (width bits : Nat) (action : Action Nat) (V order : List Nat)
    (source : State Nat) (foot : Footprint) : Prop where
  width_room : 2*bits+4≤width
  bits_room : 3≤bits
  universe_room : V.length+3<2^bits
  action_labels : ∀ v,v∈PaperRawEntryModel.vertices action → PaperMemberWordModel.Vertex bits v
  outgoing_room : source.graph.outgoing.nextId+1<2^bits
  incoming_room : source.graph.incoming.nextId+1<2^bits
  level_room : (source.bfs.base.base.tree.level (PaperRawEntryModel.pivot action)).getD 0+1<2^bits
  time_room : PaperRawEntryModel.cutoff action source+1+PaperRawEntryModel.budget action V order source<2^bits
  node_room : source.bfs.base.base.base.core.machine.base.certificate.next+2*PaperRawEntryModel.budget action V order source+16<2^bits
  slot_room : PaperMemberWordModel.Cell bits (source.bfs.base.base.base.core.machine.base.nextSlot+2*PaperRawEntryModel.budget action V order source+16)
  registered_room : source.bfs.base.base.base.core.registered+4<2^bits
  child_room : source.bfs.base.base.tree.children.nextId+8*PaperRawEntryModel.budget action V order source+32<2^bits
  root_room : source.bfs.base.base.tree.roots.nextId+4*PaperRawEntryModel.budget action V order source+16<2^bits
  bank_room : ∀ bank,foot.banks bank+1048576*PaperRawEntryModel.budget action V order source+512<2^(width-2)
  children_room : foot.children+512*PaperRawEntryModel.budget action V order source+64<2^(width-2)
  roots_room : foot.roots+512*PaperRawEntryModel.budget action V order source+64<2^(width-2)
  scalar_room : foot.scalar+512*PaperRawEntryModel.budget action V order source+64<2^(width-2)
  position_room : foot.positions+64*PaperRawEntryModel.budget action V order source+8<2^(width-2)

inductive Schedule (r : Nat) : (Nat → Nat → Bool) → List Nat → State Nat → List (Action Nat) → State Nat → Nat → Nat → Type where
  | nil {E V order source} (hm : Model E r V order source) : Schedule r E V source [] source 0 0
  | cons {E V order source action rest final cost work nextOrder}
      (hm : Model E r V order source) (hr : r∈V) (hn : V.Nodup) (hs : PaperGraphSupport.Support E V)
      (hnext : Model (nextGraph E action) r (nextUniverse V action) nextOrder (step action E r V order source hm hr hn hs).value)
      (tail : Schedule r (nextGraph E action) (nextUniverse V action)
        (step action E r V order source hm hr hn hs).value rest final cost work) :
      Schedule r E V source (action::rest) final
        (PaperVerifierMeter.units (step action E r V order source hm hr hn hs)+cost) (stepBudget action E V order source+work)

def Fits (width bits : Nat) (foot : Footprint) {r : Nat} :
    {E : Nat → Nat → Bool} → {V : List Nat} → {source : State Nat} →
    {actions : List (Action Nat)} → {final : State Nat} → {cost work : Nat} →
    Schedule r E V source actions final cost work → Prop
  | _,_,_,_,_,_,_,.nil _ => True
  | _,_,_,_,_,_,_,@Schedule.cons _ E V order source action rest final cost work _nextOrder hm hr hn hs _hnext tail =>
    EntryRoom width bits action V order source foot ∧
      Fits width bits (advance foot (PaperRawEntryModel.budget action V order source)) tail

def Safe (width bits : Nat) (foot : Footprint) (r : Nat) (E : Nat → Nat → Bool)
    (V : List Nat) (source : State Nat) (actions : List (Action Nat)) : Prop :=
  ∀ k final cost work (execution : Schedule r E V source (actions.take k) final cost work),
    Fits width bits foot execution

def CallTree {width : Nat} (bits r : Nat) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State) :
    {E : Nat → Nat → Bool} → {V : List Nat} → {source : State Nat} →
    {actions : List (Action Nat)} → {final : State Nat} → {cost work : Nat} →
    Schedule r E V source actions final cost work → Prop
  | _,_,_,_,_,_,_,.nil _ => True
  | _,_,_,_,_,_,_,@Schedule.cons _ E V order source action rest final cost work _nextOrder hm hr hn hs _hnext tail =>
    (∃ data,Invariant bits V source data bounds ∧ ∀ seed,Represented bits seed data (old seed) source bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (PaperRawEntryProgram.step bits r action seed (old seed)))≤
        2305843009213693952*stepBudget action E V order source*PaperAffineHash.samples width ∧
      CallTree bits r bounds (fun seed => (PaperRawEntryProgram.step bits r action seed (old seed)).value) tail

def Calls {width : Nat} (bits r : Nat) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    {E : Nat → Nat → Bool} {V : List Nat} {source : State Nat} {actions : List (Action Nat)}
    {final : State Nat} {cost work : Nat} (_execution : PaperStoredHistory.Run r E V source actions final cost work) : Prop :=
  ∃ schedule : Schedule r E V source actions final cost work,CallTree bits r bounds old schedule

end DynamicLexBFS.PaperRawHistoryModel
