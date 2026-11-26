module
public import PaperNeighborScanWord

@[expose] public section

namespace DynamicLexBFS.PaperTreeWordState
open PaperHashBuckets PaperLinearCursor

structure Records where
  children : List Entry
  roots : List Entry
  scalar : List Entry

structure Cursors where
  children : Cursor
  roots : Cursor
  scalar : Cursor

structure Tables where
  children : PaperLinearDictionary.State
  roots : PaperLinearDictionary.State
  scalar : PaperLinearDictionary.State

structure Side where
  children : PaperRowWordModel.Native
  roots : PaperRowWordModel.Native

structure State where
  tables : Tables
  side : Side

def native (tree : CircularTree.State Nat) : Side :=
  ⟨PaperRowWordModel.native tree.children,PaperRowWordModel.native tree.roots⟩

structure Rep (bits : Nat) (records : Records) (tree : CircularTree.State Nat)
    (visited done : Nat → Bool) (bounds : Nat → Option Nat) : Prop where
  children : PaperRowWordModel.Rep bits records.children tree.children
  roots : PaperRowWordModel.Rep bits records.roots tree.roots
  scalar : PaperDynamicScalar.Rep bits records.scalar (PaperDynamicScalar.project tree visited done bounds)

structure Closed (bits : Nat) (tree : CircularTree.State Nat)
    (visited done : Nat → Bool) (bounds : Nat → Option Nat) : Prop where
  children : PaperRowWordModel.Closed bits tree.children
  roots : PaperRowWordModel.Closed bits tree.roots
  scalar : PaperDynamicScalar.Closed bits (PaperDynamicScalar.project tree visited done bounds)

structure Model {width : Nat} (seed : PaperAffineHash.Seed width) (tables : Tables) (records : Records) : Prop where
  children : PaperLinearDictionary.Model seed tables.children records.children
  roots : PaperLinearDictionary.Model seed tables.roots records.roots
  scalar : PaperLinearDictionary.Model seed tables.scalar records.scalar

structure Control (tables : Tables) (c : Cursors) : Prop where
  children : tables.children.cursor=c.children
  roots : tables.roots.cursor=c.roots
  scalar : tables.scalar.cursor=c.scalar

structure Post {width : Nat} (bits : Nat) (seed : PaperAffineHash.Seed width)
    (records : Records) (c : Cursors) (out : State) (tree : CircularTree.State Nat)
    (visited done : Nat → Bool) (bounds : Nat → Option Nat) : Prop where
  dictionaries : Model seed out.tables records
  control : Control out.tables c
  represented : Rep bits records tree visited done bounds
  native : out.side=native tree

theorem client_growth {width : Nat} {α : Type} (client : PaperRequestProgram.Program width α)
    (c : Cursor) (records : List Entry) (hf : PaperHashHistory.WellFormed width records) :
    (PaperRequestProgram.meaning client c records).records.length≤
      records.length+(PaperRequestProgram.meaning client c records).calls := by
  induction client generalizing c records with
  | halt answer words => exact Nat.le_refl _
  | ask action words next ih =>
    let tail := PaperRequestProgram.meaning (next (PaperHashChain.reply records action))
      (PaperLinearPolicy.choose c (PaperHashChain.after records action).length) (PaperHashChain.after records action)
    have htail : tail.records.length≤(PaperHashChain.after records action).length+tail.calls :=
      ih _ _ _ (PaperHashHistory.after_wellFormed records action hf)
    have hstep := (PaperRowCounter.after_one records hf.1 action).2
    change tail.records.length≤records.length+(tail.calls+1)
    omega

end DynamicLexBFS.PaperTreeWordState
