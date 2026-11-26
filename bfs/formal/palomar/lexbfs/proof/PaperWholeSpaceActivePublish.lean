module
public import PaperWholeSpaceActiveFinish
public import PaperWholeSpaceActiveCall
public import PaperStoredRegistration

@[expose] public section

set_option maxRecDepth 2048

/-! D4.2 / LEX:lem:levels and LEX:thm:correct/complexity. Attach the
link/rank/boundary pass to the actual repaired index and tree. The new
call entry, including the cache, is constructed from those returns. -/
namespace DynamicLexBFS.PaperWholeSpaceActivePublish
open Completion History ActualDistances PaperBankProgram PaperVerifierMeter
open PaperWholeSpaceBoundaryProgram

structure Output where
  index : PositionedReturn
  fields : PaperWholeSpaceActiveFinish.Output
  outgoing : PaperRowWordModel.Native
  incoming : PaperRowWordModel.Native

def publish {width : Nat} (bits r pivot T oldCount : Nat)
    (links : OrderLinks.Store Nat) (rank : RankStore.Store Nat) (boundary : BoundaryArray.State)
    (seed : PaperAffineHash.Seed width) (body : Result PaperWholeSpaceActiveCall.Output) : Result Output :=
  let tail := PaperWholeSpaceActiveFinish.run bits r pivot T oldCount body.value.index.suffix links rank boundary seed body.value.tree
  ⟨⟨body.value.index,tail.value,body.value.outgoing,body.value.incoming⟩,units body+units tail+128,0⟩

def execute {width : Nat} (bits : Nat) (ins : Bool) (r x y T count registered next slot tip : Nat)
    (links : OrderLinks.Store Nat) (rank : RankStore.Store Nat) (boundary : BoundaryArray.State)
    (seed : PaperAffineHash.Seed width) (old : PaperActiveJoinHead.State) : Result Output :=
  publish bits r x T count links rank boundary seed
    (PaperWholeSpaceActiveCall.run bits ins r x y T count registered next slot tip links seed old)

theorem publish_returns {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V pre before after : List Nat) (old : CircularCore.State Nat)
    (oldBounds : BoundaryArray.State) (oldModel : CircularCore.Model E r V (pre++x::before) old)
    (oldBoundsModel : BoundaryArray.Model oldBounds (BoundaryTrace.build r
      (LevelValues.level (CircularCore.project r old)) (pre++x::before)))
    (hr : r∈V) (hn : V.Nodup) (hy : y∉pre++[x]) (closed : Closed (Dynamic.update ins E x y) V)
    (rooted : RootedOrder (Dynamic.update ins E x y) r V ((pre++[x])++after))
    (machine : LeafMachine.State Nat) (tip : Nat) (position : PositionStore.Store Nat)
    (logical : LeafMachine.Model machine ((pre++[x])++after)
      (History.run (Dynamic.update ins E x y) 1 ((pre++[x])++after) (Size.initial r V)))
    (cache : PaperStoredRegistration.Cache machine tip) (pos : PrefixVisited.Positions position ((pre++[x])++after))
    (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat) (d : Nat → Nat)
    (valid : VirtualTree.Model r reference) (related : CircularTree.Related r tree reference)
    (shortest : ShortestOn (Dynamic.update ins E x y) r ((pre++[x])++after) d)
    (fields : AuxFields.Model (CircularTree.fields r tree) ((pre++[x])++after)
      (ParentState.first (Dynamic.update ins E x y) r ((pre++[x])++after)) d)
    (records : PaperTreeWordState.Records) (cursors : PaperTreeWordState.Cursors) (bounds : Nat → Option Nat)
    (body : PaperAffineHash.Seed width → Result PaperWholeSpaceActiveCall.Output)
    (actual : ∀ seed,PaperTreeWordState.Post bits seed records cursors (body seed).value.tree tree
      (fun _ => false) (fun _ => false) bounds ∧ (body seed).value.index.suffix=after ∧ (body seed).value.index.tip=tip)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (labels : ∀ v∈V,v<2^bits)
    (room : records.scalar.length+2*after.length<2^(width-2))
    (work : Nat) (previous : PaperAffineHash.mean (fun seed => units (body seed))≤work*PaperAffineHash.samples width) :
    let kept := pre++[x]
    let selected := kept++after
    let call := fun seed => publish bits r x kept.length old.base.core.globalOrder.count old.base.core.globalOrder.links
      old.base.rank oldBounds seed (body seed)
    ∃ nc,
      (∀ seed,
        let out := (call seed).value
        let global : GlobalOrder.State Nat := ⟨out.fields.links,position,out.fields.count⟩
        let rank : RankCore.State Nat := ⟨⟨machine,global,V.length⟩,out.fields.rank⟩
        let level : PaperLexCore.State Nat := ⟨⟨rank,tree⟩,out.fields.bounds⟩
        PaperStoredRegistration.Model (Dynamic.update ins E x y) r V selected ⟨level,out.index.tip⟩ ∧
        PaperTreeWordState.Post bits seed records {cursors with scalar := nc} out.fields.tree tree
          (fun _ => false) (fun _ => false) bounds ∧ out.index=(body seed).value.index) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        (work+2097152*(before.length+after.length+1)+128)*PaperAffineHash.samples width := by
  let kept := pre++[x]
  let base := old.base.core.globalOrder
  let call := fun seed => publish bits r x kept.length base.count base.links old.base.rank oldBounds seed (body seed)
  let tail := fun seed => PaperWholeSpaceActiveFinish.run bits r x kept.length base.count after base.links old.base.rank
    oldBounds seed (body seed).value.tree
  have checked := PaperWholeSpaceActiveFinish.run_returns bits ins E r x y V pre before after old oldBounds oldModel
    oldBoundsModel hr hn hy closed rooted tree d shortest fields records cursors bounds (fun seed => (body seed).value.tree)
    (fun seed => (actual seed).1) hw hb labels room
  obtain ⟨nc,returned,paid⟩ := checked
  have executed (seed) : call seed=
      ⟨⟨(body seed).value.index,(tail seed).value,(body seed).value.outgoing,(body seed).value.incoming⟩,units (body seed)+units (tail seed)+128,0⟩ := by
    unfold call publish
    rw [(actual seed).2.1]
  refine ⟨nc,?_,?_⟩
  · intro seed
    dsimp only
    change PaperStoredRegistration.Model (Dynamic.update ins E x y) r V (kept++after)
      ⟨⟨⟨⟨⟨machine,⟨(call seed).value.fields.links,position,(call seed).value.fields.count⟩,V.length⟩,
        (call seed).value.fields.rank⟩,tree⟩,(call seed).value.fields.bounds⟩,(call seed).value.index.tip⟩ ∧
      PaperTreeWordState.Post bits seed records {cursors with scalar := nc} (call seed).value.fields.tree tree
        (fun _ => false) (fun _ => false) bounds ∧ (call seed).value.index=(body seed).value.index
    rw [executed seed]
    obtain ⟨treeBank,links,rank,boundary,count,_,_,_⟩ := returned seed
    have cached : PaperStoredRegistration.Cache machine (body seed).value.index.tip := by
      rw [(actual seed).2.2]; exact cache
    exact ⟨⟨⟨⟨⟨⟨⟨rooted,logical,⟨links,pos,count⟩,rfl⟩,rank⟩,⟨d,shortest,fields⟩⟩,
      ⟨reference,valid,related⟩⟩,boundary⟩,cached⟩,treeBank,rfl⟩
  · have sum : (fun seed => units (call seed))=(fun seed => units (body seed)+units (tail seed)+128) := by
      funext seed
      rw [executed seed]
      exact Nat.add_zero _
    change PaperAffineHash.mean (fun seed => units (call seed))≤_
    rw [sum,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,
      Nat.mul_comm (PaperAffineHash.samples width) 128,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add_right (Nat.add_le_add previous paid) _

end DynamicLexBFS.PaperWholeSpaceActivePublish
