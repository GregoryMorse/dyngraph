module
public import PaperFirstHitRowWord

private theorem suffixReadAllowance (n : Nat) :
    2097152*(n+1)+128≤4194304*(n+1) := by omega

private theorem suffixRowAllowance (n : Nat) :
    1073741824*(n+1)+128≤2147483648*(n+1) := by omega

@[expose] public section

namespace DynamicLexBFS.PaperFirstHitSuffixState
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperTreeCallGrowth

structure State where
  replay : PaperFirstHitWordState.State
  graph : PaperLinearDictionary.State
  graphNative : PaperRowWordModel.Native

structure Post {width : Nat} (bits : Nat) (seed : PaperAffineHash.Seed width)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions : List Entry)
    (graphRecords : List Entry) (gc : Cursor) (out : State) (logicalGraph : CircularIndex.State Nat Nat)
    (tree : CircularTree.State Nat) (marked hit : Nat → Bool) (bounds : Nat → Option Nat) : Prop where
  replay : PaperFirstHitWordState.Post bits seed records c pc positions out.replay tree marked hit bounds
  graph : PaperLinearDictionary.Model seed out.graph graphRecords
  graph_control : out.graph.cursor=gc
  graph_native : out.graphNative=PaperRowWordModel.native logicalGraph

def withReplay (old : State) (replay : PaperFirstHitWordState.State) : State := ⟨replay,old.graph,old.graphNative⟩

def mark {width : Nat} (bits : Nat) (visit flag : Bool) (p : Nat) (seed : PaperAffineHash.Seed width) (old : State) :
    PaperVerifierMeter.Result State :=
  let out := PaperFirstHitFlagsWord.mark bits visit flag p seed old.replay
  ⟨withReplay old out.value,PaperVerifierMeter.units out+128,0⟩

theorem mark_correct_mean {width : Nat} (bits : Nat) (visit flag : Bool) (p : Nat)
    (graph : CircularIndex.State Nat Nat) (tree : CircularTree.State Nat)
    (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions graphRecords : List Entry) (gc : Cursor)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph tree marked hit bounds)
    (hc : PaperTreeWordState.Closed bits tree marked hit bounds)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hp : p<2^bits) (hroom : Room width records 1) :
    ∃ nextRecords nc,
      Growth records nextRecords 1 ∧
      PaperTreeWordState.Closed bits tree (PaperFirstHitFlagsWord.nextMarked visit flag marked p)
        (PaperFirstHitFlagsWord.nextHit visit flag hit p) bounds ∧
      (∀ seed,Post bits seed nextRecords nc pc positions graphRecords gc (mark bits visit flag p seed (old seed)).value
        graph tree (PaperFirstHitFlagsWord.nextMarked visit flag marked p) (PaperFirstHitFlagsWord.nextHit visit flag hit p) bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (mark bits visit flag p seed (old seed)))≤
        8388608*PaperAffineHash.samples width := by
  have hs := PaperFirstHitFlagsWord.mark_correct_mean bits visit flag p tree marked hit bounds records c pc positions
    (fun seed => (old seed).replay) (fun seed => (hold seed).replay) hc hw hb hp hroom
  obtain ⟨nr,nc,growth,closed,post,mean⟩ := hs
  refine ⟨nr,nc,growth,closed,?_,?_⟩
  · intro seed;exact ⟨post seed,(hold seed).graph,(hold seed).graph_control,(hold seed).graph_native⟩
  · have he : (fun seed => PaperVerifierMeter.units (mark bits visit flag p seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (PaperFirstHitFlagsWord.mark bits visit flag p seed (old seed).replay)+128) := by
      funext seed;exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add mean (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by decide : 4194304+128≤8388608)

def read {width : Nat} (bits p : Nat) (seed : PaperAffineHash.Seed width) (old : State) :
    PaperVerifierMeter.Result (List Nat×State) :=
  let out := run seed (PaperRowReadWord.program width bits p old.graphNative) old.graph
  ⟨(out.value.1,⟨old.replay,out.value.2,old.graphNative⟩),PaperVerifierMeter.units out+128,0⟩

theorem read_correct_mean {width : Nat} (bits p : Nat)
    (graph : CircularIndex.State Nat Nat) (rows : Nat → List Nat) (tree : CircularTree.State Nat)
    (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions graphRecords : List Entry) (gc : Cursor)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph tree marked hit bounds)
    (hm : PaperRowWordModel.Rep bits graphRecords graph) (hc : PaperRowWordModel.Closed bits graph)
    (hg : CircularIndex.Model graph rows) (hw : 2*bits+2≤width) (hp : p<2^bits)
    (hroom : graphRecords.length+2<2^(width-2)) :
    ∃ ngc,
      (∀ seed,Post bits seed records c pc positions graphRecords ngc (read bits p seed (old seed)).value.2
        graph tree marked hit bounds ∧ (read bits p seed (old seed)).value.1=(PaperGraphRead.row graph p).value) ∧
      (∀ v,v∈(PaperGraphRead.row graph p).value → v<2^bits) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (read bits p seed (old seed)))≤
        4194304*((PaperGraphRead.row graph p).value.length+1)*PaperAffineHash.samples width := by
  let client := PaperRowReadWord.program width bits p (PaperRowWordModel.native graph)
  let spec := meaning client gc graphRecords
  have hs := PaperRowReadWord.correct bits p graphRecords graph rows gc hm hc hg hw hp
  have hd := PaperRequestMean.correct_mean (by omega : 2≤width) client (fun seed => (old seed).graph) gc graphRecords
    (fun seed => (hold seed).graph) (fun seed => (hold seed).graph_control)
    (by change graphRecords.length+spec.calls<2^(width-2);rw [hs.calls];exact hroom)
  have execution : ∀ seed,read bits p seed (old seed)=
      ⟨((run seed client (old seed).graph).value.1,⟨(old seed).replay,(run seed client (old seed).graph).value.2,(old seed).graphNative⟩),
        PaperVerifierMeter.units (run seed client (old seed).graph)+128,0⟩ := by
    intro seed;unfold read;rw [(hold seed).graph_native]
  refine ⟨spec.cursor,?_,?_,?_⟩
  · intro seed
    have dict := (hd.1 seed).1
    rw [hs.records] at dict
    rw [execution seed]
    exact ⟨⟨(hold seed).replay,dict,(hd.1 seed).2.2,(hold seed).graph_native⟩,(hd.1 seed).2.1.trans hs.answer⟩
  · simpa only [hs.answer] using hs.values
  · have he : (fun seed => PaperVerifierMeter.units (read bits p seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (run seed client (old seed).graph)+128) := by
      funext seed;rw [execution seed];exact Nat.add_zero _
    have hb : spec.words+262144*(spec.calls+1)≤2097152*((PaperGraphRead.row graph p).value.length+1) := by
      have h1 : spec.words≤1048576*((PaperGraphRead.row graph p).value.length+1) := hs.words
      have h2 : spec.calls=2 := hs.calls
      rw [h2];omega
    have mean := Nat.le_trans hd.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add mean (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width)
      (suffixReadAllowance (PaperGraphRead.row graph p).value.length)

def row {width : Nat} (bits r T p : Nat) (xs : List Nat) (seed : PaperAffineHash.Seed width) (old : State) :
    PaperVerifierMeter.Result State :=
  let out := PaperFirstHitRowWord.row bits r T p xs seed old.replay
  ⟨withReplay old out.value,PaperVerifierMeter.units out+128,0⟩

theorem row_correct_mean {width : Nat} (bits r T p : Nat) (xs : List Nat)
    (graph : CircularIndex.State Nat Nat) (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat)
    (position : PositionStore.Store Nat) (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions graphRecords : List Entry) (gc : Cursor)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph tree marked hit bounds)
    (hm : PaperPositionWordModel.Rep bits positions position) (hc : PaperTreeWordState.Closed bits tree marked hit bounds)
    (hr : CircularTree.Related r tree reference) (htree : VirtualTree.Model r reference)
    (hseen : PaperPrefixView.view position T marked p=true) (hpr : p≠r)
    (hcut : PrefixVisited.prefixFlag position T r=true) (hactive : reference.present p=true)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hp : p<2^bits) (ht : T<2^width)
    (hx : ∀ v,v∈xs → v<2^bits)
    (hnextChild : tree.children.nextId+4*xs.length<2^bits) (hnextRoot : tree.roots.nextId+2*xs.length<2^bits)
    (hlevel : (tree.level p).getD 0+1<2^bits) (hroom : Room width records (40*xs.length+1))
    (proom : positions.length+1<2^(width-2)) :
    let changed := PaperFirstHitRowSource.row r position T marked hit p xs tree
    ∃ nr nc npc,
      Growth records nr (40*xs.length) ∧ PaperTreeWordState.Closed bits changed.tree marked changed.hit bounds ∧
      PaperFirstHitRowSource.RowCorrect r position T marked hit p xs tree reference ∧
      changed.tree.level p=tree.level p ∧
      (∀ seed,Post bits seed nr nc npc positions graphRecords gc (row bits r T p xs seed (old seed)).value
        graph changed.tree marked changed.hit bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (row bits r T p xs seed (old seed)))≤
        2147483648*(xs.length+1)*PaperAffineHash.samples width := by
  have hs := PaperFirstHitRowWord.correct_mean bits r T p xs tree reference position marked hit bounds records c pc positions
    (fun seed => (old seed).replay) (fun seed => (hold seed).replay) hm hc hr htree hseen hpr hcut hactive
    hw hb hroot hp ht hx hnextChild hnextRoot hlevel hroom proom
  obtain ⟨nr,nc,npc,growth,closed,semantic,level,post,mean⟩ := hs
  refine ⟨nr,nc,npc,growth,closed,semantic,level,?_,?_⟩
  · intro seed;exact ⟨post seed,(hold seed).graph,(hold seed).graph_control,(hold seed).graph_native⟩
  · have he : (fun seed => PaperVerifierMeter.units (row bits r T p xs seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (PaperFirstHitRowWord.row bits r T p xs seed (old seed).replay)+128) := by
      funext seed;exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add mean (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (suffixRowAllowance xs.length)

end DynamicLexBFS.PaperFirstHitSuffixState
