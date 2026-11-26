module
public import PaperInitialDiscoveryRow
public import PaperInitialSearchFacts

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 initializer: the actual outgoing dictionary/linked-row read feeds
discovery on its returned vertex list. The computed rooted order derives
pivot presence. All rows and repeated/failed presence tests are paid. -/
namespace DynamicLexBFS.PaperInitialDiscoveryRun
open History Completion ActualDistances IndexedCost PaperTreeWordState PaperTreeCallGrowth PaperVerifierMeter

attribute [local irreducible] PaperRequestProgram.run PaperInitialDiscoveryRow.run

structure State where
  tree : PaperTreeWordState.State
  outgoing : PaperLinearDictionary.State

def run {width : Nat} (bits r : Nat) (outgoing : PaperRowWordModel.Native) :
    List Nat → PaperAffineHash.Seed width → State → Result State
  | [],_,old => ⟨old,64,0⟩
  | p::rest,seed,old =>
    let neighbors := PaperRequestProgram.run seed (PaperRowReadWord.program width bits p outgoing) old.outgoing
    let built := PaperInitialDiscoveryRow.run bits r p neighbors.value.1 seed old.tree.tables old.tree.side
    let tail := run bits r outgoing rest seed ⟨built.value,neighbors.value.2⟩
    ⟨tail.value,units neighbors+units built+units tail+128,0⟩

theorem correct_mean {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V pre suffix : List Nat)
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat) (d : Nat → Nat)
    (records : Records) (c : Cursors) (gr : List PaperHashBuckets.Entry) (gc : PaperLinearCursor.Cursor)
    (old : PaperAffineHash.Seed width → State)
    (hd : ∀ seed,Model seed (old seed).tree.tables records) (hcur : ∀ seed,Control (old seed).tree.tables c)
    (native : ∀ seed,(old seed).tree.side=PaperTreeWordState.native tree)
    (gd : ∀ seed,PaperLinearDictionary.Model seed (old seed).outgoing gr)
    (gcur : ∀ seed,(old seed).outgoing.cursor=gc)
    (hm : Rep bits records tree (fun _ => false) (fun _ => false) (fun _ => none))
    (hc : Closed bits tree (fun _ => false) (fun _ => false) (fun _ => none))
    (related : CircularTree.Related r tree reference) (valid : VirtualTree.Model r reference)
    (real : VirtualDiscovery.Real r reference)
    (root : r∈V) (unique : V.Nodup) (order : RootedOrder E r V (pre++suffix))
    (distance : ShortestOn E r (pre++suffix) d)
    (parents : VirtualTree.parent r reference=ParentState.first E r pre)
    (settled : SettledLevels.Ready r (VirtualTree.parent r reference) (VirtualTree.fields r reference) d)
    (graphRep : PaperRowWordModel.Rep bits gr graph.outgoing) (graphClosed : PaperRowWordModel.Closed bits graph.outgoing)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits)
    (labels : ∀ p,p∈suffix → p<2^bits)
    (edgeLabels : ∀ p w,w∈PaperFirstHitPass.neighbors graph.outgoing p → w<2^bits)
    (levels : ∀ p,p∈suffix → d p+1<2^bits)
    (nextChild : tree.children.nextId+4*mass (fun p => (PaperFirstHitPass.neighbors graph.outgoing p).length) suffix+4<2^bits)
    (nextRoot : tree.roots.nextId+2*mass (fun p => (PaperFirstHitPass.neighbors graph.outgoing p).length) suffix+2<2^bits)
    (room : Room width records (32*mass (fun p => (PaperFirstHitPass.neighbors graph.outgoing p).length) suffix))
    (graphRoom : gr.length+2<2^(width-2)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let changed := (PaperInitialTree.run r succ suffix tree).value
    let nextReference := (VirtualDiscoveryRun.run r succ suffix reference).1
    ∃ nextRecords nextCursors nextGraphCursor,
      Growth records nextRecords (32*mass (fun p => (succ p).length) suffix) ∧
      Closed bits changed (fun _ => false) (fun _ => false) (fun _ => none) ∧
      CircularTree.Related r changed nextReference ∧
      (∀ seed,Post bits seed nextRecords nextCursors
          (run bits r (PaperRowWordModel.native graph.outgoing) suffix seed (old seed)).value.tree changed
          (fun _ => false) (fun _ => false) (fun _ => none) ∧
        PaperLinearDictionary.Model seed
          (run bits r (PaperRowWordModel.native graph.outgoing) suffix seed (old seed)).value.outgoing gr ∧
        (run bits r (PaperRowWordModel.native graph.outgoing) suffix seed (old seed)).value.outgoing.cursor=nextGraphCursor) ∧
      PaperAffineHash.mean (fun seed => units (run bits r (PaperRowWordModel.native graph.outgoing) suffix seed (old seed)))≤
        536870912*(mass (fun p => (succ p).length) suffix+suffix.length+1)*PaperAffineHash.samples width := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  have inputs:=PaperGraphRead.row_inputs graph E hg
  obtain ⟨rows,rowModel,_⟩ := hg.1
  induction suffix generalizing pre tree reference records c gc old with
  | nil =>
    refine ⟨records,c,gc,⟨by simp [mass],by simp [mass],by simp [mass]⟩,hc,related,?_,?_⟩
    · intro seed
      exact ⟨⟨hd seed,hcur seed,hm,native seed⟩,gd seed,gcur seed⟩
    · change PaperAffineHash.mean (fun _ : PaperAffineHash.Seed width => 64)≤_
      rw [PaperAffineHash.mean_constant,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (by decide : 64≤536870912*(0+0+1))
  | cons p rest ih =>
    let client := PaperRowReadWord.program width bits p (PaperRowWordModel.native graph.outgoing)
    let view := PaperRequestProgram.meaning client gc gr
    let scanned := fun seed => PaperRequestProgram.run seed client (old seed).outgoing
    have rowMean:=PaperRowReadWord.mean (width:=width) bits p gr graph.outgoing rows gc
      (fun seed => (old seed).outgoing) gd gcur graphRep graphClosed rowModel (by omega)
      (labels p List.mem_cons_self) graphRoom
    have rowControl:=PaperRequestMean.correct_mean (by omega : 2≤width) client
      (fun seed => (old seed).outgoing) gc gr gd gcur (by rw [rowMean.1.calls];exact graphRoom)
    have rowReply : ∀ seed,(scanned seed).value.1=succ p := fun seed => (rowMean.2.1 seed).2
    have popped:=VirtualDiscoveryGraph.popped_level E r p V pre rest reference d order distance parents settled
    have present := (valid.level_present p).mp ⟨d p,popped⟩
    have scalar : (tree.level p).getD 0+1<2^bits := by
      rw [congrFun related.level p,popped]
      exact levels p List.mem_cons_self
    have rowRoom : Room width records (32*(succ p).length) := room_mono records
      (by change 32*(succ p).length≤32*((succ p).length+mass (fun q => (succ q).length) rest);omega) room
    obtain ⟨nr,nc,growth,closed,rel,model,reality,post,mean⟩ :=
      PaperInitialDiscoveryRow.correct_mean (width:=width) bits r p (succ p) tree reference
        (fun _ => false) (fun _ => false) (fun _ => none) records c (fun seed => (old seed).tree.tables)
        hd hcur hm hc related valid real present hw hb hroot (labels p List.mem_cons_self) (edgeLabels p)
        (by change tree.children.nextId+4*((succ p).length+mass (fun q => (succ q).length) rest)+4<2^bits at nextChild;omega)
        (by change tree.roots.nextId+2*((succ p).length+mass (fun q => (succ q).length) rest)+2<2^bits at nextRoot;omega)
        scalar rowRoom
    let next := (PaperInitialTree.row r p (succ p) tree).value
    let refNext := (VirtualDiscoveryRow.run r p (succ p) reference).1
    let built := fun seed => PaperInitialDiscoveryRow.run bits r p (succ p) seed (old seed).tree.tables
      (PaperTreeWordState.native tree)
    let updated := fun seed => (⟨(built seed).value,(scanned seed).value.2⟩ : State)
    have semantic:=VirtualDiscoveryGraph.row_correct_cost E r p V pre rest (succ p) reference d root unique
      order distance valid real parents settled (inputs.1 p)
    have counters:=PaperInitialDiscoveryRow.frontier r p (succ p) tree
    have tailRoom : Room width nr (32*mass (fun q => (succ q).length) rest) := room_after records nr growth
      (by change Room width records (32*((succ p).length+mass (fun q => (succ q).length) rest)) at room
          simpa only [Nat.mul_add] using room)
    have nextChild' : next.children.nextId+4*mass (fun q => (succ q).length) rest+4<2^bits := by
      have bound:=counters.1
      change next.children.nextId≤tree.children.nextId+4*(succ p).length at bound
      change tree.children.nextId+4*((succ p).length+mass (fun q => (succ q).length) rest)+4<2^bits at nextChild
      omega
    have nextRoot' : next.roots.nextId+2*mass (fun q => (succ q).length) rest+2<2^bits := by
      have bound:=counters.2
      change next.roots.nextId≤tree.roots.nextId+2*(succ p).length at bound
      change tree.roots.nextId+2*((succ p).length+mass (fun q => (succ q).length) rest)+2<2^bits at nextRoot
      omega
    have order' : RootedOrder E r V ((pre++[p])++rest) := by
      simpa only [List.append_assoc,List.singleton_append] using order
    have distance' : ShortestOn E r ((pre++[p])++rest) d := by
      simpa only [List.append_assoc,List.singleton_append] using distance
    obtain ⟨lastRecords,lastCursors,lastGraphCursor,lastGrowth,lastClosed,lastRel,lastPost,lastMean⟩ :=
      ih (pre++[p]) next refNext nr nc view.cursor updated
        (fun seed => (post seed).dictionaries) (fun seed => (post seed).control) (fun seed => (post seed).native)
        (fun seed => (rowMean.2.1 seed).1) (fun seed => (rowControl.1 seed).2.2)
        (post (PaperAffineHash.sample width 0 0)).represented closed rel model reality order' distance'
        semantic.2.2.1 semantic.2.2.2.1
        (fun q member => labels q (List.mem_cons_of_mem _ member))
        (fun q member => levels q (List.mem_cons_of_mem _ member)) nextChild' nextRoot' tailRoom
    have joined:=PaperTreeControllerSource.growth_add records nr lastRecords growth lastGrowth
    have joinedGrowth : Growth records lastRecords (32*mass (fun q => (succ q).length) (p::rest)) := by
      simpa only [mass,Nat.mul_add] using joined
    let tail := fun seed => run bits r (PaperRowWordModel.native graph.outgoing) rest seed (updated seed)
    have execution : ∀ seed,run bits r (PaperRowWordModel.native graph.outgoing) (p::rest) seed (old seed)=
        ⟨(tail seed).value,units (scanned seed)+units (built seed)+units (tail seed)+128,0⟩ := by
      intro seed
      unfold run
      dsimp only
      rw [rowReply seed,native seed]
      all_goals rfl
    refine ⟨lastRecords,lastCursors,lastGraphCursor,joinedGrowth,lastClosed,lastRel,?_,?_⟩
    · intro seed;rw [execution seed];exact lastPost seed
    · have equal : (fun seed => units (run bits r (PaperRowWordModel.native graph.outgoing) (p::rest) seed (old seed)))=
          (fun seed => units (scanned seed)+units (built seed)+units (tail seed)+128) := by
        funext seed;rw [execution seed];rfl
      rw [equal,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add rowMean.2.2 mean) lastMean) _) ?_
      rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
      apply Nat.mul_le_mul_right
      simp only [mass,List.length_cons]
      change 2097152*((succ p).length+1)+268435456*((succ p).length+1)+
        536870912*(mass (fun q => (succ q).length) rest+rest.length+1)+128≤
        536870912*((succ p).length+mass (fun q => (succ q).length) rest+(rest.length+1)+1)
      omega

end DynamicLexBFS.PaperInitialDiscoveryRun
