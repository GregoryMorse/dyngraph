module
public import PaperInitialDiscoverySeed
public import PaperActiveSuffixEntry

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 initializer / LEX:extra:setup, thm:correct and thm:complexity.
Start from newly constructed root dictionaries, then perform actual outgoing
reads and discovery in the computed search order. The paper's input graph
derives all pivot readiness and visit/word bounds. This is the tree phase
of the frozen whole-initializer package, not its final acceptance. -/
namespace DynamicLexBFS.PaperInitialDiscoveryMean
open History Completion ActualDistances IndexedCost PaperTreeWordState PaperTreeCallGrowth PaperVerifierMeter

attribute [local irreducible] PaperInitialDiscoverySeed.execute PaperInitialDiscoveryRun.run

def execute {width : Nat} (bits r : Nat) (order : List Nat) (outgoing : PaperRowWordModel.Native)
    (fresh : PaperHashChain.Table) (seed : PaperAffineHash.Seed width) (graph : PaperLinearDictionary.State) :
    Result PaperInitialDiscoveryRun.State :=
  let begun := PaperInitialDiscoverySeed.execute bits r fresh seed
  let built := PaperInitialDiscoveryRun.run bits r outgoing order seed ⟨begun.value,graph⟩
  ⟨built.value,units begun+units built+128,0⟩

theorem correct_mean {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (rooted : RootedOrder E r V order)
    (gr : List PaperHashBuckets.Entry) (gc : PaperLinearCursor.Cursor) (fresh : PaperHashChain.Table)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (gd : ∀ seed,PaperLinearDictionary.Model seed (old seed) gr) (gcur : ∀ seed,(old seed).cursor=gc)
    (graphRep : PaperRowWordModel.Rep bits gr graph.outgoing) (graphClosed : PaperRowWordModel.Closed bits graph.outgoing)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (labels : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (dictionaryRoom : 32*PaperInitialSearchFacts.volume graph V+2<2^(width-2))
    (graphRoom : gr.length+2<2^(width-2)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let tree := (PaperInitialTree.create r succ order).value
    ∃ records cursors graphCursor,
      records.children.length≤32*PaperInitialSearchFacts.volume graph V ∧
      records.roots.length≤32*PaperInitialSearchFacts.volume graph V ∧
      records.scalar.length≤32*PaperInitialSearchFacts.volume graph V+2 ∧
      Closed bits tree (fun _ => false) (fun _ => false) (fun _ => none) ∧
      CircularTree.Related r tree (VirtualTreeInit.create r succ order).1 ∧
      (∀ seed,Post bits seed records cursors
          (execute bits r order (PaperRowWordModel.native graph.outgoing) fresh seed (old seed)).value.tree tree
          (fun _ => false) (fun _ => false) (fun _ => none) ∧
        PaperLinearDictionary.Model seed
          (execute bits r order (PaperRowWordModel.native graph.outgoing) fresh seed (old seed)).value.outgoing gr ∧
        (execute bits r order (PaperRowWordModel.native graph.outgoing) fresh seed (old seed)).value.outgoing.cursor=graphCursor) ∧
      PaperAffineHash.mean (fun seed => units
        (execute bits r order (PaperRowWordModel.native graph.outgoing) fresh seed (old seed)))≤
        1073741824*PaperInitialSearchFacts.volume graph V*PaperAffineHash.samples width := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let B := PaperInitialSearchFacts.volume graph V
  have closed:=PaperGraphSupport.support_closed E V support
  have subset : order⊆V := fun v member => reachable_in E r V closed root v ((rooted.2.2.1 v).mpr member)
  have lengthBound:=rooted.2.1.length_le_of_subset subset
  have massBound:=AuxMass.mass_subset (fun p => (succ p).length) order V rooted.2.1 subset
  have volume : mass (fun p => (succ p).length) order+order.length+1≤B := by
    dsimp only [succ] at massBound ⊢
    unfold B PaperInitialSearchFacts.volume PaperLexCore.initialWork
    omega
  have positive : 1≤B := PaperInitialSearchFacts.positive graph V
  have word : 2*(16*B+64)<2^bits := wordRoom
  have rBound:=PaperMemberWordModel.vertex_bound bits r (labels r root)
  have orderLabels : ∀ p,p∈order → p<2^bits :=
    fun p member => PaperMemberWordModel.vertex_bound bits p (labels p (subset member))
  have edgeLabels : ∀ p w,w∈succ p → w<2^bits := fun p w member =>
    PaperMemberWordModel.vertex_bound bits w (PaperInitialSearchFacts.neighbor_labels bits E graph V hg support labels p w member)
  obtain ⟨d,zero,shortest,_,_⟩ := rooted_distances E r V order root unique rooted
  have levels : ∀ p,p∈order → d p+1<2^bits := by
    intro p member
    have bound:=PaperActiveSuffixEntry.shortest_bound E r V order d root unique rooted shortest p member
    omega
  obtain ⟨initialRecords,initialCursors,childEmpty,rootEmpty,scalarSize,initialClosed,initialPost,initialMean⟩ :=
    PaperInitialDiscoverySeed.correct_mean (width:=width) bits r fresh hw hb rBound (by omega)
  let begun := fun (seed : PaperAffineHash.Seed width) => PaperInitialDiscoverySeed.execute bits r fresh seed
  let started := fun (seed : PaperAffineHash.Seed width) => (⟨(begun seed).value,old seed⟩ : PaperInitialDiscoveryRun.State)
  have rootTree := CircularTree.initial_refines (α:=Nat) r
  have rootValid := (VirtualTree.initial_correct_cost (α:=Nat) r).1
  have parents : VirtualTree.parent r (VirtualTree.initial r).1=ParentState.first E r [] := by
    funext v;simp [VirtualTree.initial,VirtualTree.parent,ParentState.first]
  have settled : SettledLevels.Ready r (VirtualTree.parent r (VirtualTree.initial r).1)
      (VirtualTree.fields r (VirtualTree.initial r).1) d := by
    refine ⟨rootValid.root_level,?_⟩
    intro v p found
    rw [parents] at found
    simp [ParentState.first] at found
  have initialRoom : Room width initialRecords (32*mass (fun p => (succ p).length) order) := by
    refine ⟨?_,?_,?_⟩
    · rw [childEmpty];simp only [List.length_nil];omega
    · rw [rootEmpty];simp only [List.length_nil];omega
    · omega
  have actual := PaperInitialDiscoveryRun.correct_mean (width:=width) bits r E V [] order graph hg
    (CircularTree.initial r).1 (VirtualTree.initial r).1 d initialRecords initialCursors gr gc started
    (fun seed => (initialPost seed).dictionaries) (fun seed => (initialPost seed).control)
    (fun seed => (initialPost seed).native) gd gcur
    (initialPost (PaperAffineHash.sample width 0 0)).represented initialClosed rootTree.1 rootValid
    (VirtualDiscovery.initial_real r) root unique rooted shortest parents settled graphRep graphClosed hw hb rBound
    orderLabels edgeLabels levels
    (by change 0+4*mass (fun p => (succ p).length) order+4<2^bits;omega)
    (by change 0+2*mass (fun p => (succ p).length) order+2<2^bits;omega) initialRoom graphRoom
  obtain ⟨records,cursors,graphCursor,growth,finalClosed,related,post,mean⟩ := actual
  have treeEq : (PaperInitialTree.create r succ order).value=
      (PaperInitialTree.run r succ order (CircularTree.initial r).1).value := by
    simp only [PaperInitialTree.create,(PaperInitialTree.initial_refines r).1]
  have referenceEq : (VirtualTreeInit.create r succ order).1=
      (VirtualDiscoveryRun.run r succ order (VirtualTree.initial r).1).1 := rfl
  refine ⟨records,cursors,graphCursor,?_,?_,?_,?_,?_,?_,?_⟩
  · have bound : records.children.length≤initialRecords.children.length+32*mass (fun p => (succ p).length) order := growth.children
    rw [childEmpty] at bound
    simp only [List.length_nil,Nat.zero_add] at bound
    change records.children.length≤32*B
    omega
  · have bound : records.roots.length≤initialRecords.roots.length+32*mass (fun p => (succ p).length) order := growth.roots
    rw [rootEmpty] at bound
    simp only [List.length_nil,Nat.zero_add] at bound
    change records.roots.length≤32*B
    omega
  · have bound : records.scalar.length≤initialRecords.scalar.length+32*mass (fun p => (succ p).length) order := growth.scalar
    change records.scalar.length≤32*B+2
    omega
  · rw [treeEq];exact finalClosed
  · rw [treeEq,referenceEq];exact related
  · intro seed;rw [treeEq];exact post seed
  · have equal : (fun seed => units (execute bits r order (PaperRowWordModel.native graph.outgoing) fresh seed (old seed)))=
        (fun seed => units (begun seed)+units (PaperInitialDiscoveryRun.run bits r
          (PaperRowWordModel.native graph.outgoing) order seed (started seed))+128) := by rfl
    rw [equal,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add initialMean mean) _) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
    apply Nat.mul_le_mul_right
    change 2097152+536870912*(mass (fun p => (succ p).length) order+order.length+1)+128≤1073741824*B
    omega

theorem computed_mean {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat) (V : List Nat)
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (gr : List PaperHashBuckets.Entry) (gc : PaperLinearCursor.Cursor) (fresh : PaperHashChain.Table)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (gd : ∀ seed,PaperLinearDictionary.Model seed (old seed) gr) (gcur : ∀ seed,(old seed).cursor=gc)
    (graphRep : PaperRowWordModel.Rep bits gr graph.outgoing) (graphClosed : PaperRowWordModel.Closed bits graph.outgoing)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (labels : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (dictionaryRoom : 32*PaperInitialSearchFacts.volume graph V+2<2^(width-2))
    (graphRoom : gr.length+2<2^(width-2)) :
    let searched := InitialSearch.search (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r V
    let tree := (PaperInitialTree.create r (PaperFirstHitPass.neighbors graph.outgoing) searched.suffix).value
    ∃ records cursors graphCursor,
      Closed bits tree (fun _ => false) (fun _ => false) (fun _ => none) ∧
      (∀ seed,Post bits seed records cursors
          (execute bits r searched.suffix (PaperRowWordModel.native graph.outgoing) fresh seed (old seed)).value.tree tree
          (fun _ => false) (fun _ => false) (fun _ => none) ∧
        PaperLinearDictionary.Model seed
          (execute bits r searched.suffix (PaperRowWordModel.native graph.outgoing) fresh seed (old seed)).value.outgoing gr ∧
        (execute bits r searched.suffix (PaperRowWordModel.native graph.outgoing) fresh seed (old seed)).value.outgoing.cursor=graphCursor) ∧
      PaperAffineHash.mean (fun seed => units
        (execute bits r searched.suffix (PaperRowWordModel.native graph.outgoing) fresh seed (old seed)))≤
        1073741824*PaperInitialSearchFacts.volume graph V*PaperAffineHash.samples width := by
  have search:=PaperInitialSearchFacts.semantic E r V graph hg support root unique
  obtain ⟨records,cursors,graphCursor,_,_,_,closed,_,post,mean⟩ :=
    correct_mean bits E r V _ graph hg support root unique search.1 gr gc fresh old gd gcur graphRep graphClosed
      hw hb labels wordRoom dictionaryRoom graphRoom
  exact ⟨records,cursors,graphCursor,closed,post,mean⟩

end DynamicLexBFS.PaperInitialDiscoveryMean
