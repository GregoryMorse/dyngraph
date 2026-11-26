module
public import PaperWholeSpaceEntryInvariant
public import PaperWholeSpaceInitialIndex
public import PaperWholeSpaceHistoryAlignment

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1400000

/-! D4.2 / LEX:extra:setup and LEX:thm:correct/complexity. The paid tree,
rank, order and boundary clients use the order and dictionaries from the
release-aware initialized search and index installation. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialSearch
open Completion History ActualDistances PaperBankProgram PaperVerifierMeter PaperHashBuckets PaperHashChain
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish PaperWholeSpaceDoneInventory PaperWholeSpaceGraphInventory

def publish {width : Nat} (bits r : Nat) (V : List Nat) (outgoing incoming : PaperRowWordModel.Native)
    (fresh : Table) (seed : PaperAffineHash.Seed width) (first : Result InitialIndex) : Result PaperInitializerMean.Output :=
  let source := first.value
  let order := source.order
  let discovered := PaperInitialDiscoveryMean.execute bits r order outgoing fresh seed (source.banks .outgoing)
  let level := PaperInitializerMean.boundary bits r order seed discovered.value.tree.tables.scalar
  let linked := PaperActiveOrder.append (IndexedLinks.empty none) order
  let ranked := PaperOuterModel.rankWrite (fun _ => none) 1 order
  let counted := PaperRecordingRecord.count order
  let registered := PaperRecordingRecord.count V
  let banks := PaperBankProgram.put source.banks .outgoing discovered.value.outgoing
  let tree : PaperTreeWordState.State :=
    {discovered.value.tree with tables := {discovered.value.tree.tables with scalar := level.value.2}}
  ⟨⟨order,⟨banks,tree,source.position,outgoing,incoming⟩,linked.value,ranked.value,level.value.1,
    counted.value,registered.value,source.nextNode,source.nextSlot,source.tip⟩,
    units first+units discovered+units level+units linked+units ranked+units counted+units registered+512,0⟩

def initialize_all {width : Nat} (bits r : Nat) (V : List Nat) (outgoing incoming : PaperRowWordModel.Native)
    (fresh : Table) (seed : PaperAffineHash.Seed width) (old : Stores) : Result PaperInitializerMean.Output :=
  publish bits r V outgoing incoming fresh seed (initialize_index bits r V outgoing incoming fresh seed old)

attribute [local irreducible] PaperInitialDiscoveryMean.execute PaperInitializerMean.boundary

theorem publish_with_agreement {width : Nat} (bits r : Nat) (V order : List Nat) (E : Nat → Nat → Bool)
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup) (rooted : RootedOrder E r V order)
    (machine : LeafMachine.State Nat) (tip : Nat)
    (logical : LeafMachine.Model machine order (History.run E 1 order (Size.initial r V)))
    (cache : PaperStoredRegistration.Cache machine tip) (records : Records) (cursors : Cursors)
    (pr : List Entry) (pc : PaperLinearCursor.Cursor) (fresh : Table)
    (stored : ∃ live,StoredRep bits records machine graph live) (inventory : CertificateInventory bits V records machine)
    (scratch : PaperWholeSpaceScratch.Empty bits (records .certificate)) (doneKeys : OnlyDone bits (records .done))
    (position : PaperPositionWordModel.Rep bits pr (GlobalOrder.create order).1.position)
    (posKeys : OnlyDone bits pr) (posCount : pr.length≤order.length)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (outKeys : OnlyRows bits V (records .outgoing)) (inKeys : OnlyRows bits V (records .incoming))
    (first : PaperAffineHash.Seed width → Result InitialIndex)
    (hold : ∀ seed, Models seed (first seed).value.banks records cursors ∧
      PaperLinearDictionary.Model seed (first seed).value.position pr ∧ (first seed).value.position.cursor=pc ∧
      (first seed).value.order=order ∧ (first seed).value.nextNode=machine.base.certificate.next ∧
      (first seed).value.nextSlot=machine.base.nextSlot ∧ (first seed).value.tip=tip)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (labels : ∀ v∈V,PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (dictionaryRoom : 32768*PaperInitialSearchFacts.volume graph V<2^(width-2))
    (graphRoom : (records .outgoing).length+2<2^(width-2))
    (work : Nat) (spent : PaperAffineHash.mean (fun seed => units (first seed))≤work*PaperAffineHash.samples width) :
    let call := fun seed => publish bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      fresh seed (first seed)
    ∃ (state : PaperGrowingStored.State Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (nc : Cursors),
      state.graph=graph ∧
      PaperWholeSpaceEntry.Invariant bits E r V order state records pr (fun _ => none) ∧
      (∀ seed, PaperRawEntryModel.Represented bits seed tr tc pr pc records nc
        (PaperRawEntryProgram.fromInitializer (call seed).value) state (fun _ => none) ∧ (call seed).value.order=order) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        (work+2147483648*PaperInitialSearchFacts.volume graph V)*PaperAffineHash.samples width ∧
      tr.children.length≤32*PaperInitialSearchFacts.volume graph V+2 ∧
      tr.roots.length≤32*PaperInitialSearchFacts.volume graph V+2 ∧
      tr.scalar.length≤32*PaperInitialSearchFacts.volume graph V+2 ∧
      let ref := PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing)
        (PaperFirstHitPass.neighbors graph.incoming) r V
      order=ref.suffix → tip=ref.state.tip →
      PaperWholeSpaceStoredFinish.Common machine ref.state.base.base.base.core.machine →
      PaperWholeSpaceHistoryAlignment.Aligned state ⟨graph,ref.state⟩ := by
  let B := PaperInitialSearchFacts.volume graph V
  let outgoing := PaperRowWordModel.native graph.outgoing
  let incoming := PaperRowWordModel.native graph.incoming
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let tree := (PaperInitialTree.create r succ order).value
  have countB : V.length+1≤B := PaperInitialSearchFacts.count_bound graph V
  have positive : 1≤B := PaperInitialSearchFacts.positive graph V
  have closed := PaperGraphSupport.support_closed E V support
  have included : order⊆V := fun v hv => reachable_in E r V closed root v ((rooted.2.2.1 v).mpr hv)
  have length := rooted.2.1.length_le_of_subset included
  have labelOrder (v) (hv : v∈order) : v<2^bits := PaperMemberWordModel.vertex_bound bits v (labels v (included hv))
  obtain ⟨live,preserved⟩ := stored
  let discovery := fun seed => PaperInitialDiscoveryMean.execute bits r order outgoing fresh seed ((first seed).value.banks .outgoing)
  have treeLaw := PaperInitialDiscoveryMean.correct_mean bits E r V order graph hg support root unique rooted
    (records .outgoing) (cursors .outgoing) fresh (fun seed => (first seed).value.banks .outgoing)
    (fun seed => ((hold seed).1 .outgoing).1) (fun seed => ((hold seed).1 .outgoing).2)
    preserved.word.outgoing outClosed hw hb labels wordRoom (by change 32*B+2<_; omega) graphRoom
  obtain ⟨tr,tc,gc,nc,nr,ns,nativeClosed,related,treeActual,treeMean⟩ := treeLaw
  let sample := PaperAffineHash.sample width 0 0
  have scalarRep : PaperDynamicScalar.Rep bits tr.scalar
      (PaperDynamicScalar.project tree (fun _ => false) (fun _ => false) (fun _ => none)) :=
    (treeActual sample).1.represented.scalar
  let filed := fun seed => PaperInitializerMean.boundary bits r order seed (discovery seed).value.tree.tables.scalar
  have boundaryLaw := PaperInitializerMean.boundary_mean bits r order tree tr.scalar tc.scalar
    (fun seed => (discovery seed).value.tree.tables.scalar) (fun seed => (treeActual seed).1.dictionaries.scalar)
    (fun seed => (treeActual seed).1.control.scalar) scalarRep hw hb labelOrder (by omega)
  obtain ⟨scalar,boundaryActual,boundaryMean⟩ := boundaryLaw
  let levels := fun v => (tree.level v).getD 0
  let boundary := (BoundaryResume.create r levels order).1
  let levelState : PaperLexCore.State Nat := ⟨⟨⟨⟨machine,(GlobalOrder.create order).1,V.length⟩,(RankStore.create order).1⟩,tree⟩,boundary⟩
  let next : PaperGrowingStored.State Nat := ⟨graph,⟨levelState,tip⟩⟩
  obtain ⟨d,_,shortest,_,_⟩ := rooted_distances E r V order root unique rooted
  have graphRows := PaperGraphRead.row_inputs graph E hg
  have virtual := VirtualTreeInit.create_correct_cost E r V order succ d root unique rooted shortest graphRows.1
  have fields : AuxFields.Model (CircularTree.fields r tree) order (ParentState.first E r order) d := by
    rw [CircularTree.fields_eq r tree _ related]
    exact virtual.2.1
  have boundaryModel : BoundaryArray.Model boundary (BoundaryTrace.build r levels order) :=
    (BoundaryResume.create_correct_cost r levels order rooted.1).1
  have semantic : PaperGrowingStored.Model E r V order next :=
    ⟨hg,⟨⟨⟨⟨⟨⟨rooted,logical,(GlobalOrder.create_correct_cost order rooted.2.1).1,rfl⟩,
      (RankStore.create_correct_cost order).1⟩,⟨d,shortest,fields⟩⟩,⟨_,virtual.1,related⟩⟩,boundaryModel⟩,cache⟩⟩
  have invariant : PaperWholeSpaceEntry.Invariant bits E r V order next records pr (fun _ => none) :=
    ⟨semantic,⟨live,preserved⟩,inventory,scratch,doneKeys,position,posKeys,posCount,nativeClosed,
      outClosed,inClosed,outKeys,inKeys,labels⟩
  let finalTC : PaperTreeWordState.Cursors := {tc with scalar := scalar}
  let rc := PaperBankProgram.put cursors .outgoing gc
  let treeAfter := fun seed => ({(discovery seed).value.tree with tables :=
    {(discovery seed).value.tree.tables with scalar := (filed seed).value.2}} : PaperTreeWordState.State)
  let banks := fun seed => PaperBankProgram.put (first seed).value.banks .outgoing (discovery seed).value.outgoing
  have bankFrame (seed) : Models seed (banks seed) records rc := by
    intro bank
    cases bank with
    | outgoing => exact (treeActual seed).2
    | incoming => exact (hold seed).1 .incoming
    | certificate => exact (hold seed).1 .certificate
    | done => exact (hold seed).1 .done
  have treeFrame (seed) : PaperTreeWordState.Post bits seed tr finalTC (treeAfter seed) tree
      (fun _ => false) (fun _ => false) (fun _ => none) := by
    have got := (treeActual seed).1
    exact ⟨⟨got.dictionaries.children,got.dictionaries.roots,(boundaryActual seed).1⟩,
      ⟨got.control.children,got.control.roots,(boundaryActual seed).2.1⟩,got.represented,got.native⟩
  let linked := PaperActiveOrder.append (IndexedLinks.empty none) order
  let ranked := PaperOuterModel.rankWrite (fun _ => none) 1 order
  let counted := PaperRecordingRecord.count order
  let registered := PaperRecordingRecord.count V
  let fixed := units linked+units ranked+units counted+units registered+512
  let call := fun seed => publish bits r V outgoing incoming fresh seed (first seed)
  have execution (seed) : call seed=
      ⟨⟨order,⟨banks seed,treeAfter seed,(first seed).value.position,outgoing,incoming⟩,linked.value,ranked.value,
        (filed seed).value.1,counted.value,registered.value,(first seed).value.nextNode,(first seed).value.nextSlot,(first seed).value.tip⟩,
        units (first seed)+units (discovery seed)+units (filed seed)+fixed,0⟩ := by
    dsimp only [call,publish]
    rw [(hold seed).2.2.2.1]
    change (⟨_,_,0⟩ : Result PaperInitializerMean.Output)=_
    congr 1
    change units (first seed)+units (discovery seed)+units (filed seed)+units linked+units ranked+units counted+
      units registered+512=units (first seed)+units (discovery seed)+units (filed seed)+fixed
    dsimp only [fixed]
    omega
  refine ⟨next,tr,finalTC,rc,rfl,invariant,?_,?_,(by omega),(by omega),ns,?_⟩
  · intro seed
    change PaperRawEntryModel.Represented bits seed tr finalTC pr pc records rc
      (PaperRawEntryProgram.fromInitializer (call seed).value) next (fun _ => none) ∧ (call seed).value.order=order
    rw [execution seed]
    have native := PaperInitializerIndex.native order V
    exact ⟨⟨⟨treeFrame seed,(hold seed).2.1,(hold seed).2.2.1,bankFrame seed,rfl,rfl⟩,
      ⟨native.1,native.2.1,native.2.2.1,(hold seed).2.2.2.2.1,(hold seed).2.2.2.2.2.1,
        (boundaryActual seed).2.2,native.2.2.2,(hold seed).2.2.2.2.2.2⟩⟩,rfl⟩
  · have linkedWork : units linked≤256*(5*order.length)+64 := by
      have h := (PaperActiveOrder.append_refines (IndexedLinks.empty none) order).2
      rw [OrderLinks.append_charge] at h
      exact h
    have rankedWork : units ranked≤32*(2*order.length)+64 := by
      have h := (PaperOuterModel.rankWrite_refines (fun _ => none) 1 order).2
      rw [RankStore.write_charge] at h
      exact h
    have countWork : units counted≤128*order.length+64 := (PaperRecordingRecord.count_refines order).2
    have vertexWork : units registered≤128*V.length+64 := (PaperRecordingRecord.count_refines V).2
    have fixedWork : fixed≤65536*B := by dsimp only [fixed]; omega
    have equation : (fun seed => units (call seed)) =
        (fun seed => units (first seed)+units (discovery seed)+units (filed seed)+fixed) := by
      funext seed
      rw [execution seed]
      exact Nat.add_zero _
    change PaperAffineHash.mean (fun seed => units (call seed))≤(work+2147483648*B)*PaperAffineHash.samples width
    rw [equation,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,
      Nat.mul_comm (PaperAffineHash.samples width) fixed]
    have spending : PaperAffineHash.mean (fun seed => units (discovery seed))≤1073741824*B*PaperAffineHash.samples width := treeMean
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add spent spending) boundaryMean) _) ?_
    rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
    apply Nat.mul_le_mul_right
    omega
  · dsimp only
    intro orderEq tipEq same
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let ref := PaperCachedInitialize.create succ pred r V
    have selected : order=(InitialSearch.search succ pred r V).suffix := orderEq.trans (PaperInitializerSource.order succ pred r V)
    refine ⟨rfl,?_,?_,?_,?_,?_,tipEq,same⟩
    · change (GlobalOrder.create order).1=ref.state.base.base.base.core.globalOrder
      rw [PaperInitializerSource.indices succ pred r V,selected]
    · change (RankStore.create order).1=ref.state.base.base.base.rank
      rw [PaperInitializerSource.rank succ pred r V,selected]
    · change tree=ref.state.base.base.tree
      rw [PaperInitializerSource.tree succ pred r V]
      exact congrArg (fun listed => (PaperInitialTree.create r succ listed).value) selected
    · change (BoundaryResume.create r (fun v => ((PaperInitialTree.create r succ order).value.level v).getD 0)
        order).1=ref.state.base.bounds
      rw [PaperInitializerSource.boundaries succ pred r V,selected]
    · exact (PaperInitializerSource.registered succ pred r V).symm

theorem publish_returns {width : Nat} (bits r : Nat) (V order : List Nat) (E : Nat → Nat → Bool)
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup) (rooted : RootedOrder E r V order)
    (machine : LeafMachine.State Nat) (tip : Nat)
    (logical : LeafMachine.Model machine order (History.run E 1 order (Size.initial r V)))
    (cache : PaperStoredRegistration.Cache machine tip) (records : Records) (cursors : Cursors)
    (pr : List Entry) (pc : PaperLinearCursor.Cursor) (fresh : Table)
    (stored : ∃ live,StoredRep bits records machine graph live) (inventory : CertificateInventory bits V records machine)
    (scratch : PaperWholeSpaceScratch.Empty bits (records .certificate)) (doneKeys : OnlyDone bits (records .done))
    (position : PaperPositionWordModel.Rep bits pr (GlobalOrder.create order).1.position)
    (posKeys : OnlyDone bits pr) (posCount : pr.length≤order.length)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (outKeys : OnlyRows bits V (records .outgoing)) (inKeys : OnlyRows bits V (records .incoming))
    (first : PaperAffineHash.Seed width → Result InitialIndex)
    (hold : ∀ seed, Models seed (first seed).value.banks records cursors ∧
      PaperLinearDictionary.Model seed (first seed).value.position pr ∧ (first seed).value.position.cursor=pc ∧
      (first seed).value.order=order ∧ (first seed).value.nextNode=machine.base.certificate.next ∧
      (first seed).value.nextSlot=machine.base.nextSlot ∧ (first seed).value.tip=tip)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (labels : ∀ v∈V,PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (dictionaryRoom : 32768*PaperInitialSearchFacts.volume graph V<2^(width-2))
    (graphRoom : (records .outgoing).length+2<2^(width-2))
    (work : Nat) (spent : PaperAffineHash.mean (fun seed => units (first seed))≤work*PaperAffineHash.samples width) :
    let call := fun seed => publish bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      fresh seed (first seed)
    ∃ (state : PaperGrowingStored.State Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (nc : Cursors),
      state.graph=graph ∧
      PaperWholeSpaceEntry.Invariant bits E r V order state records pr (fun _ => none) ∧
      (∀ seed, PaperRawEntryModel.Represented bits seed tr tc pr pc records nc
        (PaperRawEntryProgram.fromInitializer (call seed).value) state (fun _ => none) ∧ (call seed).value.order=order) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        (work+2147483648*PaperInitialSearchFacts.volume graph V)*PaperAffineHash.samples width := by
  obtain ⟨state,tr,tc,nc,graphEq,invariant,actual,mean,_,_,_,_⟩ :=
    publish_with_agreement (width:=width) bits r V order E graph hg support root unique rooted machine tip
      logical cache records cursors pr pc fresh stored inventory scratch doneKeys position posKeys posCount
      outClosed inClosed outKeys inKeys first hold hw hb labels wordRoom dictionaryRoom graphRoom work spent
  exact ⟨state,tr,tc,nc,graphEq,invariant,actual,mean⟩

end DynamicLexBFS.PaperWholeSpaceInitialSearch
