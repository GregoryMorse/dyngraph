module
public import PaperWholeSpaceInitialPublish
public import PaperWholeSpaceHistoryReserve

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1400000

namespace DynamicLexBFS.PaperWholeSpaceInitialSearch
open Completion History PaperBankProgram PaperVerifierMeter PaperHashChain PaperHashBuckets PaperWholeSpaceGraphInventory

attribute [local irreducible] initialize_index publish

theorem initialize_all_with_agreement {width : Nat} (bits r : Nat) (V : List Nat) (E : Nat → Nat → Bool)
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (input : Records) (control : Cursors) (fresh : Table) (old : PaperAffineHash.Seed width → Stores)
    (given : ∀ seed bank,bank=.outgoing ∨ bank=.incoming →
      PaperLinearDictionary.Model seed (old seed bank) (input bank) ∧ (old seed bank).cursor=control bank)
    (out : PaperRowWordModel.Rep bits (input .outgoing) graph.outgoing)
    (inc : PaperRowWordModel.Rep bits (input .incoming) graph.incoming)
    (outKeys : OnlyRows bits V (input .outgoing)) (inKeys : OnlyRows bits V (input .incoming))
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (labels : ∀ v∈V,PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (dictionaryRoom : Room width (PaperInitialSearchSeed.records input) (32768*PaperInitialSearchFacts.volume graph V)) :
    let call := fun seed => initialize_all bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      fresh seed (old seed)
    ∃ (order : List Nat) (state : PaperGrowingStored.State Nat) (tr : PaperTreeWordState.Records)
      (tc : PaperTreeWordState.Cursors) (pr : List Entry) (pc : PaperLinearCursor.Cursor) (nr : Records) (nc : Cursors),
      state.graph=graph ∧
      PaperWholeSpaceEntry.Invariant bits E r V order state nr pr (fun _ => none) ∧
      (∀ seed, PaperRawEntryModel.Represented bits seed tr tc pr pc nr nc
        (PaperRawEntryProgram.fromInitializer (call seed).value) state (fun _ => none) ∧ (call seed).value.order=order) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤20000000000*PaperInitialSearchFacts.volume graph V*PaperAffineHash.samples width ∧
      PaperWholeSpaceEntry.OnlyCertificate bits (nr .certificate) ∧
      PaperRawHistoryModel.Below ⟨tr,tc,pr,pc,nr,nc⟩ (PaperRawHistoryModel.initialFootprint graph V input) ∧
      let ref := PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing)
        (PaperFirstHitPass.neighbors graph.incoming) r V
      order=ref.suffix ∧ PaperWholeSpaceHistoryAlignment.Aligned state ⟨graph,ref.state⟩ := by
  let B := PaperInitialSearchFacts.volume graph V
  let outgoing := PaperRowWordModel.native graph.outgoing
  let incoming := PaperRowWordModel.native graph.incoming
  let first := fun seed => initialize_index bits r V outgoing incoming fresh seed (old seed)
  obtain ⟨order,machine,tip,pr,nr,nc,pc,rooted,logical,cache,stored,inventory,scratch,keys,positions,
    position,positionKeys,count,hold,mean,outFrame,inFrame,certificateDomain,selected,tipEq,search⟩ :=
    initialize_index_with_agreement bits r V E graph hg support root unique input control fresh old given out inc
      outKeys inKeys hout hin hw labels wordRoom dictionaryRoom
  have charged : PaperAffineHash.mean (fun seed => units (first seed))≤17210000000*B*PaperAffineHash.samples width := by
    rw [show B=_ from initial_volume_exact E V graph hg support unique]
    exact mean
  have capacity : 32768*B<2^(width-2) := by
    simpa only [PaperInitialSearchSeed.records,List.length_nil,Nat.zero_add] using dictionaryRoom .certificate
  have rowRoom : (nr .outgoing).length+2<2^(width-2) := by
    rw [outFrame]
    have before : (input .outgoing).length+32768*B<2^(width-2) := dictionaryRoom .outgoing
    have positive : 1≤B := PaperInitialSearchFacts.positive graph V
    omega
  obtain ⟨state,tr,tc,rc,same,invariant,actual,published,children,roots,scalar,alignment⟩ :=
    publish_with_agreement bits r V order E graph hg support root unique rooted machine tip logical cache nr nc pr pc fresh
      stored inventory scratch keys position positionKeys count hout hin (by rw [outFrame]; exact outKeys)
      (by rw [inFrame]; exact inKeys) first hold hw hb labels wordRoom capacity rowRoom (17210000000*B) charged
  refine ⟨order,state,tr,tc,pr,pc,nr,rc,same,invariant,actual,?_,certificateDomain,?_,selected,alignment selected tipEq search⟩
  · refine Nat.le_trans published (Nat.mul_le_mul_right _ ?_)
    change 17210000000*B+2147483648*B≤20000000000*B
    omega
  · have occupied := PaperWholeSpaceEntry.occupied_banks bits E r V order state nr pr (fun _ => none) invariant
      certificateDomain root unique support (fun bank => ((actual (PaperAffineHash.sample width 0 0)).1.fields.banks bank).1.words)
    have reserve := PaperWholeSpaceHistoryAlignment.initial_reserve E V graph input hg support unique
    refine ⟨fun bank => Nat.le_trans (occupied bank) (reserve.1 bank), children, roots, scalar, ?_⟩
    have closed := PaperGraphSupport.support_closed E V support
    have included : order⊆V := fun v hv => reachable_in E r V closed root v ((rooted.2.2.1 v).mpr hv)
    exact Nat.le_trans count (Nat.le_trans (rooted.2.1.length_le_of_subset included) reserve.2)

theorem initialize_all_with_domain {width : Nat} (bits r : Nat) (V : List Nat) (E : Nat → Nat → Bool)
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (input : Records) (control : Cursors) (fresh : Table) (old : PaperAffineHash.Seed width → Stores)
    (given : ∀ seed bank,bank=.outgoing ∨ bank=.incoming →
      PaperLinearDictionary.Model seed (old seed bank) (input bank) ∧ (old seed bank).cursor=control bank)
    (out : PaperRowWordModel.Rep bits (input .outgoing) graph.outgoing)
    (inc : PaperRowWordModel.Rep bits (input .incoming) graph.incoming)
    (outKeys : OnlyRows bits V (input .outgoing)) (inKeys : OnlyRows bits V (input .incoming))
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (labels : ∀ v∈V,PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (dictionaryRoom : Room width (PaperInitialSearchSeed.records input) (32768*PaperInitialSearchFacts.volume graph V)) :
    let call := fun seed => initialize_all bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      fresh seed (old seed)
    ∃ (order : List Nat) (state : PaperGrowingStored.State Nat) (tr : PaperTreeWordState.Records)
      (tc : PaperTreeWordState.Cursors) (pr : List Entry) (pc : PaperLinearCursor.Cursor) (nr : Records) (nc : Cursors),
      state.graph=graph ∧
      PaperWholeSpaceEntry.Invariant bits E r V order state nr pr (fun _ => none) ∧
      (∀ seed, PaperRawEntryModel.Represented bits seed tr tc pr pc nr nc
        (PaperRawEntryProgram.fromInitializer (call seed).value) state (fun _ => none) ∧ (call seed).value.order=order) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤20000000000*PaperInitialSearchFacts.volume graph V*PaperAffineHash.samples width ∧
       PaperWholeSpaceEntry.OnlyCertificate bits (nr .certificate) := by
  obtain ⟨order,state,tr,tc,pr,pc,nr,nc,graphEq,invariant,actual,mean,keys,_,_,_⟩ :=
    initialize_all_with_agreement (width:=width) bits r V E graph hg support root unique input control fresh old
      given out inc outKeys inKeys hout hin hw hb labels wordRoom dictionaryRoom
  exact ⟨order,state,tr,tc,pr,pc,nr,nc,graphEq,invariant,actual,mean,keys⟩

theorem initialize_all_returns {width : Nat} (bits r : Nat) (V : List Nat) (E : Nat → Nat → Bool)
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (input : Records) (control : Cursors) (fresh : Table) (old : PaperAffineHash.Seed width → Stores)
    (given : ∀ seed bank,bank=.outgoing ∨ bank=.incoming →
      PaperLinearDictionary.Model seed (old seed bank) (input bank) ∧ (old seed bank).cursor=control bank)
    (out : PaperRowWordModel.Rep bits (input .outgoing) graph.outgoing)
    (inc : PaperRowWordModel.Rep bits (input .incoming) graph.incoming)
    (outKeys : OnlyRows bits V (input .outgoing)) (inKeys : OnlyRows bits V (input .incoming))
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (labels : ∀ v∈V,PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (dictionaryRoom : Room width (PaperInitialSearchSeed.records input) (32768*PaperInitialSearchFacts.volume graph V)) :
    let call := fun seed => initialize_all bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      fresh seed (old seed)
    ∃ (order : List Nat) (state : PaperGrowingStored.State Nat) (tr : PaperTreeWordState.Records)
      (tc : PaperTreeWordState.Cursors) (pr : List Entry) (pc : PaperLinearCursor.Cursor) (nr : Records) (nc : Cursors),
      state.graph=graph ∧
      PaperWholeSpaceEntry.Invariant bits E r V order state nr pr (fun _ => none) ∧
      (∀ seed, PaperRawEntryModel.Represented bits seed tr tc pr pc nr nc
        (PaperRawEntryProgram.fromInitializer (call seed).value) state (fun _ => none) ∧ (call seed).value.order=order) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤20000000000*PaperInitialSearchFacts.volume graph V*PaperAffineHash.samples width := by
  obtain ⟨order,state,tr,tc,pr,pc,nr,nc,graphEq,invariant,actual,mean,_⟩ :=
    initialize_all_with_domain (width:=width) bits r V E graph hg support root unique input control fresh old
      given out inc outKeys inKeys hout hin hw hb labels wordRoom dictionaryRoom
  exact ⟨order,state,tr,tc,pr,pc,nr,nc,graphEq,invariant,actual,mean⟩

end DynamicLexBFS.PaperWholeSpaceInitialSearch
