module
public import PaperInitialSearchRun

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 initialization / LEX:thm:complexity, extra:setup and correctness.
Construct the initially empty certificate/done dictionaries and run the
actual seeded automatic search. No order, next model, scan budget or future
table family is supplied. Native indexing/tree/boundary/cache composition
and initialized mixed-history expectation remain separate parts of D3. -/
namespace DynamicLexBFS.PaperInitialSearchMean
open History Completion PaperVerifierMeter PaperBankProgram PaperHashBuckets PaperHashChain PaperLinearCursor

attribute [local irreducible] PaperInitialSearchRun.program PaperBankProgram.meaning PaperBankProgram.run InitialSearch.search

def execute {width : Nat} (bits r : Nat) (V : List Nat) (outgoing incoming : PaperRowWordModel.Native)
    (fresh : Table) (seed : PaperAffineHash.Seed width) (old : Stores) :
    Result ((List Nat × (Nat × Nat)) × Stores) :=
  let begun := PaperInitialSearchSeed.stores fresh old
  let out := run seed (PaperInitialSearchRun.program width bits r V outgoing incoming) begun
  ⟨out.value,units out+2*units (PaperLinearHistory.create fresh)+128,0⟩

theorem correct_mean {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
    (V : List Nat) (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (records : Records) (cursors : Cursors) (fresh : Table)
    (old : PaperAffineHash.Seed width → Stores)
    (given : ∀ seed bank,bank=.outgoing ∨ bank=.incoming →
      PaperLinearDictionary.Model seed (old seed bank) (records bank) ∧ (old seed bank).cursor=cursors bank)
    (outRep : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing)
    (inRep : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width)
    (labels : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (dictionaryRoom : Room width (PaperInitialSearchSeed.records records) (32768*PaperInitialSearchFacts.volume graph V)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let source := InitialSearch.search succ pred r V
    let p := PaperInitialSearchRun.program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
    let spec := meaning p (PaperInitialSearchSeed.records records) (PaperInitialSearchSeed.cursors cursors)
    let call := fun seed => execute bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) fresh seed (old seed)
    RootedOrder E r V source.suffix ∧
      Terminal E r source.suffix (History.run E 1 source.suffix (Size.initial r V)) ∧
      LeafMachine.Model source.state source.suffix (History.run E 1 source.suffix (Size.initial r V)) ∧
      PaperStoredSearchRead.Post bits spec.records source.state graph ∧
      (∀ seed,Models seed (call seed).value.2 spec.records spec.cursors ∧
        (call seed).value.1=(source.suffix,source.state.base.certificate.next,source.state.base.nextSlot)) ∧
      (∀ bank,(spec.records bank).length≤(PaperInitialSearchSeed.records records bank).length+32768*PaperInitialSearchFacts.volume graph V) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        34359738368*PaperInitialSearchFacts.volume graph V*PaperAffineHash.samples width := by
  let firstRecords := PaperInitialSearchSeed.records records
  let firstCursors := PaperInitialSearchSeed.cursors cursors
  let p := PaperInitialSearchRun.program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
  let spec := meaning p firstRecords firstCursors
  let begun := fun seed => PaperInitialSearchSeed.stores fresh (old seed)
  have initial := PaperInitialSearchSeed.models fresh old records cursors given
  have checked := PaperInitialSearchRun.correct (width:=width) bits E r V graph hg support root unique firstRecords firstCursors
    rfl rfl outRep outClosed inRep inClosed hw labels wordRoom
  have room : Room width firstRecords spec.calls := by
    intro bank
    have bound:=dictionaryRoom bank
    change (firstRecords bank).length+32768*PaperInitialSearchFacts.volume graph V<2^(width-2) at bound
    have calls : spec.calls≤32768*PaperInitialSearchFacts.volume graph V := checked.2.2.2
    change (firstRecords bank).length+spec.calls<2^(width-2)
    omega
  have actual := PaperBankProgram.correct_mean (by omega : 2≤width) p begun firstRecords firstCursors initial room
  have source := PaperInitialSearchFacts.semantic E r V graph hg support root unique
  refine ⟨source.1,source.2.1,source.2.2,checked.1,?_,?_,?_⟩
  · intro seed
    exact ⟨(actual.1 seed).1,(actual.1 seed).2.trans checked.2.1⟩
  · intro bank
    exact Nat.le_trans (actual.2.1 bank) (Nat.add_le_add_left checked.2.2.2 _)
  · have positive := PaperInitialSearchFacts.positive graph V
    have scalar : spec.words+262144*(spec.calls+1)+1152≤34359738368*PaperInitialSearchFacts.volume graph V := by
      have words : spec.words≤67108864*PaperInitialSearchFacts.volume graph V := checked.2.2.1
      have calls : spec.calls≤32768*PaperInitialSearchFacts.volume graph V := checked.2.2.2
      omega
    have normalized : (fun seed => units (execute bits r V (PaperRowWordModel.native graph.outgoing)
        (PaperRowWordModel.native graph.incoming) fresh seed (old seed)))=
        (fun seed => units (run seed p (begun seed))+1152) := by rfl
    rw [normalized,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have scaled := Nat.mul_le_mul_right (PaperAffineHash.samples width) scalar
    rw [Nat.add_mul] at scaled
    exact Nat.le_trans (Nat.add_le_add_right actual.2.2 _) (by simpa only [Nat.mul_comm (PaperAffineHash.samples width) 1152] using scaled)

end DynamicLexBFS.PaperInitialSearchMean
