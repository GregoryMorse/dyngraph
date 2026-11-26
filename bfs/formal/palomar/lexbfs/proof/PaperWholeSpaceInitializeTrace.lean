module
public import PaperWholeSpaceOwnedGraph
public import PaperWholeSpaceHistorySchedule
public import PaperWholeSpaceInitSearchPeak
public import PaperInitializedDomainBounds

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3500000

/-! LEX:thm:correct, LEX:thm:complexity and LEX:complexity:certificate_space.
Start the release-aware history on an owned graph representation, relate
the actual initializer to the same checked reference schedule, and keep
the actual initialized search observation for the whole-call proof. -/
namespace DynamicLexBFS.PaperWholeSpaceHistoryCalls
open History Completion PaperGrowingStored PaperGraphSupport PaperVerifierMeter PaperBankProgram
open PaperRawHistoryModel PaperWholeSpaceHistoryAlignment PaperWholeSpaceGraphInventory

private theorem trace_length {width bits r : Nat} {bounds : Nat → Option Nat}
    {E : Nat → Nat → Bool} {V order : List Nat} {state : State Nat} {data : Witness}
    {stores : PaperAffineHash.Seed width → PaperRawEntryProgram.State} {actions : List (Action Nat)} {work : Nat}
    (trace : Trace bits r bounds E V order state data stores actions work) : actions.length≤work := by
  induction trace with
  | nil current => exact Nat.le_refl _
  | @cons E V order state data stores action rest work selected next returned current registration mean later ih =>
    have positive : 1≤stepBudget action E V order state := by
      cases action with
      | register v => exact Nat.le_refl _
      | arc ins x y => change 1≤1+_; omega
    simp only [List.length_cons]
    omega

noncomputable def initialized {width : Nat} (bits r : Nat) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (input : Records) (fresh : PaperHashChain.Table) (seed : PaperAffineHash.Seed width) (actions : List (Action Nat)) :
    Result PaperRawEntryProgram.State :=
  let stores := fun bank => bucketsFor seed (ownedRecords bits V input bank)
  let first := PaperWholeSpaceInitialSearch.initialize_all bits r V (PaperRowWordModel.native graph.outgoing)
    (PaperRowWordModel.native graph.incoming) fresh seed stores
  let continued := run bits r seed actions (PaperRawEntryProgram.fromInitializer first.value)
  ⟨continued.value,units first+units continued+128,0⟩

theorem initialize_trace {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V : List Nat)
    (graph : PaperGraphIndex.State Nat) (input : Records) (fresh : PaperHashChain.Table)
    (hg : PaperGraphIndex.Model E graph) (support : Support E V) (root : r ∈ V) (unique : V.Nodup)
    (old : PaperAffineHash.Seed width → Stores)
    (oldModel : ∀ seed bank,bank=.outgoing ∨ bank=.incoming → PaperLinearDictionary.Model seed (old seed bank) (input bank))
    (out : PaperRowWordModel.Rep bits (input .outgoing) graph.outgoing)
    (inc : PaperRowWordModel.Rep bits (input .incoming) graph.incoming)
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (labels : ∀ v ∈ V,PaperMemberWordModel.Vertex bits v)
    (actions : List (Action Nat))
    (addedLabels : ∀ action, action ∈ actions → ∀ v, v ∈ PaperRawEntryModel.vertices action → PaperMemberWordModel.Vertex bits v)
    (inputRoom : PaperGlobalDomainModel.need (PaperInitializedDomainModel.envelope graph V input) V.length actions.length < 2^bits)
    (final : State Nat) (cost work : Nat)
    (schedule : Schedule r E V ⟨graph,(PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r V).state⟩ actions final cost work) :
    let initial := fun seed : PaperAffineHash.Seed width => PaperWholeSpaceInitialSearch.initialize_all bits r V
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) fresh seed
      (fun bank => bucketsFor seed (ownedRecords bits V input bank))
    let stores := fun seed => PaperRawEntryProgram.fromInitializer (initial seed).value
    (∃ order actual data, Trace bits r (fun _ => none) E V order actual data stores actions work) ∧
    PaperAffineHash.mean (fun seed : PaperAffineHash.Seed width => units (initialized bits r V graph input fresh seed actions)) ≤
      4611686018427387904*(PaperInitialSearchFacts.volume graph V+work+1)*PaperAffineHash.samples width := by
  let B := PaperInitialSearchFacts.volume graph V
  let records := ownedRecords bits V input
  let cursors := fun bank => cursorFor (records bank)
  let tables := fun seed : PaperAffineHash.Seed width => fun bank => bucketsFor seed (records bank)
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  let reference := PaperCachedInitialize.create succ pred r V
  let initial := fun seed => PaperWholeSpaceInitialSearch.initialize_all bits r V
    (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) fresh seed (tables seed)
  let stores := fun seed => PaperRawEntryProgram.fromInitializer (initial seed).value
  obtain ⟨models,domination,outRep,inRep,outKeys,inKeys⟩ :=
    owned_graph_inputs bits E V graph hg support input old oldModel out inc
  obtain ⟨wordRoom,dictionaryRoom,safe⟩ := PaperInitializedDomainBounds.establish bits E r V graph actions
    hg support root unique input hw hb addedLabels inputRoom
  have words : PaperMemberWordModel.Cell bits (16*B+64) := PaperMachineWordLoop.cell_mono bits _ _ (by omega) wordRoom
  have seedLengths (bank : Bank) : (PaperInitialSearchSeed.records records bank).length≤(PaperInitialSearchSeed.records input bank).length := by
    cases bank with
    | certificate => exact Nat.le_refl _
    | done => exact Nat.le_refl _
    | outgoing => exact domination .outgoing
    | incoming => exact domination .incoming
  have room : Room width (PaperInitialSearchSeed.records records) (32768*B) := by
    intro bank
    have lookup := seedLengths bank
    have allowed : (PaperInitialSearchSeed.records input bank).length + 1048576*B < 2^(width-2) := dictionaryRoom bank
    change (PaperInitialSearchSeed.records records bank).length + 32768*B < 2^(width-2)
    omega
  obtain ⟨order,actual,tr,tc,pr,pc,nr,nc,_,invariant,compiled,initMean,keys,fits,selected,aligned⟩ :=
    PaperWholeSpaceInitialSearch.initialize_all_with_agreement bits r V E graph hg support root unique records cursors
      fresh tables (fun seed bank _ => models seed bank) outRep inRep outKeys inKeys hout hin hw hb labels words room
  let data : Witness := ⟨tr,tc,pr,pc,nr,nc⟩
  have entry : Entry bits E r V order actual data (fun _ => none) stores :=
    ⟨invariant,root,unique,support,fun seed => (compiled seed).1,keys⟩
  have refModel : Model E r V order ⟨graph,reference.state⟩ := by
    have rows := PaperGraphRead.row_inputs graph E hg
    have result := PaperCachedInitialize.create_correct E succ pred r V rows.1 rows.2.1 rows.2.2
      (support_closed E V support) root unique
    rw [selected]
    exact ⟨hg,result.1⟩
  have reserve := initial_reserve E V graph input hg support unique
  have below : Below data (initialFootprint graph V input) := by
    refine ⟨?_,fits.2.1,fits.2.2.1,fits.2.2.2.1,fits.2.2.2.2⟩
    intro bank
    have returned : (nr bank).length ≤ (PaperInitialSearchSeed.records records bank).length+65536*B := fits.1 bank
    have inputLen := seedLengths bank
    change (nr bank).length ≤ (PaperInitialSearchSeed.records input bank).length+65536*B
    omega
  have legal : Fits width bits (initialFootprint graph V input) schedule := by
    have full := safe actions.length
    rw [List.take_length] at full
    exact full final cost work schedule
  have trace := from_schedule schedule actual order data (initialFootprint graph V input) stores entry refModel aligned legal below reserve
  refine ⟨⟨order,actual,data,trace⟩,?_⟩
  have total : (fun seed : PaperAffineHash.Seed width => units (initialized bits r V graph input fresh seed actions)) =
      fun seed => units (initial seed)+units (run bits r seed actions (stores seed))+128 := by
    funext seed
    exact Nat.add_zero _
  rw [total,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,
    Nat.mul_comm (PaperAffineHash.samples width) 128]
  have rest := (run_correct_mean trace).2
  apply Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add initMean rest) _)
  rw [←Nat.add_mul,←Nat.add_mul]
  apply Nat.mul_le_mul_right
  have positive : 1≤B := PaperInitialSearchFacts.positive graph V
  have actionsBound := trace_length trace
  omega

end DynamicLexBFS.PaperWholeSpaceHistoryCalls
