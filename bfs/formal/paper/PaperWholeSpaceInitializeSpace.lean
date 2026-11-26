module
public import PaperWholeSpaceHistorySpaceAlignment
public import PaperWholeSpaceInitializeTrace

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3500000

/-! LEX:complexity:certificate_space. Instantiate the whole-space
witness from the actual initializer, its finite representation margin
and the same initialized history used for correctness and expected time. -/
namespace DynamicLexBFS.PaperWholeSpaceHistoryCalls
open History Completion PaperGrowingStored PaperGraphSupport PaperVerifierMeter PaperBankProgram
open PaperRawHistoryModel PaperWholeSpaceHistoryAlignment PaperWholeSpaceGraphInventory

private theorem initialize_space_points {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V : List Nat)
    (graph : PaperGraphIndex.State Nat) (fresh : PaperHashChain.Table) (tables : PaperAffineHash.Seed width → Stores)
    (bankPeak : ∀ seed, PaperWholeSpaceCorrectionPoints.Within (655360*(PaperTimeClausesModel.graphSize E V+1))
      (PaperWholeSpaceInitialSearch.initializerBankPoints bits r V
        (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) fresh seed (tables seed)))
    (hg : PaperGraphIndex.Model E graph) (support : Support E V) (root : r ∈ V) (unique : V.Nodup) :
    PaperWholeSpaceHistory.InitializeSpace bits r E V graph fresh tables := by
  unfold PaperWholeSpaceHistory.InitializeSpace
  dsimp only
  intro seed used dictionary heap observed
  have bank := bankPeak seed used dictionary
  have native := PaperWholeSpaceInitialNative.bounds E r V graph hg support root unique
  obtain ⟨valid,peak⟩ := native.2 heap observed
  have scratch := native.1
  exact ⟨valid,by omega⟩

theorem initialize_space {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V : List Nat)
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
    PaperWholeSpaceHistory.SpaceTree schedule := by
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
  have entryTree := bank_tree_and_alignment schedule actual order data (initialFootprint graph V input)
    stores entry refModel aligned legal below reserve
  have updates := PaperWholeSpaceHistory.update_space_from_banks (bits:=bits) schedule stores entryTree.1
  have pointBound := PaperWholeSpaceInitialSearch.initializer_bank_peak (width:=width) bits r V E graph hg support root unique
    records cursors fresh tables (fun seed bank _ => models seed bank) outRep inRep outKeys inKeys hout hin hw labels words room
  have space := initialize_space_points bits r E V graph fresh tables pointBound hg support root unique
  refine ⟨width,bits,fresh,tables,hw,space,entryTree.2,updates,?_⟩
  have time := (initialize_trace (width:=width) bits r E V graph input fresh hg support root unique old oldModel out inc hout hin hw hb labels
    actions addedLabels inputRoom final cost work schedule).2
  change PaperAffineHash.mean (fun seed => units (initial seed)+units (run bits r seed actions (stores seed))+128) ≤
    4611686018427387904*(B+work+1)*PaperAffineHash.samples width
  have same (seed : PaperAffineHash.Seed width) :
      units (initialized bits r V graph input fresh seed actions) =
        units (initial seed)+units (run bits r seed actions (stores seed))+128 := Nat.add_zero _
  simpa only [same] using time

end DynamicLexBFS.PaperWholeSpaceHistoryCalls
