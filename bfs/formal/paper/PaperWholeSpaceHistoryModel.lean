module
public import PaperWholeSpaceCallComposition
public import PaperWholeSpaceInitialNative
public import PaperWholeSpaceInitializeBankJoin
public import PaperWholeSpaceHistorySchedule

@[expose] public section

/-! LEX:complexity:certificate_space. The whole-space witness starts with
the corrected initializer and carries an entry representation aligned
to the same reference schedule before and after each actual action.
The three coordinates of each space observation include simultaneous
resident dictionaries, native heap records and required workspace.
The observers are proof data. -/
namespace DynamicLexBFS.PaperWholeSpaceHistory
open PaperGrowingStored PaperRawHistoryModel PaperVerifierMeter PaperBankProgram
open PaperCertificatePeakProgram (Snapshot bounded nodes)
open PaperTimeClausesModel (graphSize)
open PaperWholeSpaceHistoryCalls (Entry)
open PaperWholeSpaceHistoryAlignment (Aligned)

def AlignedTree {width bits r : Nat}
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State) :
    {E : Nat → Nat → Bool} → {V : List Nat} → {source : State Nat} →
    {actions : List (Action Nat)} → {final : State Nat} → {cost work : Nat} →
    Schedule r E V source actions final cost work → Prop
  | _,_,_,_,_,_,_,@Schedule.nil _ E V order source _ =>
    ∃ actual data, Entry bits E r V order actual data (fun _ => none) old ∧ Aligned actual source
  | _,_,_,_,_,_,_,@Schedule.cons _ E V order source action _ _ _ _ _ _ _ _ _ _ tail =>
    (∃ actual data, Entry bits E r V order actual data (fun _ => none) old ∧ Aligned actual source) ∧
    AlignedTree (bits:=bits) (fun seed => (PaperWholeSpaceDispatch.step bits r action seed (old seed)).value) tail

def InitializeSpace {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V : List Nat)
    (graph : PaperGraphIndex.State Nat) (fresh : PaperHashChain.Table)
    (old : PaperAffineHash.Seed width → Stores) : Prop :=
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  ∀ seed bankWords, bankWords∈PaperWholeSpaceInitialSearch.initializerBankPoints bits r V
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) fresh seed (old seed) →
    ∀ hp : Snapshot, hp∈PaperWholeSpaceInitialNative.heapPoints succ pred r V →
      bounded hp ∧ bankWords+8*nodes hp+PaperWholeSpaceInitialNative.scratchWords succ pred r V+16≤1048576*(graphSize E V+1)

def SpaceTree {r : Nat} {E : Nat → Nat → Bool} {V : List Nat} {source : State Nat}
    {actions : List (Action Nat)} {final : State Nat} {cost work : Nat}
    (schedule : Schedule r E V source actions final cost work) : Prop :=
  ∃ (width bits : Nat) (fresh : PaperHashChain.Table) (old : PaperAffineHash.Seed width → Stores),
    2*bits+4≤width ∧
    let init := fun seed => PaperWholeSpaceInitialSearch.initialize_all bits r V
      (PaperRowWordModel.native source.graph.outgoing) (PaperRowWordModel.native source.graph.incoming)
      fresh seed (old seed)
    let first := fun seed => PaperRawEntryProgram.fromInitializer (init seed).value
    InitializeSpace bits r E V source.graph fresh old ∧
    AlignedTree (bits:=bits) first schedule ∧ UpdateSpaceTree (bits:=bits) first schedule ∧
    PaperAffineHash.mean (fun seed => units (init seed)+units (PaperWholeSpaceHistoryCalls.run bits r seed actions (first seed))+128)≤
      4611686018427387904*(PaperInitialSearchFacts.volume source.graph V+work+1)*PaperAffineHash.samples width

end DynamicLexBFS.PaperWholeSpaceHistory
