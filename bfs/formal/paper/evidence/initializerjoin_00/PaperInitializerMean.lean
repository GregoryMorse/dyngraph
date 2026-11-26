module
public import PaperInitialSearchMean
public import PaperInitialDiscoveryMean
public import PaperPositionWordProgram
public import PaperBoundaryFillMean
public import PaperCacheJoinPhases

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 complete initializer / LEX:extra:setup, thm:correct and thm:complexity.
Every variable-work phase consumes the preceding actual returned result.
Native list/array field operations use the existing standard RAM laws;
dictionary operations execute the existing retained-seed primitives.
The complete target is frozen before its new proof helpers are introduced. -/
namespace DynamicLexBFS.PaperInitializerMean
open PaperVerifierMeter PaperBankProgram PaperHashBuckets PaperHashChain PaperLinearCursor

structure Output where
  order : List Nat
  fields : PaperActiveJoinHead.State
  links : OrderLinks.Store Nat
  rank : RankStore.Store Nat
  boundaries : BoundaryArray.State
  count : Nat
  registered : Nat
  nextNode : Nat
  nextSlot : Nat
  tip : Nat

def boundary {width : Nat} (bits r : Nat) (order : List Nat) (seed : PaperAffineHash.Seed width)
    (scalar : PaperLinearDictionary.State) : Result (BoundaryArray.State × PaperLinearDictionary.State) :=
  let begun := PaperBoundaryProgram.push BoundaryArray.empty 1
  match order with
  | [] => ⟨(begun.value,scalar),units begun+64,0⟩
  | first::rest =>
    let filled := PaperRequestProgram.run seed (PaperBoundaryFillMean.program width bits r begun.value first 2 rest) scalar
    ⟨filled.value,units begun+units filled+64,0⟩

def root (width bits r : Nat) : Program width Nat :=
  .call .done (PaperPrefixScanWord.read width bits r) 64 (fun found =>
    .call .certificate (PaperCertificateWord.read width bits (found.getD 0)) 64 (fun node =>
      let parent := (node.map CertificateHeap.Node.parent).getD 0
      .halt (if parent=0 then found.getD 0 else parent) 64))

def cache (width bits r fuel slot : Nat) : Program width (Nat × Nat) :=
  bind (root width bits r) (fun start =>
    bind (lift .certificate (PaperCacheWordWalk.down width bits fuel start)) (fun tip =>
      lift .certificate (PaperCacheNormWord.program width bits slot tip)))

def execute {width : Nat} (bits r : Nat) (V : List Nat)
    (outgoing incoming : PaperRowWordModel.Native) (fresh : Table)
    (seed : PaperAffineHash.Seed width) (old : Stores) : Result Output :=
  let searched := PaperInitialSearchMean.execute bits r V outgoing incoming fresh seed old
  let order := searched.value.1.1
  let linked := PaperActiveOrder.append (IndexedLinks.empty none) order
  let ranked := PaperOuterModel.rankWrite (fun _ => none) 1 order
  let counted := PaperRecordingRecord.count order
  let registered := PaperRecordingRecord.count V
  let emptyPosition := PaperLinearHistory.create fresh
  let positioned := PaperRequestProgram.run seed (PaperPositionWordProgram.writes width bits 1 order []) emptyPosition.value
  let discovered := PaperInitialDiscoveryMean.execute bits r order outgoing fresh seed (searched.value.2 .outgoing)
  let filled := boundary bits r order seed discovered.value.tree.tables.scalar
  let cached := run seed (cache width bits r (registered.value+3) searched.value.1.2.2)
    (put searched.value.2 .outgoing discovered.value.outgoing)
  let tree : PaperTreeWordState.State :=
    {discovered.value.tree with tables := {discovered.value.tree.tables with scalar := filled.value.2}}
  let fields : PaperActiveJoinHead.State := ⟨cached.value.2,tree,positioned.value.2,outgoing,incoming⟩
  ⟨⟨order,fields,linked.value,ranked.value,filled.value.1,counted.value,registered.value,
      searched.value.1.2.1,cached.value.1.1,cached.value.1.2⟩,
    units searched+units linked+units ranked+units counted+units registered+units emptyPosition+
      units positioned+units discovered+units filled+units cached+512,0⟩

end DynamicLexBFS.PaperInitializerMean
