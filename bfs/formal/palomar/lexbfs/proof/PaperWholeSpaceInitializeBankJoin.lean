module
public import PaperWholeSpaceInitializerBankPoints
public import PaperWholeSpaceInitSearchPeak

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

/-! LEX:complexity:certificate_space. The terminal index observation
covers the banks handed to publication. No extra model of the returned
dictionaries is needed to bound the publication snapshot. -/
namespace DynamicLexBFS.PaperWholeSpaceDictionary
open PaperCertificateSpaceModel (dictionaryWords)

theorem returned_point {width : Nat} {α : Type} (seed : PaperAffineHash.Seed width)
    (program : PaperRequestProgram.Program width α) (acc : PaperVerifierMeter.Result PaperLinearDictionary.State) :
    dictionaryWords (PaperRequestProgram.loop seed program acc).value.2 ∈ programPoints seed program acc.value := by
  induction program generalizing acc with
  | halt answer words => exact List.mem_singleton_self _
  | ask action words next ih =>
    let out := PaperRequestProgram.advance seed acc action words
    change dictionaryWords (PaperRequestProgram.loop seed (next out.value.2)
        ⟨out.value.1,out.words,out.requests⟩).value.2 ∈
      stepPoints acc.value seed action ++ programPoints seed (next out.value.2) out.value.1
    exact List.mem_append.mpr (Or.inr (ih out.value.2 ⟨out.value.1,out.words,out.requests⟩))

end DynamicLexBFS.PaperWholeSpaceDictionary

namespace DynamicLexBFS.PaperWholeSpaceInitialSearch
open History Completion PaperBankProgram PaperHashChain
open PaperCertificateSpaceModel (dictionaryWords)
open PaperWholeSpaceCorrectionPoints (Within within_append resident)
open PaperWholeSpaceCacheMaintenance (certificateBanks)
open PaperTimeClausesModel (graphSize)

attribute [local irreducible] program PaperBankProgram.run PaperWholeSpaceCacheMaintenance.normalize_read

theorem initializer_index_return_point {width : Nat} (bits r : Nat) (V : List Nat)
    (outgoing incoming : PaperRowWordModel.Native) (fresh : Table)
    (seed : PaperAffineHash.Seed width) (old : Stores) :
    let indexed := initialize_index bits r V outgoing incoming fresh seed old
    resident (certificateBanks indexed.value.banks) + dictionaryWords indexed.value.position ∈
      initializerIndexPoints bits r V outgoing incoming fresh seed old := by
  let searched := run seed (program width bits r V outgoing incoming) (PaperInitialSearchSeed.stores fresh old)
  let order := searched.value.1.1
  let read := run seed (PaperInitializerMean.root width bits r) searched.value.2
  let cached := PaperWholeSpaceCacheMaintenance.normalize_read bits (V.length+3) read.value.1
    searched.value.1.2.2 seed read.value.2
  let blank := (PaperLinearHistory.create fresh).value
  let writer := PaperPositionWordProgram.writes width bits 1 order []
  let positions := PaperRequestProgram.run seed writer blank
  unfold initializerIndexPoints installIndexPoints initialize_index install_index
  dsimp only
  exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,
    PaperWholeSpaceDictionary.returned_point seed writer ⟨blank,0,0⟩,rfl⟩))

theorem initializer_bank_peak {width : Nat} (bits r : Nat) (V : List Nat) (E : Nat → Nat → Bool)
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (input : Records) (control : Cursors) (fresh : Table) (old : PaperAffineHash.Seed width → Stores)
    (given : ∀ seed bank,bank=.outgoing ∨ bank=.incoming →
      PaperLinearDictionary.Model seed (old seed bank) (input bank) ∧ (old seed bank).cursor=control bank)
    (out : PaperRowWordModel.Rep bits (input .outgoing) graph.outgoing)
    (inc : PaperRowWordModel.Rep bits (input .incoming) graph.incoming)
    (outKeys : PaperWholeSpaceGraphInventory.OnlyRows bits V (input .outgoing))
    (inKeys : PaperWholeSpaceGraphInventory.OnlyRows bits V (input .incoming))
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (labels : ∀ v∈V,PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (dictionaryRoom : Room width (PaperInitialSearchSeed.records input) (32768*PaperInitialSearchFacts.volume graph V)) :
    ∀ seed, Within (655360*(graphSize E V+1))
      (initializerBankPoints bits r V (PaperRowWordModel.native graph.outgoing)
        (PaperRowWordModel.native graph.incoming) fresh seed (old seed)) := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  let outRows := PaperRowWordModel.native graph.outgoing
  let inRows := PaperRowWordModel.native graph.incoming
  have step := initial_search_peak bits r V E graph hg support root unique input control fresh old
    given out inc outKeys inKeys hout hin hw labels wordRoom dictionaryRoom
  have index := initializer_index_banks bits r V E graph hg support root unique input control fresh old
    given out inc outKeys inKeys hout hin hw labels wordRoom dictionaryRoom
  let base : PaperCertificatePeakProgram.Snapshot := ⟨fun _ => none,2⟩
  have visible : base ∈ PaperCertificatePeakProgram.initial succ pred r V := List.mem_cons_self
  intro seed
  let attached := initialize_index bits r V outRows inRows fresh seed (old seed)
  unfold initializerBankPoints
  dsimp only
  simp only [List.append_assoc]
  apply within_append
  · intro used member
    have cap := (step seed used member base visible).2
    omega
  · apply within_append
    · intro used member
      have cap := index seed used member
      omega
    · intro used member
      have same := List.mem_singleton.mp member
      have returned := initializer_index_return_point bits r V outRows inRows fresh seed (old seed)
      have cap := index seed _ returned
      rw [same]
      exact Nat.le_trans cap (Nat.mul_le_mul_right _ (by decide : 60000≤655360))

end DynamicLexBFS.PaperWholeSpaceInitialSearch
