module
public import PaperWholeSpaceInitialIndexPeak
public import PaperWholeSpaceResumeOccupancy

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2500000

/-! LEX:extra:setup and LEX:complexity:certificate_space. Derive the
index-installation space from the actual search result. The returned
logical history implies the input occupancy of the index phase. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialSearch
open History Completion PaperBankProgram PaperHashChain
open PaperWholeSpaceCorrectionPoints (Within within_mono)

def initializerIndexPoints {width : Nat} (bits r : Nat) (V : List Nat)
    (outgoing incoming : PaperRowWordModel.Native) (fresh : Table)
    (seed : PaperAffineHash.Seed width) (old : Stores) : List Nat :=
  let searched := run seed (program width bits r V outgoing incoming) (PaperInitialSearchSeed.stores fresh old)
  installIndexPoints bits r V.length searched.value.1.2.2 searched.value.1.1 fresh seed searched.value.2

theorem initializer_index_banks {width : Nat} (bits r : Nat) (V : List Nat) (E : Nat → Nat → Bool)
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
    ∀ seed, Within (60000*(PaperTimeClausesModel.graphSize E V+1))
      (initializerIndexPoints bits r V (PaperRowWordModel.native graph.outgoing)
        (PaperRowWordModel.native graph.incoming) fresh seed (old seed)) := by
  let p := program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
  let view := meaning p (PaperInitialSearchSeed.records input) (PaperInitialSearchSeed.cursors control)
  let searched := fun seed => run seed p (PaperInitialSearchSeed.stores fresh (old seed))
  let order := view.answer.1
  let history := History.run E 1 order (Size.initial r V)
  have checked := search_entry_ready_with_selected (width:=width) bits r V E graph hg support root unique input control
    fresh old given out inc outKeys inKeys hout hin hw labels wordRoom dictionaryRoom
  obtain ⟨rooted,_,⟨state,live,logical,rep,inventory,registers,slot,_,_⟩,_,doneKeys,scratch,margin,actual,_,_,keys⟩ := checked
  have closed := PaperGraphSupport.support_closed E V support
  have orderReady : Ready E r V order history := by
    have nonempty : order≠[] := by
      intro empty
      have first : order.head?=some r := rooted.1
      rw [empty] at first
      cases first
    exact ready_prefix E r V order root unique nonempty rooted.2.2.2
  have capacity : 16*PaperInitialSearchFacts.volume graph V+64<2^bits :=
    PaperMemberWordModel.cell_bound bits _ wordRoom
  have count := PaperInitialSearchFacts.count_bound graph V
  have vertices : V.length<2^bits := by omega
  have size : 7<2^bits := by omega
  have coded (v) (member : v∈V) : v<2^bits := PaperMemberWordModel.vertex_bound bits v (labels v member)
  have frames := PaperWholeSpaceRowFrame.initial_search width bits r V (PaperRowWordModel.native graph.outgoing)
    (PaperRowWordModel.native graph.incoming) (PaperInitialSearchSeed.records input) (PaperInitialSearchSeed.cursors control)
  have outgoing : PaperWholeSpaceGraphInventory.OnlyRows bits V (view.records .outgoing) := by
    rw [show view.records .outgoing=input .outgoing from frames .outgoing (Or.inl rfl)]
    exact outKeys
  have incoming : PaperWholeSpaceGraphInventory.OnlyRows bits V (view.records .incoming) := by
    rw [show view.records .incoming=input .incoming from frames .incoming (Or.inr rfl)]
    exact inKeys
  let G := PaperTimeClausesModel.graphSize E V
  have occupied := PaperWholeSpaceResumeOccupancy.prefix_banks (width:=width) bits E r V order history
    state graph view.records live orderReady logical (Equiv.refl _) root unique support hg rep inventory keys scratch
    doneKeys outgoing incoming (fun bank => (((actual (PaperAffineHash.sample width 0 0)).1 bank).1).words)
  have peak := install_index_peak (width:=width) bits r E V order live state graph fresh view.records view.cursors
    (fun seed => (searched seed).value.2) (fun seed => (actual seed).1) root unique closed rooted logical rep inventory
    scratch hw size vertices coded slot margin (27*G+38) occupied
  have n : V.length≤G := by change V.length≤V.length+Size.arcs E V; omega
  have fits : 1024*((27*G+38)+V.length+16)≤60000*(G+1) := by omega
  intro seed
  have sameOrder : (searched seed).value.1.1=order := congrArg Prod.fst (actual seed).2
  have sameSlot : (searched seed).value.1.2.2=state.base.nextSlot :=
    congrArg Prod.snd ((congrArg Prod.snd (actual seed).2).trans registers)
  change Within _ (installIndexPoints bits r V.length (searched seed).value.1.2.2 (searched seed).value.1.1
    fresh seed (searched seed).value.2)
  rw [sameSlot,sameOrder]
  exact within_mono (peak seed) fits

end DynamicLexBFS.PaperWholeSpaceInitialSearch
