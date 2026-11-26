module
public import PaperInitialSearchFacts

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Construct two empty dynamic dictionaries and execute the existing
root-isolated certificate seed. Graph dictionaries are input data. Fresh
certificate/done models and the visited-index law are derived here. -/
namespace DynamicLexBFS.PaperInitialSearchSeed
open PaperBankProgram PaperHashBuckets PaperHashChain PaperLinearCursor

def stores (fresh : Table) (old : Stores) : Stores
  | .certificate | .done => (PaperLinearHistory.create fresh).value
  | .outgoing => old .outgoing
  | .incoming => old .incoming

def records (old : Records) : Records
  | .certificate | .done => []
  | .outgoing => old .outgoing
  | .incoming => old .incoming

def cursors (old : Cursors) : Cursors
  | .certificate | .done => ⟨0,0⟩
  | .outgoing => old .outgoing
  | .incoming => old .incoming

theorem models {width : Nat} (fresh : Table) (old : PaperAffineHash.Seed width → Stores) (input : Records) (control : Cursors)
    (given : ∀ seed bank,bank=.outgoing ∨ bank=.incoming →
      PaperLinearDictionary.Model seed (old seed bank) (input bank) ∧ (old seed bank).cursor=control bank) :
    ∀ seed,Models seed (stores fresh (old seed)) (records input) (cursors control) := by
  intro seed bank
  cases bank with
  | certificate => exact ⟨PaperLinearHistory.create_correct seed fresh,rfl⟩
  | done => exact ⟨PaperLinearHistory.create_correct seed fresh,rfl⟩
  | outgoing => exact given seed .outgoing (Or.inl rfl)
  | incoming => exact given seed .incoming (Or.inr rfl)

def program (width bits r : Nat) (V : List Nat) : Program width (Nat × Nat) :=
  lift .certificate (PaperRecordingWordSeed.create width bits r V)

theorem correct {width : Nat} (bits r : Nat) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (input : Records) (control : Cursors) (emptyCert : input .certificate=[]) (emptyDone : input .done=[])
    (outRep : PaperRowWordModel.Rep bits (input .outgoing) graph.outgoing)
    (inRep : PaperRowWordModel.Rep bits (input .incoming) graph.incoming)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hr : PaperMemberWordModel.Vertex bits r)
    (labels : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v) :
    let view := meaning (program width bits r V) input control
    PaperStoredSearchRead.Post bits view.records (InitialState.start r V) graph ∧
      view.answer=((InitialState.start r V).base.certificate.next,(InitialState.start r V).base.nextSlot) ∧
      view.words≤131072*(V.length+1) ∧ view.calls≤16384*(V.length+1) := by
  have source := PaperRecordingWordSeed.create_correct (width:=width) bits r V (control .certificate) hw hsize hr labels
  have base := congrArg Prod.fst (PaperRecordingSeed.create_refines r V).1
  change (PaperRecordingSeed.create r V).value.1=(InitialState.start r V).base at base
  rw [base] at source
  simp only [program,meaning_lift,emptyCert]
  refine ⟨⟨source.1.represented,source.1.closed,?_,?_,PaperInitialSearchFacts.seed_visited r V,?_,?_⟩,source.1.answer,?_,?_⟩
  · rw [PaperInitialSearchFacts.seed_done]
    intro v hv
    change PaperHashBuckets.lookup (input .done) (PaperWordKeys.pack bits 3 0 v)=none
    rw [emptyDone]
    rfl
  · rw [PaperInitialSearchFacts.seed_done]
    intro v node hv found
    cases found
  · exact outRep
  · exact inRep
  · have words:=source.2.1
    change (PaperRequestProgram.meaning (PaperRecordingWordSeed.create width bits r V) (control .certificate) []).words+128≤_
    omega
  · have calls:=source.2.2
    change (PaperRequestProgram.meaning (PaperRecordingWordSeed.create width bits r V) (control .certificate) []).calls+1≤_
    omega

end DynamicLexBFS.PaperInitialSearchSeed
