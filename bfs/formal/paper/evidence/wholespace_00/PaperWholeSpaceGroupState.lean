module
public import PaperWholeSpaceWalkSafe

@[expose] public section

/-! Whole-call D4: exact owned grouping keys, buckets and labels.
The resident group footprint allows simultaneous old/reversed lists and
result headers. Internal dictionary migration is composed separately. -/
namespace DynamicLexBFS.PaperWholeSpaceGroupState

def valid (state : FringeGrouping.State Nat) : Prop :=
  state.keys.Nodup ∧ (∀ k,state.seen k=true ↔ k∈state.keys) ∧
    ∀ k,k∉state.keys → state.bucket k=[]

def members (state : FringeGrouping.State Nat) : Nat :=
  (state.keys.map (fun k => (state.bucket k).length)).sum

def words (state : FringeGrouping.State Nat) : Nat :=
  16*state.keys.length+8*members state+2*PaperCertificateSpaceModel.indexWords state.keys.length+64

def labels (F : MemoWalk.Forest) (input : List (Nat × Nat)) : List (Nat × Nat) :=
  List.zip (input.map Prod.fst) (FringeProgram.batch F (input.map Prod.snd) (fun _ => none)).answers

end DynamicLexBFS.PaperWholeSpaceGroupState
