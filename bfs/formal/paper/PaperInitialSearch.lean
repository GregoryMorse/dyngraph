module
public import PaperActiveCache

@[expose] public section

/-! S03.cost / LEX:thm:complexity: automatic initialization executes the
root step and the SAME automatic continuation. No valid order is supplied. -/
namespace DynamicLexBFS.PaperInitialSearch
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def start (r : α) (V : List α) : Result (LeafMachine.State α) :=
  let seeded := PaperRecordingSeed.create r V
  ⟨⟨seeded.value.1,fun _ => false,seeded.value.2⟩,seeded.words+64,seeded.requests⟩

theorem start_refines (r : α) (V : List α) :
    (start r V).value=InitialState.start r V ∧ units (start r V) ≤ 16384*(V.length+1) := by
  have hs := PaperRecordingSeed.create_refines r V
  refine ⟨?_,?_⟩
  · simp only [start,hs.1,InitialState.start,StoredUpdate.start]
    rfl
  · simp only [start,units]; simp only [units] at hs; omega

def search (succ pred : α → List α) (r : α) (V : List α) : Result (List α × LeafMachine.State α) :=
  let begun := start r V
  let counted := PaperRecordingRecord.count V
  let front := PaperRecordingFront.peek begun.value.base.partition
  match front.value with
  | none => ⟨([],begun.value),begun.words+counted.words+front.words+128,
      begun.requests+counted.requests+front.requests⟩
  | some (source,v) =>
    let advanced := PaperLeafStep.advance succ begun.value source v 1
    let out := PaperLeafFinish.finish succ pred r counted.value 2 advanced.value
    ⟨(v::out.value.1,out.value.2),begun.words+counted.words+front.words+advanced.words+out.words+128,
      begun.requests+counted.requests+front.requests+advanced.requests+out.requests⟩

theorem search_refines (succ pred : α → List α) (r : α) (V : List α) :
    (search succ pred r V).value=((InitialSearch.search succ pred r V).suffix,(InitialSearch.search succ pred r V).state) ∧
    units (search succ pred r V) ≤ 1048576*((InitialSearch.search succ pred r V).charge+V.length+1) := by
  have hs := start_refines r V
  have hn := PaperRecordingRecord.count_refines V
  have hv := GraphMeasure.count_correct_cost V
  have hp := PaperRecordingFront.peek_refines (InitialState.start r V).base.partition
  dsimp only [InitialState.start] at hs hp
  cases hf : (IndexedFront.peek (InitialState.start r V).base.partition).1 with
  | none =>
    dsimp only [InitialState.start] at hf
    refine ⟨?_,?_⟩
    · simp only [search,hs.1,hp.1,hf,InitialSearch.search]
    · simp only [search,hs.1,hp.1,hf,units,InitialSearch.search]
      simp only [units] at hs hn hp
      omega
  | some pair =>
    rcases pair with ⟨source,v⟩
    have ha := PaperLeafStep.advance_refines succ (InitialState.start r V) source v 1
    have hc := PaperLeafStep.advance_normalizes succ (InitialState.start r V) source v 1
    have ht := PaperLeafFinish.finish_refines succ pred r V.length 2
      (LeafMachine.advance succ (InitialState.start r V) source v 1).1
    dsimp only [InitialState.start] at hf ha hc ht
    refine ⟨?_,?_⟩
    · simp only [search,hs.1,hn.1,hv,hp.1,hf,ha.1,ht.1,InitialSearch.search]
    · simp only [search,hs.1,hn.1,hv,hp.1,hf,ha.1,units,InitialSearch.search]
      simp only [units] at hs hn hp hc ht
      omega

end DynamicLexBFS.PaperInitialSearch
