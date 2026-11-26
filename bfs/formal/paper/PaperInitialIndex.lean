module
public import PaperInitialSearch
public import PaperInitialTree

@[expose] public section

/-! Order/position/rank indices are built from the computed search result;
actual list counts, not free length or supplied output contracts, are paid. -/
namespace DynamicLexBFS.PaperInitialIndex
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def global (xs : List α) : Result (GlobalOrder.State α) :=
  let linked := PaperActiveOrder.append (IndexedLinks.empty none) xs
  let positioned := PaperOuterModel.positionWrite (fun _ => none) 1 xs
  let counted := PaperRecordingRecord.count xs
  ⟨⟨linked.value,positioned.value,counted.value⟩,linked.words+positioned.words+counted.words+128,
    linked.requests+positioned.requests+counted.requests⟩

theorem global_refines (xs : List α) :
    (global xs).value=(GlobalOrder.create xs).1 ∧ units (global xs) ≤ 16384*((GlobalOrder.create xs).2+1) := by
  have hl := PaperActiveOrder.append_refines (IndexedLinks.empty none) xs
  have hp := PaperOuterModel.positionWrite_refines (fun _ => none) 1 xs
  have hn := PaperRecordingRecord.count_refines xs
  have hv := GraphMeasure.count_correct_cost xs
  refine ⟨by simp only [global,hl.1,hp.1,hn.1,hv,GlobalOrder.create,OrderLinks.create,PositionStore.create],?_⟩
  simp only [global,GlobalOrder.create,OrderLinks.create,PositionStore.create,units]
  simp only [units] at hl hp hn
  omega

def order (succ pred : α → List α) (r : α) (V : List α) : Result (List α × OrderCore.State α) :=
  let searched := PaperInitialSearch.search succ pred r V
  let indexed := global searched.value.1
  let counted := PaperRecordingRecord.count V
  ⟨(searched.value.1,⟨searched.value.2,indexed.value,counted.value⟩),
    searched.words+indexed.words+counted.words+128,searched.requests+indexed.requests+counted.requests⟩

theorem order_refines (succ pred : α → List α) (r : α) (V : List α) :
    (order succ pred r V).value=((OrderCore.create succ pred r V).suffix,(OrderCore.create succ pred r V).state) ∧
    units (order succ pred r V) ≤ 2097152*((OrderCore.create succ pred r V).charge+V.length+1) := by
  have hs := PaperInitialSearch.search_refines succ pred r V
  have hg := global_refines (InitialSearch.search succ pred r V).suffix
  have hn := PaperRecordingRecord.count_refines V
  have hv := GraphMeasure.count_correct_cost V
  refine ⟨by simp only [order,hs.1,hg.1,hn.1,hv,OrderCore.create],?_⟩
  simp only [order,hs.1,OrderCore.create,units]; simp only [units] at hs hg hn; omega

def rank (succ pred : α → List α) (r : α) (V : List α) : Result (List α × RankCore.State α) :=
  let built := order succ pred r V
  let ranked := PaperOuterModel.rankWrite (fun _ => none) 1 built.value.1
  ⟨(built.value.1,⟨built.value.2,ranked.value⟩),built.words+ranked.words+64,built.requests+ranked.requests⟩

theorem rank_refines (succ pred : α → List α) (r : α) (V : List α) :
    (rank succ pred r V).value=((RankCore.create succ pred r V).suffix,(RankCore.create succ pred r V).state) ∧
    units (rank succ pred r V) ≤ 4194304*((RankCore.create succ pred r V).charge+V.length+1) := by
  have hb := order_refines succ pred r V
  have hi := PaperOuterModel.rankWrite_refines (fun _ => none) 1 (OrderCore.create succ pred r V).suffix
  refine ⟨by simp only [rank,hb.1,hi.1,RankCore.create,RankStore.create],?_⟩
  simp only [rank,hb.1,RankCore.create,RankStore.create,units]; simp only [units] at hb hi; omega

def circular (succ pred : α → List α) (r : α) (V : List α) : Result (List α × CircularCore.State α) :=
  let built := rank succ pred r V
  let tree := PaperInitialTree.create r succ built.value.1
  ⟨(built.value.1,⟨built.value.2,tree.value⟩),built.words+tree.words+64,built.requests+tree.requests⟩

theorem circular_refines (succ pred : α → List α) (r : α) (V : List α) :
    (circular succ pred r V).value=((CircularInit.create succ pred r V).suffix,(CircularInit.create succ pred r V).state) ∧
    units (circular succ pred r V) ≤ 8388608*((CircularInit.create succ pred r V).charge+V.length+1) := by
  have hb := rank_refines succ pred r V
  have ht := PaperInitialTree.create_refines r succ (RankCore.create succ pred r V).suffix
  refine ⟨by simp only [circular,hb.1,ht.1,CircularInit.create],?_⟩
  simp only [circular,hb.1,CircularInit.create,units]; simp only [units] at hb ht; omega

end DynamicLexBFS.PaperInitialIndex
