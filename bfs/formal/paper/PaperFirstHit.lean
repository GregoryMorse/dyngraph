module
public import PaperTreeEdits

@[expose] public section

/-! Cost the actual first-hit adjacency passes, including visited/hit tests,
parent/root/position queries, assignment and graph-row lookup. -/
namespace DynamicLexBFS.PaperFirstHit
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def settled (r : α) (position : PositionStore.Store α) (T : Nat) (state : CircularTree.State α) (v : α) : Result Bool :=
  match state.parent v with
  | none => ⟨false,64,1⟩
  | some p => if p=r then
      let edge := PaperTreeEdits.rootEdge r state v
      ⟨edge.value,edge.words+64,edge.requests+1⟩
    else ⟨PrefixVisited.prefixFlag position T p,64,2⟩

theorem settled_refines (r : α) (position : PositionStore.Store α) (T : Nat) (state : CircularTree.State α) (v : α) :
    (settled r position T state v).value=CircularFirstHit.settled r position T state v ∧
    units (settled r position T state v) ≤ 512 := by
  cases hp : state.parent v with
  | none => exact ⟨by simp only [settled,CircularFirstHit.settled,hp],by simp only [settled,hp,units]; omega⟩
  | some p =>
    by_cases he : p=r
    · have h := PaperTreeEdits.rootEdge_refines r state v
      refine ⟨by simp only [settled,CircularFirstHit.settled,hp,ite_eq_left he,h.1],?_⟩
      simp only [settled,hp,ite_eq_left he,units]; simp only [units] at h; omega
    · exact ⟨by simp only [settled,CircularFirstHit.settled,hp,ite_eq_right he],
        by simp only [settled,hp,ite_eq_right he,units]; omega⟩

def step (r : α) (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p v : α) (state : CircularFirstHit.State α) : Result (CircularFirstHit.State α) :=
  if visited v || state.hit v then ⟨state,64,2⟩ else
    let fixed := settled r position T state.tree v
    if fixed.value then
      ⟨⟨state.tree,IndexedReach.mark state.hit v⟩,fixed.words+64,fixed.requests+3⟩
    else
      let assigned := PaperTreeEdits.assign r state.tree p v
      ⟨⟨assigned.value,IndexedReach.mark state.hit v⟩,fixed.words+assigned.words+64,
        fixed.requests+assigned.requests+3⟩

theorem step_refines (r : α) (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p v : α) (state : CircularFirstHit.State α) :
    (step r position T visited p v state).value=(CircularFirstHit.step r position T visited p v state).1 ∧
    units (step r position T visited p v state) ≤ 131072*(CircularFirstHit.step r position T visited p v state).2 := by
  by_cases hb : (visited v || state.hit v)=true
  · exact ⟨by simp only [step,CircularFirstHit.step,ite_eq_left hb],
      by simp only [step,CircularFirstHit.step,ite_eq_left hb,units]; omega⟩
  · have hs := settled_refines r position T state.tree v
    by_cases hf : CircularFirstHit.settled r position T state.tree v=true
    · refine ⟨by simp only [step,CircularFirstHit.step,ite_eq_right hb,hs.1,ite_eq_left hf],?_⟩
      simp only [step,CircularFirstHit.step,ite_eq_right hb,hs.1,ite_eq_left hf,units]
      simp only [units] at hs
      omega
    · have ha := PaperTreeEdits.assign_refines r state.tree p v
      refine ⟨by simp only [step,CircularFirstHit.step,ite_eq_right hb,hs.1,ite_eq_right hf,ha.1],?_⟩
      simp only [step,CircularFirstHit.step,ite_eq_right hb,hs.1,ite_eq_right hf,units]
      simp only [units] at hs ha
      omega

def row (r : α) (position : PositionStore.Store α) (T : Nat) (visited : α → Bool) (p : α) :
    List α → CircularFirstHit.State α → Result (CircularFirstHit.State α)
  | [],state => ⟨state,64,0⟩
  | v::vs,state =>
    let next := step r position T visited p v state
    let rest := row r position T visited p vs next.value
    ⟨rest.value,next.words+rest.words+64,next.requests+rest.requests⟩

theorem row_refines (r : α) (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p : α) (xs : List α) (state : CircularFirstHit.State α) :
    (row r position T visited p xs state).value=(CircularFirstHitRow.run r position T visited p xs state).1 ∧
    units (row r position T visited p xs state) ≤ 262144*(CircularFirstHitRow.run r position T visited p xs state).2+64 := by
  induction xs generalizing state with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    have hs := step_refines r position T visited p v state
    have ht := ih (CircularFirstHit.step r position T visited p v state).1
    refine ⟨by simp only [row,hs.1,ht.1,CircularFirstHitRow.run],?_⟩
    simp only [row,hs.1,CircularFirstHitRow.run,units]
    simp only [units] at hs ht
    omega

def run (r : α) (position : PositionStore.Store α) (T : Nat) (succ : α → List α) :
    List α → CircularFirstHitResume.State α → Result (CircularFirstHitResume.State α)
  | [],state => ⟨state,64,0⟩
  | p::ps,state =>
    let visited := IndexedReach.mark state.visited p
    let first := row r position T visited p (succ p) state.fields
    let rest := run r position T succ ps ⟨first.value,visited⟩
    ⟨rest.value,first.words+rest.words+64,first.requests+rest.requests+2⟩

theorem run_refines (r : α) (position : PositionStore.Store α) (T : Nat) (succ : α → List α)
    (xs : List α) (state : CircularFirstHitResume.State α) :
    (run r position T succ xs state).value=(CircularFirstHitResume.run r position T succ xs state).1 ∧
    units (run r position T succ xs state) ≤ 524288*(CircularFirstHitResume.run r position T succ xs state).2+64 := by
  induction xs generalizing state with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons p ps ih =>
    have hf := row_refines r position T (IndexedReach.mark state.visited p) p (succ p) state.fields
    have ht := ih ⟨(CircularFirstHitRow.run r position T (IndexedReach.mark state.visited p) p (succ p) state.fields).1,
      IndexedReach.mark state.visited p⟩
    refine ⟨by simp only [run,hf.1,ht.1,CircularFirstHitResume.run],?_⟩
    simp only [run,hf.1,CircularFirstHitResume.run,units]
    simp only [units] at hf ht
    omega

theorem run_represents (r : α) (position : PositionStore.Store α) (T : Nat) (succ : α → List α)
    (xs : List α) (state : CircularFirstHitResume.State α) (marked : α → Bool)
    (hv : state.visited=PaperPrefixView.view position T marked) :
    ∃ finalMarked, (CircularFirstHitResume.run r position T succ xs state).1.visited=
      PaperPrefixView.view position T finalMarked := by
  induction xs generalizing state marked with
  | nil => exact ⟨marked,hv⟩
  | cons p ps ih =>
    have hmark := (PaperPrefixView.mark_spec position T marked p).1
    simp only [PaperPrefixView.mark] at hmark
    have hs : IndexedReach.mark state.visited p=PaperPrefixView.view position T (IndexedReach.mark marked p) := by
      rw [hv,← hmark]
    obtain ⟨finalMarked,ht⟩ := ih
      ⟨(CircularFirstHitRow.run r position T (IndexedReach.mark state.visited p) p (succ p) state.fields).1,
        IndexedReach.mark state.visited p⟩ (IndexedReach.mark marked p) hs
    exact ⟨finalMarked,by simpa only [CircularFirstHitResume.run] using ht⟩

end DynamicLexBFS.PaperFirstHit
