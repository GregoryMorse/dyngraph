module
public import PaperWholeSpaceOuterPop

@[expose] public section

namespace DynamicLexBFS.PaperWholeSpaceOuterCallers
open PaperHashBuckets PaperLinearCursor PaperRequestProgram

theorem front_dropped (state : IndexedRefinement.State Nat) (cells : Nat → List Nat)
    (cell v : Nat) (rest vs : List Nat) (h : IndexedRefinement.Valid state cells (cell :: rest))
    (hv : cells cell = v :: vs) :
    dropped state = (if vs = [] then some cell else none) := by
  have hpeek : (PaperRecordingFront.peek state).value = some (cell,v) :=
    (PaperRecordingFront.peek_refines state).1.trans
      (congrArg Prod.fst (IndexedFront.peek_front state cells cell rest v vs h hv))
  have owner : state.members.owner v = some cell := (h.members.1 v cell).mpr (by simp [hv])
  have hm := (IndexedCells.erase_correct_cost state.members cells v cell h.members owner).1
  have he := IndexedCells.empty_cell_iff (IndexedCells.erase state.members v).1
    (IndexedOwners.eraseMembers cells cell v) hm cell
  have test : (PaperRecordingCells.emptyCell (PaperRecordingCells.erase state.members v).value cell).value =
      IndexedCells.emptyCell (IndexedCells.erase state.members v).1 cell := by
    rw [(PaperRecordingCells.erase_refines state.members v).1]
    exact (PaperRecordingCells.empty_refines (IndexedCells.erase state.members v).1 cell).1
  by_cases hvs : vs = []
  · have hguard := he.mpr (by simp [IndexedOwners.eraseMembers, hv, hvs])
    simp only [dropped, hpeek, test, hguard, ite_true, ite_eq_left hvs]
  · have hguard : IndexedCells.emptyCell (IndexedCells.erase state.members v).1 cell = false := by
      apply Bool.eq_false_iff.mpr
      intro htrue
      exact hvs (by simpa [IndexedOwners.eraseMembers, hv] using he.mp htrue)
    simp only [dropped, hpeek, test, hguard, Bool.false_eq_true, ite_false, ite_eq_right hvs]

theorem released_members (state : IndexedRefinement.State Nat) (slot : Option Nat) :
    (releasedState state slot).members = state.members := by
  cases slot <;> rfl

theorem live_slots_le_members (cells : Nat → List Nat) (order : List Nat)
    (h : ∀ cell ∈ order, cells cell ≠ []) : order.length ≤ ((order.map cells).flatten).length := by
  induction order with
  | nil => exact Nat.zero_le _
  | cons cell rest ih =>
    have hcell := List.length_pos_iff.mpr (h cell List.mem_cons_self)
    have hrest := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.length_append]
    omega

theorem live_outer_keys {width : Nat} (bits : Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (cells : Nat → List Nat) (order : List Nat)
    (hl : IndexedRefinement.Valid state cells order) (ho : Owns bits records state order)
    (hf : PaperHashHistory.WellFormed width records) :
    (PaperWholeSpaceOuterSplice.outerKeys bits records).length ≤ 2 * (((order.map cells).flatten).length + 1) := by
  have cardinal := live_slots_le_members cells order (fun slot h => (hl.live slot).mpr h)
  have count := PaperWholeSpaceOuterSplice.contains_outer_keys bits (0 :: order) records ho.supported hf.1
  simp only [List.length_cons] at count
  omega

theorem pop_front_valid {width : Nat} (bits cell v : Nat) (rest vs : List Nat) (cells : Nat → List Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hs : Owns bits records state (cell :: rest)) (hl : IndexedRefinement.Valid state cells (cell :: rest))
    (hv : cells cell = v :: vs) (hw : 2*bits+3≤width) (hrow : 1<2^bits) :
    let out := meaning (pop width bits) c records
    let final := releasedState (PaperRecordingFront.pop state).value.2 (dropped state)
    let order := IndexedFront.afterOrder cell rest vs
    out.answer = some v ∧ Owns bits out.records final order ∧
      IndexedRefinement.Valid final (IndexedOwners.eraseMembers cells cell v) order := by
  let final := releasedState (PaperRecordingFront.pop state).value.2 (dropped state)
  let order := IndexedFront.afterOrder cell rest vs
  have h := pop_correct bits records state (cell :: rest) c hs hw hrow
  have raw := (PaperRecordingFront.pop_refines state).1
  have hmodel := IndexedFront.pop_front_correct_cost state cells cell rest v vs hl hv
  have horder : (if (dropped state).isSome then (cell :: rest).tail else cell :: rest) = order := by
    rw [front_dropped state cells cell v rest vs hl hv]
    by_cases he : vs = [] <;> simp [order, IndexedFront.afterOrder, he]
  have hout : Owns bits (meaning (pop width bits) c records).records final order := horder ▸ h.2.1
  have hanswer : (PaperRecordingFront.pop state).value.1 = some v :=
    (congrArg Prod.fst raw).trans hmodel.1
  have hmem : final.members = (IndexedFront.pop state).2.1.members :=
    (released_members _ _).trans (congrArg (fun a => a.2.members) raw)
  refine ⟨h.1.trans hanswer, hout, ⟨?_, hout.live, hmodel.2.1.live⟩⟩
  rw [hmem]
  exact hmodel.2.1.members

end DynamicLexBFS.PaperWholeSpaceOuterCallers
