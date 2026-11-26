module
public import PaperWholeSpaceOuterDrain
public import PaperWholeSpaceOuterCallerObservation
public import PaperWholeSpaceOuterPopValid

@[expose] public section

namespace DynamicLexBFS.PaperWholeSpaceOuterDrain
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperWholeSpaceOuterCallers

theorem pop_bounds {width : Nat} (bits : Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (order : List Nat) (c : Cursor) (hs : Owns bits records state order)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) :
    let out := meaning (pop width bits) c records
    out.words ≤ 1152 ∧ out.calls ≤ 34 := by
  have ok := pop_correct bits records state order c hs hw hrow
  have old := PaperFrontWordPop.source_bounds state
  have extra (b : Bool) : (if b then 128 else 0) ≤ 128 ∧ (if b then 2 else 0) ≤ 2 := by
    cases b <;> decide
  have bound := extra (dropped state).isSome
  dsimp only
  rw [ok.2.2.1, ok.2.2.2]
  exact ⟨by omega, by omega⟩

theorem empty_order_of_mass (state : IndexedRefinement.State Nat) (cells : Nat → List Nat)
    (order : List Nat) (h : IndexedRefinement.Valid state cells order)
    (hzero : ((order.map cells).flatten).length = 0) : order = [] := by
  cases order with
  | nil => rfl
  | cons cell rest =>
    have hc := List.length_pos_iff.mpr ((h.live cell).mpr List.mem_cons_self)
    simp only [List.map_cons, List.flatten_cons, List.length_append] at hzero
    omega

def SameDrain (budget order : List Nat) (cells : Nat → List Nat)
    (state final : IndexedRefinement.State Nat) : Prop :=
  ∀ reference, IndexedRefinement.Valid reference cells order → state.members=reference.members →
    final.members=(IndexedDrain.drain budget reference).1.members

private theorem pop_members_at (state : IndexedRefinement.State Nat) (cell v : Nat)
    (front : (IndexedFront.peek state).1=some (cell,v)) :
    (IndexedFront.pop state).2.1.members=(IndexedCells.erase state.members v).1 := by
  simp only [IndexedFront.pop,front] <;> split <;> rfl

theorem drain_owns_with_agreement {width : Nat} (bits : Nat) (budget order : List Nat) (cells : Nat → List Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor) (hs : Owns bits records state order)
    (hl : IndexedRefinement.Valid state cells order) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hb : ((order.map cells).flatten).length ≤ budget.length) :
    let out := meaning (program width bits budget) c records
    ∃ final, Owns bits out.records final [] ∧ IndexedRefinement.Valid final (fun _ => []) [] ∧
      PaperMachineFrame.Frame bits records out.records ∧
      out.words ≤ 1216*budget.length+64 ∧ out.calls ≤ 34*budget.length ∧
      SameDrain budget order cells state final := by
  induction budget generalizing order cells records state c with
  | nil =>
    have hm : ((order.map cells).flatten).length = 0 := Nat.eq_zero_of_le_zero hb
    have he := empty_order_of_mass state cells order hl hm
    have hown : Owns bits records state [] := he ▸ hs
    change ∃ final, Owns bits records final [] ∧ IndexedRefinement.Valid final (fun _ => []) [] ∧
      PaperMachineFrame.Frame bits records records ∧ 64 ≤ 64 ∧ 0 ≤ 0 ∧ SameDrain [] order cells state final
    exact ⟨state, hown, IndexedDrain.empty_of_mass state cells order hl hm,
      PaperIndexedWordFrame.keeps_refl _ _, Nat.le_refl _, Nat.le_refl _,fun _ _ same => same⟩
  | cons entry budget ih =>
    let first := meaning (pop width bits) c records
    have hf := pop_certificate_frame bits records state c hs.represented hs.closed hs.cells hw hrow
    have hbnd : first.words ≤ 1152 ∧ first.calls ≤ 34 := pop_bounds bits records state order c hs hw hrow
    cases order with
    | nil =>
      have hpeek : (PaperRecordingFront.peek state).value = none :=
        (PaperRecordingFront.peek_refines state).1.trans
          (congrArg Prod.fst (IndexedFront.peek_empty state cells hl))
      have hraw : (PaperRecordingFront.pop state).value = (none,state) := by
        simp only [PaperRecordingFront.pop, hpeek]
      have hdrop : dropped state = none := by simp only [dropped, hpeek]
      have hp := pop_correct bits records state [] c hs hw hrow
      have ha : first.answer = none := hp.1.trans (congrArg Prod.fst hraw)
      have ho : Owns bits first.records state [] := by
        simpa only [hdrop, hraw, releasedState, Option.isSome_none, Bool.false_eq_true, ite_false] using hp.2.1
      simp only [program, meaning_charge, meaning_bind]
      change ∃ final, Owns bits
        (meaning (match first.answer with
          | none => .halt () 0
          | some _ => program width bits budget) first.cursor first.records).records final [] ∧ _
      rw [ha]
      dsimp only [meaning]
      refine ⟨state, ho, IndexedDrain.empty_of_mass state cells [] hl rfl, hf, ?_, ?_, ?_⟩
      · change first.words + 0 + 64 ≤ 1216 * (entry :: budget).length + 64
        have bound := hbnd.1
        simp only [List.length_cons]
        omega
      · change first.calls + 0 ≤ 34 * (entry :: budget).length
        have bound := hbnd.2
        simp only [List.length_cons]
        omega
      · intro reference represented same
        rw [IndexedDrain.drain_empty (entry::budget) reference cells represented]
        exact same
    | cons cell rest =>
      have nonempty := (hl.live cell).mpr List.mem_cons_self
      cases hv : cells cell with
      | nil => exact (nonempty hv).elim
      | cons vertex more =>
        let mid := releasedState (PaperRecordingFront.pop state).value.2 (dropped state)
        let nextCells := IndexedOwners.eraseMembers cells cell vertex
        let nextOrder := IndexedFront.afterOrder cell rest more
        have hp := pop_front_valid bits cell vertex rest more cells records state c hs hl hv hw hrow
        have nextMass := IndexedDrain.after_mass state cells cell rest vertex more hl hv
        have nextBudget : ((nextOrder.map nextCells).flatten).length ≤ budget.length := by
          have hd : ((nextOrder.map nextCells).flatten).length + 1 = (((cell :: rest).map cells).flatten).length := nextMass
          simp only [List.length_cons] at hb
          omega
        obtain ⟨final, owns, valid, keeps, words, calls, corresponding⟩ :=
          ih nextOrder nextCells first.records mid first.cursor hp.2.1 hp.2.2 nextBudget
        have ha : first.answer = some vertex := hp.1
        simp only [program, meaning_charge, meaning_bind]
        change ∃ final, Owns bits
          (meaning (match first.answer with
            | none => .halt () 0
            | some _ => program width bits budget) first.cursor first.records).records final [] ∧ _
        rw [ha]
        dsimp only
        refine ⟨final, owns, valid, PaperIndexedWordFrame.keeps_trans _ records first.records _ hf keeps, ?_, ?_, ?_⟩
        · change first.words + (meaning (program width bits budget) first.cursor first.records).words + 64 ≤
            1216 * (entry :: budget).length + 64
          have bound := hbnd.1
          simp only [List.length_cons]
          omega
        · change first.calls + (meaning (program width bits budget) first.cursor first.records).calls ≤
            34 * (entry :: budget).length
          have bound := hbnd.2
          simp only [List.length_cons]
          omega

        · intro reference represented same
          let next := (IndexedFront.pop reference).2.1
          have step := IndexedFront.pop_front_correct_cost reference cells cell rest vertex more represented hv
          have front := congrArg Prod.fst (IndexedFront.peek_front state cells cell rest vertex more hl hv)
          have front' := congrArg Prod.fst (IndexedFront.peek_front reference cells cell rest vertex more represented hv)
          have members : mid.members=next.members := by
            change (releasedState (PaperRecordingFront.pop state).value.2 (dropped state)).members=_
            rw [released_members,(PaperRecordingFront.pop_refines state).1]
            rw [pop_members_at state cell vertex front,pop_members_at reference cell vertex front',same]
          simp only [IndexedDrain.drain,step.1]
          exact corresponding next step.2.1 members

theorem drain_owns {width : Nat} (bits : Nat) (budget order : List Nat) (cells : Nat → List Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor) (hs : Owns bits records state order)
    (hl : IndexedRefinement.Valid state cells order) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hb : ((order.map cells).flatten).length ≤ budget.length) :
    let out := meaning (program width bits budget) c records
    ∃ final, Owns bits out.records final [] ∧ IndexedRefinement.Valid final (fun _ => []) [] ∧
      PaperMachineFrame.Frame bits records out.records ∧
      out.words ≤ 1216*budget.length+64 ∧ out.calls ≤ 34*budget.length := by
  obtain ⟨final,owned,valid,frame,words,calls,_⟩ :=
    drain_owns_with_agreement (width:=width) bits budget order cells records state c hs hl hw hrow hb
  exact ⟨final,owned,valid,frame,words,calls⟩

theorem drained_outer_key_count {width : Nat} (bits : Nat) (budget order : List Nat) (cells : Nat → List Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor) (hs : Owns bits records state order)
    (hl : IndexedRefinement.Valid state cells order) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hb : ((order.map cells).flatten).length ≤ budget.length) (hr : PaperHashHistory.WellFormed width records) :
    (PaperWholeSpaceOuterSplice.outerKeys bits (meaning (program width bits budget) c records).records).length ≤ 2 := by
  obtain ⟨_, h, _⟩ := drain_owns bits budget order cells records state c hs hl hw hrow hb
  have hm := meaning_wellFormed (program width bits budget) c records hr
  exact PaperWholeSpaceOuterSplice.contains_outer_keys bits [0] _ h.supported hm.1

end DynamicLexBFS.PaperWholeSpaceOuterDrain
