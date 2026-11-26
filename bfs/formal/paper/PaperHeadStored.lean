module
public import PaperTreeHeads
public import PaperGraphRead

@[expose] public section

/-! D1 / S03.cost: LEX:thm:complexity and LEX:lem:aux. Actual stored
incoming-row reading is inside the executed deletion branch. No neighbor
scan or assumed first-parent answer is supplied as a constant-time primitive. -/
namespace DynamicLexBFS.PaperHeadStored
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def run (ins : Bool) (r : α) (position : PositionStore.Store α) (tree : CircularTree.State α)
    (x y : α) (incoming : CircularIndex.State α α) : Result (CircularTree.State α) :=
  if ins then
    let changed := PaperTreeHeads.insert r position tree x y
    ⟨changed.value,changed.words+64,changed.requests+1⟩
  else if CircularHeadTests.deleteTest r tree x y then
    let adjacent := PaperGraphRead.row incoming y
    let changed := PaperTreeHeads.delete r position tree x y adjacent.value
    ⟨changed.value,adjacent.words+changed.words+128,adjacent.requests+changed.requests+4⟩
  else ⟨tree,128,4⟩

theorem same_tree (ins : Bool) (r : α) (position : PositionStore.Store α) (tree : CircularTree.State α)
    (x y : α) (incoming : CircularIndex.State α α) :
    (run ins r position tree x y incoming).value=
      (CircularHeadProgram.run ins r position tree x y (fun p => (PaperGraphRead.row incoming p).value)).1 := by
  cases ins with
  | true => exact (PaperTreeHeads.insert_refines r position tree x y).1
  | false =>
    by_cases h : CircularHeadTests.deleteTest r tree x y
    · simpa only [run,Bool.false_eq_true,ite_false,ite_eq_left h,CircularHeadProgram.run] using
        (PaperTreeHeads.delete_refines r position tree x y (PaperGraphRead.row incoming y).value).1
    · simp only [run,Bool.false_eq_true,ite_false,ite_eq_right h,CircularHeadProgram.run,CircularHeadDelete.run]

theorem scan_paid (r : α) (position : PositionStore.Store α) (tree : CircularTree.State α)
    (x y : α) (xs : List α) (h : CircularHeadTests.deleteTest r tree x y) :
    xs.length≤(CircularHeadDelete.run r position tree x y xs).2 := by
  have hs := DeletionPrefixScan.scan_charge position ((position x).getD 0) y xs none
  simp only [CircularHeadDelete.run,ite_eq_left h]
  split <;> omega

theorem complete_bound (ins : Bool) (r : α) (position : PositionStore.Store α) (tree : CircularTree.State α)
    (x y : α) (incoming : CircularIndex.State α α) (rows : α → List Nat)
    (hm : CircularIndex.Model incoming rows) :
    units (run ins r position tree x y incoming)≤1048576*
      ((CircularHeadProgram.run ins r position tree x y (fun p => (PaperGraphRead.row incoming p).value)).2+1) := by
  cases ins with
  | true =>
    have h := (PaperTreeHeads.insert_refines r position tree x y).2
    simp only [run,ite_true,CircularHeadProgram.run,units]
    simp only [units] at h;omega
  | false =>
    by_cases h : CircularHeadTests.deleteTest r tree x y
    · have hs := scan_paid r position tree x y (PaperGraphRead.row incoming y).value h
      have hd := (PaperTreeHeads.delete_refines r position tree x y (PaperGraphRead.row incoming y).value).2
      have hr := PaperGraphRead.row_correct_bound incoming rows hm y
      have hb : units (PaperGraphRead.row incoming y)≤8192*((PaperGraphRead.row incoming y).value.length+1) := by
        rw [hr.1];exact hr.2
      simp only [run,Bool.false_eq_true,ite_false,ite_eq_left h,CircularHeadProgram.run,units]
      simp only [units] at hd hb;omega
    · simp only [run,Bool.false_eq_true,ite_false,ite_eq_right h,CircularHeadProgram.run,CircularHeadDelete.run,units]
      decide

end DynamicLexBFS.PaperHeadStored
