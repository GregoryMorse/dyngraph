module
public import PaperTreeEdits

@[expose] public section

/-! Actual head correction and predecessor selection. The index scan pays
for every candidate and best-position read, including failed searches. -/
namespace DynamicLexBFS.PaperTreeHeads
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def choose (position : PositionStore.Store α) (T : Nat) (y : α) (best : Option α) (p : α) : Result (Option α) :=
  if p=y then ⟨best,64,0⟩ else
  match position p with
  | none => ⟨best,64,1⟩
  | some i => if i≤T then
      match best with
      | none => ⟨some p,64,1⟩
      | some b => ⟨if i<(position b).getD 0 then some p else best,64,2⟩
    else ⟨best,64,1⟩

theorem choose_refines (position : PositionStore.Store α) (T : Nat) (y : α) (best : Option α) (p : α) :
    (choose position T y best p).value=DeletionPrefixScan.choose position T y best p ∧
      units (choose position T y best p) ≤ 128 := by
  by_cases he : p=y
  · exact ⟨by simp only [choose,DeletionPrefixScan.choose,ite_eq_left he],
      by simp only [choose,ite_eq_left he,units]; omega⟩
  · cases hp : position p with
    | none => exact ⟨by simp only [choose,DeletionPrefixScan.choose,ite_eq_right he,hp],
        by simp only [choose,ite_eq_right he,hp,units]; omega⟩
    | some i =>
      by_cases hi : i≤T
      · cases best <;> exact ⟨by simp only [choose,DeletionPrefixScan.choose,ite_eq_right he,hp,ite_eq_left hi],
          by simp only [choose,ite_eq_right he,hp,ite_eq_left hi,units]; omega⟩
      · exact ⟨by simp only [choose,DeletionPrefixScan.choose,ite_eq_right he,hp,ite_eq_right hi],
          by simp only [choose,ite_eq_right he,hp,ite_eq_right hi,units]; omega⟩

def scan (position : PositionStore.Store α) (T : Nat) (y : α) : List α → Option α → Result (Option α)
  | [],best => ⟨best,64,0⟩
  | p::ps,best =>
    let next := choose position T y best p
    let rest := scan position T y ps next.value
    ⟨rest.value,next.words+rest.words+64,next.requests+rest.requests⟩

theorem scan_refines (position : PositionStore.Store α) (T : Nat) (y : α) (xs : List α) (best : Option α) :
    (scan position T y xs best).value=(DeletionPrefixScan.scan position T y xs best).1 ∧
    units (scan position T y xs best) ≤ 256*(DeletionPrefixScan.scan position T y xs best).2+64 := by
  induction xs generalizing best with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons p ps ih =>
    have hc := choose_refines position T y best p
    have ht := ih (DeletionPrefixScan.choose position T y best p)
    refine ⟨by simp only [scan,hc.1,ht.1,DeletionPrefixScan.scan],?_⟩
    simp only [scan,hc.1,DeletionPrefixScan.scan,units]
    simp only [units] at hc ht
    omega

def insert (r : α) (position : PositionStore.Store α) (tree : CircularTree.State α) (x y : α) :
    Result (CircularTree.State α) :=
  let T := (position x).getD 0
  if CircularHeadTests.insertTest r position T tree y then
    let out := PaperTreeEdits.reparent r tree x y
    ⟨out.value,out.words+128,out.requests+3⟩
  else ⟨tree,128,3⟩

theorem insert_refines (r : α) (position : PositionStore.Store α) (tree : CircularTree.State α) (x y : α) :
    (insert r position tree x y).value=(CircularHeadInsert.run r position tree x y).1 ∧
    units (insert r position tree x y) ≤ 131072*((CircularHeadInsert.run r position tree x y).2+1) := by
  have h := PaperTreeEdits.reparent_refines r tree x y
  by_cases hb : CircularHeadTests.insertTest r position ((position x).getD 0) tree y=true
  · refine ⟨by simp only [insert,CircularHeadInsert.run,ite_eq_left hb,h.1],?_⟩
    simp only [insert,CircularHeadInsert.run,ite_eq_left hb,units]
    simp only [units] at h
    omega
  · exact ⟨by simp only [insert,CircularHeadInsert.run,ite_eq_right hb],
      by simp only [insert,CircularHeadInsert.run,ite_eq_right hb,units]; omega⟩

def delete (r : α) (position : PositionStore.Store α) (tree : CircularTree.State α)
    (x y : α) (neighbors : List α) : Result (CircularTree.State α) :=
  let T := (position x).getD 0
  if CircularHeadTests.deleteTest r tree x y then
    let cut := PaperTreeEdits.removeEdge r tree x y
    let found := scan position T y neighbors none
    match found.value with
    | none => ⟨cut.value,cut.words+found.words+128,cut.requests+found.requests+4⟩
    | some p =>
      let attached := PaperTreeEdits.addEdge r cut.value p y
      let leveled := PaperTreeEdits.setLevel attached.value y ((attached.value.level p).getD 0+1)
      ⟨leveled.value,cut.words+found.words+attached.words+leveled.words+128,
        cut.requests+found.requests+attached.requests+leveled.requests+5⟩
  else ⟨tree,128,4⟩

theorem delete_refines (r : α) (position : PositionStore.Store α) (tree : CircularTree.State α)
    (x y : α) (neighbors : List α) :
    (delete r position tree x y neighbors).value=(CircularHeadDelete.run r position tree x y neighbors).1 ∧
    units (delete r position tree x y neighbors) ≤ 131072*((CircularHeadDelete.run r position tree x y neighbors).2+1) := by
  by_cases hb : CircularHeadTests.deleteTest r tree x y
  · have hc := PaperTreeEdits.remove_refines r tree x y
    have hf := scan_refines position ((position x).getD 0) y neighbors none
    cases hv : (DeletionPrefixScan.scan position ((position x).getD 0) y neighbors none).1 with
    | none =>
      refine ⟨by simp only [delete,CircularHeadDelete.run,ite_eq_left hb,hc.1,hf.1,hv],?_⟩
      simp only [delete,CircularHeadDelete.run,ite_eq_left hb,hc.1,hf.1,hv,units]
      simp only [units] at hc hf
      omega
    | some p =>
      have ha := PaperTreeEdits.add_refines r (CircularTreeEdges.removeEdge r tree x y).1 p y
      have hl := PaperTreeEdits.level_refines (CircularTreeEdges.addEdge r (CircularTreeEdges.removeEdge r tree x y).1 p y).1 y
        (((CircularTreeEdges.addEdge r (CircularTreeEdges.removeEdge r tree x y).1 p y).1.level p).getD 0+1)
      refine ⟨by simp only [delete,CircularHeadDelete.run,ite_eq_left hb,hc.1,hf.1,hv,ha.1,hl.1],?_⟩
      simp only [delete,CircularHeadDelete.run,ite_eq_left hb,hc.1,hf.1,hv,ha.1,units]
      simp only [units] at hc hf ha hl
      omega
  · exact ⟨by simp only [delete,CircularHeadDelete.run,ite_eq_right hb],
      by simp only [delete,CircularHeadDelete.run,ite_eq_right hb,units]; omega⟩

def run (ins : Bool) (r : α) (position : PositionStore.Store α) (tree : CircularTree.State α)
    (x y : α) (pred : α → List α) : Result (CircularTree.State α) :=
  let out := if ins then insert r position tree x y else delete r position tree x y (pred y)
  ⟨out.value,out.words+64,out.requests+1⟩

theorem run_refines (ins : Bool) (r : α) (position : PositionStore.Store α) (tree : CircularTree.State α)
    (x y : α) (pred : α → List α) :
    (run ins r position tree x y pred).value=(CircularHeadProgram.run ins r position tree x y pred).1 ∧
    units (run ins r position tree x y pred) ≤ 262144*((CircularHeadProgram.run ins r position tree x y pred).2+1) := by
  cases ins with
  | false =>
    have h := delete_refines r position tree x y (pred y)
    refine ⟨by simp only [run,CircularHeadProgram.run,Bool.false_eq_true,ite_false,h.1],?_⟩
    simp only [run,CircularHeadProgram.run,Bool.false_eq_true,ite_false,units]
    simp only [units] at h
    omega
  | true =>
    have h := insert_refines r position tree x y
    refine ⟨by simp only [run,CircularHeadProgram.run,ite_true,h.1],?_⟩
    simp only [run,CircularHeadProgram.run,ite_true,units]
    simp only [units] at h
    omega

end DynamicLexBFS.PaperTreeHeads
