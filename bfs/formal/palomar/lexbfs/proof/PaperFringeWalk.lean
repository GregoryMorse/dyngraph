module
public import PaperCutPreparation

@[expose] public section

/-! S03.cost, LEX:lem:fringe/LEX:thm:complexity. Parent and birth queries
are indexed heap operations when instantiated by StoredExecutable.forest.
The strict decrease is derived there from the actual supported certificate.
No fresh-node ghost list is computed by these clients. -/
namespace DynamicLexBFS.PaperFringeWalk
open PaperVerifierMeter

def walk (F : MemoWalk.Forest) (x : Nat) (memo : MemoWalk.Memo) :
    Result (Nat × MemoWalk.Memo) :=
  if _hp : F.later x then
    match memo x with
    | some y => ⟨(y,memo),64,2⟩
    | none =>
      let out := walk F (F.parent x) memo
      ⟨(out.value.1,MemoWalk.put out.value.2 x out.value.1),out.words+64,out.requests+4⟩
  else ⟨(x,memo),64,1⟩
termination_by F.height x
decreasing_by exact F.decreases x _hp

theorem walk_refines (F : MemoWalk.Forest) (x : Nat) (memo : MemoWalk.Memo) :
    (walk F x memo).value=((FringeProgram.walk F x memo).answer,(FringeProgram.walk F x memo).memo) ∧
    units (walk F x memo) ≤ 128*(FringeProgram.walk F x memo).cost ∧
    1 ≤ (FringeProgram.walk F x memo).cost := by
  induction hx : F.height x using Nat.strongRecOn generalizing x memo with
  | ind n ih =>
    rw [walk,FringeProgram.walk]
    split
    · rename_i hp
      cases hm : memo x with
      | some y => exact ⟨rfl,by change 66 ≤ 256; decide,by change 1 ≤ 2; decide⟩
      | none =>
        have hh := ih (F.height (F.parent x)) (by have := F.decreases x hp; omega)
          (F.parent x) memo rfl
        refine ⟨?_,?_,?_⟩
        · dsimp only
          rw [hh.1]
        · dsimp only [units]
          simp only [units] at hh
          omega
        · dsimp only; omega
    · exact ⟨rfl,by change 65 ≤ 128; decide,by change 1 ≤ 1; decide⟩

def batch (F : MemoWalk.Forest) : List Nat → MemoWalk.Memo → Result (List Nat × MemoWalk.Memo)
  | [],memo => ⟨([],memo),64,0⟩
  | x::xs,memo =>
    let first := walk F x memo
    let tail := batch F xs first.value.2
    ⟨(first.value.1::tail.value.1,tail.value.2),first.words+tail.words+64,
      first.requests+tail.requests⟩

theorem batch_refines (F : MemoWalk.Forest) (xs : List Nat) (memo : MemoWalk.Memo) :
    (batch F xs memo).value=((FringeProgram.batch F xs memo).answers,(FringeProgram.batch F xs memo).memo) ∧
    units (batch F xs memo) ≤ 256*(FringeProgram.batch F xs memo).cost+64 := by
  induction xs generalizing memo with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons x xs ih =>
    have hw := walk_refines F x memo
    have ht := ih (FringeProgram.walk F x memo).memo
    refine ⟨?_,?_⟩
    · simp only [batch,hw.1,ht.1,FringeProgram.batch]
    · simp only [batch,hw.1,FringeProgram.batch,units]
      simp only [units] at hw ht
      omega

end DynamicLexBFS.PaperFringeWalk
