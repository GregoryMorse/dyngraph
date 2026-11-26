module
public import PaperWholeSpaceStoredStep

@[expose] public section

/-! The release-aware stored continuation. Front and reach replies drive
the loop, and actual advance replies feed the next iteration. The source
observation records the emitted suffix, semantic state, and tested row mass. -/
namespace DynamicLexBFS.PaperWholeSpaceStoredFinish
open PaperBankProgram PaperStoredSearchRead PaperWholeSpaceStoredStep

structure SourceResult where
  suffix : List Nat
  state : LeafMachine.State Nat
  work : Nat

def source (succ pred : Nat → List Nat) (r : Nat) : Nat → Nat → LeafMachine.State Nat → SourceResult
  | 0,_,state => ⟨[],state,1⟩
  | fuel+1,time,state =>
    match (IndexedFront.peek state.base.partition).1 with
    | none => ⟨[],state,1⟩
    | some (cell,v) =>
      let weight := PaperStoredSearchWork.weight succ pred v
      if (IndexedReach.test pred r state.visited v).1 then
        let tail := source succ pred r fuel (time+1) (advanced succ state cell v time)
        ⟨v::tail.suffix,tail.state,weight+tail.work⟩
      else ⟨[],state,weight⟩

def finish (width bits r : Nat) (outgoing incoming : PaperRowWordModel.Native) :
    Nat → Nat → Nat → Nat → Program width (List Nat × (Nat × Nat))
  | 0,_,next,slot => .halt ([],next,slot) 64
  | fuel+1,time,next,slot => charge 128 (bind (peek width bits) (fun found =>
      match found with
      | none => .halt ([],next,slot) 64
      | some (cell,v) => bind (reach width bits r v incoming) (fun reached =>
          if reached then bind (advance width bits next slot cell v time outgoing) (fun regs =>
            bind (finish width bits r outgoing incoming fuel (time+1) regs.1 regs.2)
              (fun tail => .halt (v::tail.1,tail.2) 64))
          else .halt ([],next,slot) 64)))

end DynamicLexBFS.PaperWholeSpaceStoredFinish
