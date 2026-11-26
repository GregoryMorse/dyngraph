module
public import PaperWholeSpaceOwnedClear

@[expose] public section

/-! Whole-call D4: ghost observations of the ACTUAL FringeProgram walk,
batch and grouping calls. The lists are proof data, not runtime storage.
Stack entries are only the pending uncached later-node continuations.
The final fringe result exports groups but no memo or continuation frames. -/
namespace DynamicLexBFS.PaperWholeSpaceWalk

structure Point where
  memo : MemoWalk.Memo
  stack : List Nat

def memoSafe (F : MemoWalk.Forest) (memo : MemoWalk.Memo) : Prop :=
  ∀ x y,memo x=some y → F.later x=true
def stackSafe (F : MemoWalk.Forest) (stack : List Nat) : Prop :=
  stack.Nodup ∧ ∀ x,x∈stack → F.later x=true
def higher (F : MemoWalk.Forest) (x : Nat) (stack : List Nat) : Prop :=
  ∀ a,a∈stack → F.height x<F.height a

def walkPoints (F : MemoWalk.Forest) (x : Nat) (memo : MemoWalk.Memo) (stack : List Nat) : List Point :=
  if _hp : F.later x then
    match memo x with
    | some _ => [⟨memo,stack⟩]
    | none =>
      let out:=FringeProgram.walk F (F.parent x) memo
      ⟨memo,x::stack⟩::(walkPoints F (F.parent x) memo (x::stack)++
        [⟨out.memo,x::stack⟩,⟨MemoWalk.put out.memo x out.answer,stack⟩])
  else [⟨memo,stack⟩]
termination_by F.height x
decreasing_by exact F.decreases x _hp

def batchPoints (F : MemoWalk.Forest) : List Nat → MemoWalk.Memo → List Point
  | [],memo => [⟨memo,[]⟩]
  | x::xs,memo => walkPoints F x memo []++batchPoints F xs (FringeProgram.walk F x memo).memo

def groupPoints : List (Nat × Nat) → FringeGrouping.State Nat → List (FringeGrouping.State Nat)
  | [],state => [state]
  | z::zs,state => state::groupPoints zs (FringeGrouping.add state z)

def memoKeys (limit : Nat) (memo : MemoWalk.Memo) : List Nat :=
  (List.range limit).filter (fun i => (memo i).isSome)

def walkWords (limit : Nat) (point : Point) : Nat :=
  32*point.stack.length+PaperCertificateSpaceModel.indexWords (memoKeys limit point.memo).length+32

end DynamicLexBFS.PaperWholeSpaceWalk
