module
public import PaperWholeSpaceGraphBounds

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Actual dictionary request/repair
observations, including chain copies, old/new overlap and the OLD cursor's
post-request table. These are dictionary-internal words; callers' answers,
syntax, ghost semantic records and continuations are not allocated here. -/
namespace DynamicLexBFS.PaperWholeSpaceDictionary
open PaperHashBuckets PaperHashChain PaperAffineHash PaperLinearCursor
open PaperCertificateSpaceModel PaperLinearDictionary PaperRequestProgram

def lookupFrames (frames : Nat) : List Entry → Nat → List Nat
  | [],_ => [frames]
  | (key,_)::rest,query => if key=query then [frames]
    else frames::(lookupFrames (frames+1) rest query++[frames])

def eraseFrames (frames : Nat) : List Entry → Nat → List (Nat × Nat)
  | [],_ => [(frames,0)]
  | entry::rest,query =>
    (frames,0)::(eraseFrames (frames+1) rest query++
      [(frames,(PaperHashChain.eraseList (entry::rest) query).value.length)])

def middle {width : Nat} (state : PaperLinearDictionary.State) (seed : Seed width) (action : Action width) :
    PaperLinearDictionary.State :=
  let out:=PaperLinearRequest.request state.cursor seed state.table state.count action
  ⟨state.cursor,out.value.table,out.value.count⟩

def requestPoints {width : Nat} (state : PaperLinearDictionary.State) (seed : Seed width) (action : Action width) : List Nat :=
  let row:=state.table (route state.cursor seed (key action))
  let resident:=dictionaryWords state
  let looked:=(lookupFrames 0 row (key action)).map (fun frames => resident+8*frames+32)
  let edited:=(eraseFrames 0 row (key action)).map (fun p => resident+8*p.1+3*p.2+48)
  let ending:=resident+dictionaryWords (middle state seed action)+32
  match action with
  | .get _ => looked++[ending]
  | .put _ _ | .erase _ => looked++edited++[ending]

def repairPoints {width : Nat} (state : PaperLinearDictionary.State) (seed : Seed width) : List Nat :=
  if capacity state.cursor<state.count then (splitPoints state seed).map (fun words => words+16)
  else if max 1 state.count<capacity state.cursor then (mergePoints state).map (fun words => words+16)
  else [dictionaryWords state+16]

def stepPoints {width : Nat} (state : PaperLinearDictionary.State) (seed : Seed width) (action : Action width) : List Nat :=
  let next:=PaperLinearDictionary.step state.cursor seed state.table state.count action
  requestPoints state seed action++
    (repairPoints (middle state seed action) seed).map (fun words => dictionaryWords state+words+32)++
    [dictionaryWords state+dictionaryWords next.value.1+32]

def programPoints {width : Nat} {α : Type} (seed : Seed width) :
    Program width α → PaperLinearDictionary.State → List Nat
  | .halt _ _,state => [dictionaryWords state]
  | .ask action _ next,state =>
    let out:=PaperLinearDictionary.step state.cursor seed state.table state.count action
    stepPoints state seed action++programPoints seed (next out.value.2) out.value.1

end DynamicLexBFS.PaperWholeSpaceDictionary
