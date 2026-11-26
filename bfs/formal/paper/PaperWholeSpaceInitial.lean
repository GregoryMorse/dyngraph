module
public import PaperWholeSpaceBank

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Private scalar and list blocks
of actual source certificate initialization, including the length walk.
Certificate records and dictionary-internal workspaces are separate.
Allocate the phase blocks conservatively until the search output is ready. -/
namespace DynamicLexBFS.PaperWholeSpaceInitial
open PaperWholeSpaceBoundary PaperWholeSpaceResume

def initializedRows (r : Nat) (V : List Nat) : List (Nat × List Nat) :=
  (InitialView.build r (BoundaryLists.erase r V).1).rows

def seedScratch (r : Nat) (V : List Nat) : Nat :=
  eraseAlloc r V + seedAlloc (initializedRows r V) IndexedSeed.empty + 512

def scratch (succ pred : Nat → List Nat) (r : Nat) (V : List Nat) : Nat :=
  let state := InitialState.start r V
  match (IndexedFront.peek state.base.partition).1 with
  | none => seedScratch r V + 128
  | some (source, v) =>
    let advanced := (LeafMachine.advance succ state source v 1).1
    seedScratch r V + collectAlloc V + advanceAlloc succ state source v 1 +
      finishAlloc succ pred r V.length 2 advanced + 256

end DynamicLexBFS.PaperWholeSpaceInitial
