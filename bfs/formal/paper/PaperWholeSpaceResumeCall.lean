module
public import PaperWholeSpaceResumeBound

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Allocation of the continuation
inside the SAME stored-order update, after its actual computed correction.
Cutoff, suffix/residue input and returned machine are source values. -/
namespace DynamicLexBFS.PaperWholeSpaceResumeCall
open PaperWholeSpaceResume

def allocated (source : OrderCore.State Nat) (supported : StoredExecutable.Supported source.machine.base)
    (ins : Bool) (pivot y r : Nat) (succ pred : Nat → List Nat) : Nat :=
  let T:=(source.globalOrder.position pivot).getD 0
  let input:=(StoredEnumeration.build source.globalOrder source.machine pivot (source.registered+1)).input
  let repaired:=StoredExecutable.correct source.machine.base source.machine.done T supported input ins pivot y
  finishAlloc succ pred r source.registered (T+1) (StoredUpdate.start repaired source.globalOrder.position T)

end DynamicLexBFS.PaperWholeSpaceResumeCall
