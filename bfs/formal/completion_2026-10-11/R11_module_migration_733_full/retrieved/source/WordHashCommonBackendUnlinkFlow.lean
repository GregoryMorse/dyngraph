module
public import WordHashCommonBackendUnlinkAdvance

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnlinkFlow
universe u

def flow {α : Type u} (fuel nullable missing matched : α → (α × Bool) × Nat)
    (load clear proceed done again : α → α × Nat) (state : α) : α × Nat :=
  let f:=fuel state
  if f.1.2 then
    let last:=done f.1.1
    (last.1,f.2+last.2)
  else
    let n:=nullable f.1.1
    if n.1.2 then
      let last:=done n.1.1
      (last.1,f.2+n.2+last.2)
    else
      let l:=load n.1.1
      let m:=missing l.1
      if m.1.2 then
        let last:=done m.1.1
        (last.1,f.2+n.2+l.2+m.2+last.2)
      else
        let q:=matched m.1.1
        if q.1.2 then
          let c:=clear q.1.1
          let last:=done c.1
          (last.1,f.2+n.2+l.2+m.2+q.2+c.2+last.2)
        else
          let c:=proceed q.1.1
          let last:=again c.1
          (last.1,f.2+n.2+l.2+m.2+q.2+c.2+last.2)

theorem zero_eq {α : Type u} (fuel nullable missing matched : α → (α × Bool) × Nat)
    (load clear proceed done again : α → α × Nat) (state : α) (f : (α × Bool) × Nat)
    (hf : fuel state=f) (selected : f.1.2=true) :
    flow fuel nullable missing matched load clear proceed done again state=
      ((done f.1.1).1,f.2+(done f.1.1).2) := by
  simp only [flow,hf,selected,ite_true]

theorem null_eq {α : Type u} (fuel nullable missing matched : α → (α × Bool) × Nat)
    (load clear proceed done again : α → α × Nat) (state : α) (f n : (α × Bool) × Nat)
    (hf : fuel state=f) (hfsel : f.1.2=false) (hn : nullable f.1.1=n) (hnsel : n.1.2=true) :
    flow fuel nullable missing matched load clear proceed done again state=
      ((done n.1.1).1,f.2+n.2+(done n.1.1).2) := by
  simp only [flow,hf,hfsel,Bool.false_eq_true,ite_false,hn,hnsel,ite_true]

theorem absent_eq {α : Type u} (fuel nullable missing matched : α → (α × Bool) × Nat)
    (load clear proceed done again : α → α × Nat) (state : α)
    (f n m : (α × Bool) × Nat) (l : α × Nat)
    (hf : fuel state=f) (hfsel : f.1.2=false) (hn : nullable f.1.1=n) (hnsel : n.1.2=false)
    (hl : load n.1.1=l) (hm : missing l.1=m) (hmsel : m.1.2=true) :
    flow fuel nullable missing matched load clear proceed done again state=
      ((done m.1.1).1,f.2+n.2+l.2+m.2+(done m.1.1).2) := by
  simp only [flow,hf,hfsel,Bool.false_eq_true,ite_false,hn,hnsel,hl,hm,hmsel,ite_true]

theorem found_eq {α : Type u} (fuel nullable missing matched : α → (α × Bool) × Nat)
    (load clear proceed done again : α → α × Nat) (state : α)
    (f n m q : (α × Bool) × Nat) (l c : α × Nat)
    (hf : fuel state=f) (hfsel : f.1.2=false) (hn : nullable f.1.1=n) (hnsel : n.1.2=false)
    (hl : load n.1.1=l) (hm : missing l.1=m) (hmsel : m.1.2=false)
    (hq : matched m.1.1=q) (hqsel : q.1.2=true) (hc : clear q.1.1=c) :
    flow fuel nullable missing matched load clear proceed done again state=
      ((done c.1).1,f.2+n.2+l.2+m.2+q.2+c.2+(done c.1).2) := by
  simp only [flow,hf,hfsel,Bool.false_eq_true,ite_false,hn,hnsel,hl,hm,hmsel,hq,hqsel,ite_true,hc]

theorem more_eq {α : Type u} (fuel nullable missing matched : α → (α × Bool) × Nat)
    (load clear proceed done again : α → α × Nat) (state : α)
    (f n m q : (α × Bool) × Nat) (l c : α × Nat)
    (hf : fuel state=f) (hfsel : f.1.2=false)
    (hn : nullable f.1.1=n) (hnsel : n.1.2=false)
    (hl : load n.1.1=l) (hm : missing l.1=m) (hmsel : m.1.2=false)
    (hq : matched m.1.1=q) (hqsel : q.1.2=false) (hc : proceed q.1.1=c) :
    flow fuel nullable missing matched load clear proceed done again state=
      ((again c.1).1,f.2+n.2+l.2+m.2+q.2+c.2+(again c.1).2) := by
  simp only [flow,hf,hfsel,Bool.false_eq_true,ite_false,hn,hnsel,hl,hm,hmsel,hq,hqsel,hc]

def advance (dataWidth : Nat) (base : WordHashLookupPacket.Word dataWidth)
    (state : WordHashCommonBackendMachine.State dataWidth) :
    WordHashCommonBackendMachine.State dataWidth × Nat :=
      flow
        (WordHashCommonBackendGuard.profile dataWidth (.argument .initialized) 0 .equal)
        (WordHashCommonBackendGuard.profile dataWidth (.packet false .cursor) 0 .equal)
        (WordHashCommonBackendGuard.profile dataWidth (.packet false .nodeTag) 0 .equal)
        (WordHashCommonBackendPairGuard.profile dataWidth (.register (.packet false .key)) (.register (.packet false .query)) .equal)
        (fun input : WordHashCommonBackendMachine.State dataWidth => WordHashCommonBackendMachine.execute (.callback (.kernel .recordLoad)) input)
        (fun input : WordHashCommonBackendMachine.State dataWidth => WordHashCommonBackendMachine.execute (.callback (.kernel .unlinkClear)) input)
        (fun input : WordHashCommonBackendMachine.State dataWidth => WordHashCommonBackendMachine.execute (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base) input)
        (WordHashCommonBackendLookupControl.tag dataWidth 0) (WordHashCommonBackendLookupControl.tag dataWidth 1) state

end DynamicLexBFS.WordHashCommonBackendUnlinkFlow
