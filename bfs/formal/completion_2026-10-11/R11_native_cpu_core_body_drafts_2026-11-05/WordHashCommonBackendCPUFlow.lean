module
public import WordHashCommonBackendCPUConditional

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUFlow

def accepted {S : Type} {P : S→Prop} (finish : (state : S)→P state→S) (before : S×Bool) (ready : P before.1) : S×Bool :=
  if before.2 then (finish before.1 ready,true) else (before.1,false)

def acceptedCost {S : Type} {P : S→Prop} (finish : (state : S)→P state→Nat) (before : S×Bool) (ready : P before.1) (cost : Nat) : Nat :=
  cost+(if before.2 then finish before.1 ready else 0)

def append {S : Type} {P : S→Prop} (finish : (state : S)→P state→S) (before : S×Bool) (ready : P before.1) : S×Bool :=
  (finish before.1 ready,before.2)

def appendCost {S : Type} {P : S→Prop} (finish : (state : S)→P state→Nat) (before : S×Bool) (ready : P before.1) (cost : Nat) : Nat :=
  cost+finish before.1 ready

def branch {S : Type} {P : S→Prop} (yes no : (state : S)→P state→S×Bool) (checked : S×Bool) (ready : P checked.1) : S×Bool :=
  if checked.2 then yes checked.1 ready else no checked.1 ready

def branchCost {S : Type} {P : S→Prop} (yes no : (state : S)→P state→Nat) (checked : S×Bool) (ready : P checked.1) (cost : Nat) : Nat :=
  cost+(if checked.2 then yes checked.1 ready else no checked.1 ready)

theorem accepted_equation {S : Type} {P : S→Prop} (finish : (state : S)→P state→S) (before : S×Bool) (ready : P before.1) :
    accepted finish before ready=if before.2 then (finish before.1 ready,true) else (before.1,false) := rfl

theorem append_equation {S : Type} {P : S→Prop} (finish : (state : S)→P state→S) (before : S×Bool) (ready : P before.1) :
    append finish before ready=(finish before.1 ready,before.2) := rfl

theorem branch_equation {S : Type} {P : S→Prop} (yes no : (state : S)→P state→S×Bool) (checked : S×Bool) (ready : P checked.1) :
    branch yes no checked ready=if checked.2 then yes checked.1 ready else no checked.1 ready := rfl

end DynamicLexBFS.WordHashCommonBackendCPUFlow
