module
public import WordHashInteriorStore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashFlatPrimitive
open WordHashLookupPacket
open WordHashFlatCaller (Store)
open WordHashMachineABI (Expr Test Code expressionWork testWork)

-- Proof-only traces of the tree evaluators. Their lists are not runtime RAM.
-- Each event denotes one abstract word operation or evaluator control action.
inductive Primitive where
  | dispatch | operand | literal | read | write | add | subtract | multiply
  | load | store | compare | branch | resume | done

def expression {width : Nat} (state : Store width) : Expr → Word width × List Primitive
  | .literal value => (word width value,[.dispatch,.operand,.literal])
  | .input field => (state.registers (.input field),[.dispatch,.operand,.read])
  | .context field => (state.registers (.context field),[.dispatch,.operand,.read])
  | .parameter field => (state.registers (.parameter field),[.dispatch,.operand,.read])
  | .register field => (state.registers (.packet false field),[.dispatch,.operand,.read])
  | .frame field => (state.registers (.frame .current field),[.dispatch,.operand,.read])
  | .add left right =>
    let l:=expression state left
    let r:=expression state right
    (word width (l.1.val+r.1.val),[.dispatch,.operand]++l.2++[.resume,.operand]++r.2++[.add])
  | .subtract left right =>
    let l:=expression state left
    let r:=expression state right
    (word width (l.1.val-r.1.val),[.dispatch,.operand]++l.2++[.resume,.operand]++r.2++[.compare,.subtract])
  | .multiply left right =>
    let l:=expression state left
    let r:=expression state right
    (word width (l.1.val*r.1.val),[.dispatch,.operand]++l.2++[.resume,.operand]++r.2++[.multiply])
  | .load address =>
    let a:=expression state address
    (state.heap a.1,[.dispatch,.operand]++a.2++[.resume,.load])

theorem expression_erasure {width : Nat} (state : Store width) (expr : Expr) :
    (expression state expr).1=WordHashFlatABI.evaluate state expr := by
  induction expr <;> simp only [expression,WordHashFlatABI.evaluate, *]

theorem expression_count {width : Nat} (state : Store width) (expr : Expr) :
    expressionWork expr≤(expression state expr).2.length ∧
      (expression state expr).2.length≤8*expressionWork expr := by
  induction expr with
  | literal | input | context | parameter | register | frame =>
    simp only [expression,expressionWork,List.length_cons,List.length_nil];constructor <;> omega
  | add left right ihl ihr | subtract left right ihl ihr | multiply left right ihl ihr =>
    simp only [expression,expressionWork,List.length_append,List.length_cons,List.length_nil]
    constructor <;> omega
  | load address ih =>
    simp only [expression,expressionWork,List.length_append,List.length_cons,List.length_nil]
    constructor <;> omega

def condition {width : Nat} (state : Store width) : Test → Bool × List Primitive
  | .equal left right =>
    let l:=expression state left
    let r:=expression state right
    (decide (l.1.val=r.1.val),[.dispatch,.operand]++l.2++[.resume,.operand]++r.2++[.compare])
  | .less left right =>
    let l:=expression state left
    let r:=expression state right
    (decide (l.1.val<r.1.val),[.dispatch,.operand]++l.2++[.resume,.operand]++r.2++[.compare])

theorem condition_erasure {width : Nat} (state : Store width) (test : Test) :
    (condition state test).1=WordHashFlatABI.test state test := by
  cases test <;> simp only [condition,WordHashFlatABI.test,expression_erasure]

theorem condition_count {width : Nat} (state : Store width) (test : Test) :
    testWork test≤(condition state test).2.length ∧
      (condition state test).2.length≤8*testWork test := by
  cases test with
  | equal left right | less left right =>
    have hl:=expression_count state left
    have hr:=expression_count state right
    simp only [condition,testWork,List.length_append,List.length_cons,List.length_nil]
    constructor <;> omega

def program {width : Nat} : Code → Store width → Store width × List Primitive
  | .skip,state => (state,[.dispatch,.operand,.resume,.done])
  | .assign field expr,state =>
    let value:=expression state expr
    (WordHashFlatCaller.write state (.packet false field) value.1,
      [.dispatch,.operand]++value.2++[.resume,.write,.done])
  | .setContext field expr,state =>
    let value:=expression state expr
    (WordHashFlatCaller.write state (.context field) value.1,
      [.dispatch,.operand]++value.2++[.resume,.write,.done])
  | .setParameter field expr,state =>
    let value:=expression state expr
    (WordHashFlatCaller.write state (.parameter field) value.1,
      [.dispatch,.operand]++value.2++[.resume,.write,.done])
  | .setFrame field expr,state =>
    let value:=expression state expr
    (WordHashFlatCaller.write state (.frame .current field) value.1,
      [.dispatch,.operand]++value.2++[.resume,.write,.done])
  | .store address expr,state =>
    let pointer:=expression state address
    let value:=expression state expr
    ({state with heap:=WordHashHeapSlices.write state.heap pointer.1 value.1},
      [.dispatch,.operand]++pointer.2++[.resume,.operand]++value.2++[.store])
  | .sequence first second,state =>
    let before:=program first state
    let after:=program second before.1
    (after.1,[.dispatch,.operand]++before.2++[.resume,.operand]++after.2)
  | .branch test yes no,state =>
    let checked:=condition state test
    let selected:=if checked.1 then program yes state else program no state
    (selected.1,[.dispatch,.operand]++checked.2++[.branch,.operand,.resume]++selected.2)

theorem program_erasure {width : Nat} (code : Code) (state : Store width) :
    (program code state).1=WordHashFlatABI.run code state := by
  induction code generalizing state with
  | skip => rfl
  | assign | setContext | setParameter | setFrame | store =>
    simp only [program,WordHashFlatABI.run,expression_erasure]
  | sequence first second ihf ihs => simp only [program,WordHashFlatABI.run,ihs,ihf]
  | branch test yes no ihy ihn =>
    simp only [program,WordHashFlatABI.run,condition_erasure]
    split <;> simp only [ihy,ihn]

theorem program_count {width : Nat} (code : Code) (state : Store width) :
    (WordHashFlatABI.charged code state).2≤(program code state).2.length ∧
      (program code state).2.length≤8*(WordHashFlatABI.charged code state).2 := by
  induction code generalizing state with
  | skip =>
    simp only [program,WordHashFlatABI.charged,List.length_cons,List.length_nil]
    constructor <;> omega
  | assign field expr | setContext field expr | setParameter field expr | setFrame field expr =>
    have h:=expression_count state expr
    simp only [program,WordHashFlatABI.charged,List.length_append,List.length_cons,List.length_nil]
    constructor <;> omega
  | store address expr =>
    have ha:=expression_count state address
    have hv:=expression_count state expr
    simp only [program,WordHashFlatABI.charged,List.length_append,List.length_cons,List.length_nil]
    constructor <;> omega
  | sequence first second ihf ihs =>
    have hf:=ihf state
    have hs:=ihs (program first state).1
    rw [program_erasure,WordHashFlatABI.run_erasure] at hs
    simp only [program,WordHashFlatABI.charged,List.length_append,List.length_cons,List.length_nil]
    simp only [program_erasure,WordHashFlatABI.run_erasure]
    constructor <;> omega
  | branch test yes no ihy ihn =>
    have ht:=condition_count state test
    have hy:=ihy state
    have hn:=ihn state
    simp only [program,WordHashFlatABI.charged,condition_erasure,List.length_append,List.length_cons,List.length_nil]
    split <;> constructor <;> omega

theorem program_budget {width : Nat} (code : Code) (state : Store width) :
    (program code state).2.length≤8*WordHashMachineABI.bound code := by
  exact Nat.le_trans (program_count code state).2
    (Nat.mul_le_mul_left 8 (WordHashFlatABI.work_bound code state))

def wordProgram {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) : Store width × List Primitive :=
  program (WordHashInteriorLanguage.program code) state

theorem word_erasure {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) :
    (wordProgram code state).1=WordHashInteriorStore.run code state := program_erasure _ _

theorem word_count {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) :
    (WordHashInteriorStore.charged code state).2≤(wordProgram code state).2.length ∧
      (wordProgram code state).2.length≤8*(WordHashInteriorStore.charged code state).2 := program_count _ _

theorem word_budget {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) :
    (wordProgram code state).2.length≤8*WordHashWordProgram.bound code := by
  exact Nat.le_trans (word_count code state).2
    (Nat.mul_le_mul_left 8 (WordHashInteriorStore.work_bound code state))

-- Caller expressions have one operand; no address, key, or dictionary oracle.
def callerExpression {width : Nat} (state : Store width) : WordHashCallerIR.Expr → Word width × List Primitive
  | .literal value => (word width value,[.dispatch,.operand,.literal])
  | .read location => (state.registers location,[.dispatch,.operand,.read])

theorem caller_expression_erasure {width : Nat} (state : Store width) (expr : WordHashCallerIR.Expr) :
    (callerExpression state expr).1=WordHashFlatCaller.evaluate state expr := by cases expr <;> rfl

theorem caller_expression_count {width : Nat} (state : Store width) (expr : WordHashCallerIR.Expr) :
    (callerExpression state expr).2.length=3 := by cases expr <;> rfl

def callerCondition {width : Nat} (state : Store width) : WordHashCallerIR.Test → Bool × List Primitive
  | .equal left right =>
    let l:=callerExpression state left
    let r:=callerExpression state right
    (decide (l.1.val=r.1.val),[.dispatch,.operand]++l.2++[.resume,.operand]++r.2++[.compare])
  | .less left right =>
    let l:=callerExpression state left
    let r:=callerExpression state right
    (decide (l.1.val<r.1.val),[.dispatch,.operand]++l.2++[.resume,.operand]++r.2++[.compare])

theorem caller_condition_erasure {width : Nat} (state : Store width) (test : WordHashCallerIR.Test) :
    (callerCondition state test).1=WordHashFlatCaller.test state test := by
  cases test <;> simp only [callerCondition,WordHashFlatCaller.test,caller_expression_erasure]

theorem caller_condition_count {width : Nat} (state : Store width) (test : WordHashCallerIR.Test) :
    (callerCondition state test).2.length=11 := by
  cases test <;> simp only [callerCondition,List.length_append,caller_expression_count,List.length_cons,List.length_nil]

def caller {width : Nat} : WordHashCallerIR.Code → Store width → Store width × List Primitive
  | .skip,state => (state,[.dispatch,.operand,.resume,.done])
  | .assign location expr,state =>
    let value:=callerExpression state expr
    (WordHashFlatCaller.write state location value.1,
      [.dispatch,.operand]++value.2++[.resume,.write,.done])
  | .sequence first second,state =>
    let before:=caller first state
    let after:=caller second before.1
    (after.1,[.dispatch,.operand]++before.2++[.resume,.operand]++after.2)
  | .branch test yes no,state =>
    let checked:=callerCondition state test
    let selected:=if checked.1 then caller yes state else caller no state
    (selected.1,[.dispatch,.operand]++checked.2++[.branch,.operand,.resume]++selected.2)

theorem caller_erasure {width : Nat} (code : WordHashCallerIR.Code) (state : Store width) :
    (caller code state).1=WordHashFlatCaller.run code state := by
  induction code generalizing state with
  | skip => rfl
  | assign => simp only [caller,WordHashFlatCaller.run,caller_expression_erasure]
  | sequence first second ihf ihs => simp only [caller,WordHashFlatCaller.run,ihs,ihf]
  | branch test yes no ihy ihn =>
    simp only [caller,WordHashFlatCaller.run,caller_condition_erasure]
    split <;> simp only [ihy,ihn]

theorem caller_count {width : Nat} (code : WordHashCallerIR.Code) (state : Store width) :
    (WordHashFlatCaller.charged code state).2≤(caller code state).2.length ∧
      (caller code state).2.length≤8*(WordHashFlatCaller.charged code state).2 := by
  induction code generalizing state with
  | skip =>
    simp only [caller,WordHashFlatCaller.charged,List.length_cons,List.length_nil]
    constructor <;> omega
  | assign location expr =>
    simp only [caller,WordHashFlatCaller.charged,List.length_append,caller_expression_count,List.length_cons,List.length_nil]
    constructor <;> omega
  | sequence first second ihf ihs =>
    have hf:=ihf state
    have hs:=ihs (caller first state).1
    rw [caller_erasure,WordHashFlatCaller.run_erasure] at hs
    simp only [caller,WordHashFlatCaller.charged,List.length_append,List.length_cons,List.length_nil]
    simp only [caller_erasure,WordHashFlatCaller.run_erasure]
    constructor <;> omega
  | branch test yes no ihy ihn =>
    have hy:=ihy state
    have hn:=ihn state
    simp only [caller,WordHashFlatCaller.charged,caller_condition_erasure,
      List.length_append,caller_condition_count,List.length_cons,List.length_nil]
    split <;> constructor <;> omega

theorem caller_budget {width : Nat} (code : WordHashCallerIR.Code) (state : Store width) :
    (caller code state).2.length≤8*WordHashCallerIR.bound code := by
  exact Nat.le_trans (caller_count code state).2
    (Nat.mul_le_mul_left 8 (WordHashFlatCaller.work_bound code state))

end DynamicLexBFS.WordHashFlatPrimitive
