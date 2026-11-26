module
public import WordHashCompiledDispatch
public import WordHashImagePreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashSourcePreparation
open WordHashLookupPacket (Word word)
open WordHashMachineABI (Expr Code)
open WordHashCompiledBody (Program State)
open WordHashExpressionRegisters (Instruction)
open WordHashImagePreparation (append)

-- These observers account for source construction, including copied append
-- prefixes. They are not a common-word allocator or a latency model.
def combine {width : Nat} (base : Nat) (operation : WordHashExpressionRegisters.Operation)
    (before after : List (Instruction width) × Nat) : List (Instruction width) × Nat :=
  let joined := append before.1 after.1
  let emitted := append joined.1 [.binary operation base base (base+1)]
  (emitted.1,before.2+after.2+joined.2+emitted.2+16)

def expression (width base : Nat) : Expr → List (Instruction width) × Nat
  | .literal value => ([.literal base (word width value)],12)
  | .input field => ([.register base (.input field)],12)
  | .context field => ([.register base (.context field)],12)
  | .parameter field => ([.register base (.parameter field)],12)
  | .register field => ([.register base (.packet false field)],12)
  | .frame field => ([.register base (.frame .current field)],12)
  | .add left right => combine base .add (expression width base left) (expression width (base+1) right)
  | .subtract left right => combine base .subtract (expression width base left) (expression width (base+1) right)
  | .multiply left right => combine base .multiply (expression width base left) (expression width (base+1) right)
  | .load address =>
    let before := expression width base address
    let emitted := append before.1 [.load base base]
    (emitted.1,before.2+emitted.2+12)

theorem expression_erasure (width base : Nat) (expr : Expr) :
    (expression width base expr).1=WordHashExpressionRegisters.compile width base expr := by
  induction expr generalizing base <;>
    simp only [expression,combine,WordHashExpressionRegisters.compile,WordHashExpressionRegisters.combine,
      WordHashImagePreparation.append_erasure, *]

-- Depth is a separate actual traversal used to size the scratch bank.
def depth : Expr → Nat × Nat
  | .literal _ | .input _ | .context _ | .parameter _ | .register _ | .frame _ => (1,4)
  | .add left right | .subtract left right | .multiply left right =>
    let before:=depth left
    let after:=depth right
    (max before.1 (1+after.1),before.2+after.2+8)
  | .load address => let before:=depth address; (before.1,before.2+4)

theorem depth_erasure (expr : Expr) : (depth expr).1=WordHashExpressionRegisters.depth expr := by
  induction expr <;> simp only [depth,WordHashExpressionRegisters.depth, *]

def pair (width : Nat) (left right : Expr) : List (Instruction width) × Nat :=
  let before:=expression width 0 left
  let after:=expression width 1 right
  let joined:=append before.1 after.1
  (joined.1,before.2+after.2+joined.2+4)

theorem pair_erasure (width : Nat) (left right : Expr) :
    (pair width left right).1=WordHashCompiledBody.pair width left right := by
  simp only [pair,WordHashCompiledBody.pair,expression_erasure,WordHashImagePreparation.append_erasure]

def pairNeed (left right : Expr) : Nat × Nat :=
  let before:=depth left
  let after:=depth right
  (max before.1 (1+after.1),before.2+after.2+8)

theorem pairNeed_erasure (left right : Expr) :
    (pairNeed left right).1=WordHashCompiledBody.pairNeed left right := by
  simp only [pairNeed,depth_erasure,WordHashCompiledBody.pairNeed]

def compile (width : Nat) : Code → Program width × Nat
  | .skip => (.skip,4)
  | .assign field expr => let built:=expression width 0 expr; (.assign (.packet false field) built.1,built.2+8)
  | .setContext field expr => let built:=expression width 0 expr; (.assign (.context field) built.1,built.2+8)
  | .setParameter field expr => let built:=expression width 0 expr; (.assign (.parameter field) built.1,built.2+8)
  | .setFrame field expr => let built:=expression width 0 expr; (.assign (.frame .current field) built.1,built.2+8)
  | .store address value => let built:=pair width address value; (.store built.1,built.2+8)
  | .sequence first second =>
    let before:=compile width first
    let after:=compile width second
    (.sequence before.1 after.1,before.2+after.2+8)
  | .branch test yes no =>
    let tested:=pair width (WordHashCompiledBody.testLeft test) (WordHashCompiledBody.testRight test)
    let accepted:=compile width yes
    let rejected:=compile width no
    (.branch (WordHashCompiledBody.testComparison test) tested.1 accepted.1 rejected.1,
      tested.2+accepted.2+rejected.2+16)

theorem compile_erasure (width : Nat) (code : Code) :
    (compile width code).1=WordHashCompiledBody.compile width code := by
  induction code <;> simp only [compile,WordHashCompiledBody.compile,expression_erasure,pair_erasure,
    WordHashCompiledBody.testCode, *]

def need : Code → Nat × Nat
  | .skip => (0,4)
  | .assign _ expr | .setContext _ expr | .setParameter _ expr | .setFrame _ expr =>
    let found:=depth expr; (found.1,found.2+4)
  | .store address value => let found:=pairNeed address value; (found.1,found.2+4)
  | .sequence first second =>
    let before:=need first
    let after:=need second
    (max before.1 after.1,before.2+after.2+8)
  | .branch test yes no =>
    let tested:=pairNeed (WordHashCompiledBody.testLeft test) (WordHashCompiledBody.testRight test)
    let accepted:=need yes
    let rejected:=need no
    (max tested.1 (max accepted.1 rejected.1),tested.2+accepted.2+rejected.2+12)

theorem need_erasure (code : Code) : (need code).1=WordHashCompiledBody.need code := by
  induction code <;> simp only [need,WordHashCompiledBody.need,depth_erasure,pairNeed_erasure,
    WordHashCompiledBody.testNeed, *]

def callerExpression (width base : Nat) (expr : WordHashCallerIR.Expr) : List (Instruction width) × Nat :=
  match expr with
  | .literal value => ([.literal base (word width value)],12)
  | .read location => ([.register base location],12)

theorem callerExpression_erasure (width base : Nat) (expr : WordHashCallerIR.Expr) :
    (callerExpression width base expr).1=WordHashCompiledCaller.expression width base expr := by
  cases expr <;> rfl

def callerPair (width : Nat) (left right : WordHashCallerIR.Expr) : List (Instruction width) × Nat :=
  let before:=callerExpression width 0 left
  let after:=callerExpression width 1 right
  let joined:=append before.1 after.1
  (joined.1,before.2+after.2+joined.2+4)

theorem callerPair_erasure (width : Nat) (left right : WordHashCallerIR.Expr) :
    (callerPair width left right).1=WordHashCompiledCaller.pair width left right := by
  simp only [callerPair,WordHashCompiledCaller.pair,callerExpression_erasure,WordHashImagePreparation.append_erasure]

def callerCompile (width : Nat) : WordHashCallerIR.Code → Program width × Nat
  | .skip => (.skip,4)
  | .assign location expr => let built:=callerExpression width 0 expr; (.assign location built.1,built.2+8)
  | .sequence first second =>
    let before:=callerCompile width first
    let after:=callerCompile width second
    (.sequence before.1 after.1,before.2+after.2+8)
  | .branch test yes no =>
    let tested:=callerPair width (WordHashCompiledCaller.testLeft test) (WordHashCompiledCaller.testRight test)
    let accepted:=callerCompile width yes
    let rejected:=callerCompile width no
    (.branch (WordHashCompiledCaller.testComparison test) tested.1 accepted.1 rejected.1,
      tested.2+accepted.2+rejected.2+16)

theorem callerCompile_erasure (width : Nat) (code : WordHashCallerIR.Code) :
    (callerCompile width code).1=WordHashCompiledCaller.compile width code := by
  induction code <;> simp only [callerCompile,WordHashCompiledCaller.compile,callerExpression_erasure,callerPair_erasure,
    WordHashCompiledCaller.testCode, *]

-- The WordProgram input has one extra source translation before ABI compilation.
def wordExpression : WordHashWordProgram.Expr → Expr × Nat
  | .literal value => (.literal value,8)
  | .register field => (.register field,8)
  | .metadata field => (.context field,8)
  | .add left right =>
    let before:=wordExpression left; let after:=wordExpression right
    (.add before.1 after.1,before.2+after.2+8)
  | .subtract left right =>
    let before:=wordExpression left; let after:=wordExpression right
    (.subtract before.1 after.1,before.2+after.2+8)
  | .multiply left right =>
    let before:=wordExpression left; let after:=wordExpression right
    (.multiply before.1 after.1,before.2+after.2+8)
  | .load address => let before:=wordExpression address; (.load before.1,before.2+8)

theorem wordExpression_erasure (expr : WordHashWordProgram.Expr) :
    (wordExpression expr).1=WordHashInteriorLanguage.expression expr := by
  induction expr <;> simp only [wordExpression,WordHashInteriorLanguage.expression, *]

def wordTest : WordHashWordProgram.Test → WordHashMachineABI.Test × Nat
  | .equal left right =>
    let before:=wordExpression left; let after:=wordExpression right
    (.equal before.1 after.1,before.2+after.2+8)
  | .less left right =>
    let before:=wordExpression left; let after:=wordExpression right
    (.less before.1 after.1,before.2+after.2+8)

theorem wordTest_erasure (test : WordHashWordProgram.Test) :
    (wordTest test).1=WordHashInteriorLanguage.condition test := by
  cases test <;> simp only [wordTest,WordHashInteriorLanguage.condition,wordExpression_erasure]

def wordCompile : WordHashWordProgram.Code → Code × Nat
  | .skip => (.skip,4)
  | .assign field expr => let built:=wordExpression expr; (.assign field built.1,built.2+8)
  | .store address value =>
    let before:=wordExpression address; let after:=wordExpression value
    (.store before.1 after.1,before.2+after.2+8)
  | .sequence first second =>
    let before:=wordCompile first; let after:=wordCompile second
    (.sequence before.1 after.1,before.2+after.2+8)
  | .branch test yes no =>
    let tested:=wordTest test; let accepted:=wordCompile yes; let rejected:=wordCompile no
    (.branch tested.1 accepted.1 rejected.1,tested.2+accepted.2+rejected.2+8)

theorem wordCompile_erasure (code : WordHashWordProgram.Code) :
    (wordCompile code).1=WordHashInteriorLanguage.program code := by
  induction code <;> simp only [wordCompile,WordHashInteriorLanguage.program,wordExpression_erasure,wordTest_erasure, *]

-- Scratch initialization here creates the same constant finite-bank function
-- as dispatch. This is closure construction, not physical bank allocation.
def ABI {width : Nat} (code : Code) (store : WordHashFlatCaller.Store width) : WordHashFlatCaller.Store width × Nat :=
  let built:=compile width code
  let sized:=need code
  let program:=built.1
  let initial : State width sized.1 := ⟨store,fun _=>word width 0⟩
  let invoked:=WordHashImagePreparation.call (addressWidth:=WordHashCompiledDispatch.addressWidth program) program initial
  (invoked.1.core.store,built.2+sized.2+WordHashImagePreparation.sizeWork program+32+invoked.2)

theorem ABI_erasure {width : Nat} (code : Code) (store : WordHashFlatCaller.Store width) :
    (ABI code store).1=WordHashCompiledDispatch.ABI code store := by
  rw [WordHashCompiledDispatch.ABI_erasure]
  dsimp only [ABI]
  rw [compile_erasure,need_erasure]
  rw [WordHashImagePreparation.call_correct (addressWidth:=WordHashCompiledDispatch.addressWidth
    (WordHashCompiledBody.compile width code)) _ _ (WordHashCompiledDispatch.address_fits _)]
  exact WordHashCompiledBody.compile_correct _ _ (by omega)

def overhead (width : Nat) (code : Code) : Nat :=
  let program:=WordHashCompiledBody.compile width code
  (compile width code).2+(need code).2+WordHashImagePreparation.sizeWork program+32+
    (WordHashImagePreparation.budget program+12*WordHashCodeCompile.size program+WordHashImagePreparation.sizeWork program+17)+1

theorem ABI_charge {width : Nat} (code : Code) (store : WordHashFlatCaller.Store width) :
    (ABI code store).2≤overhead width code+64*(WordHashFlatABI.charged code store).2 := by
  let program:=WordHashCompiledBody.compile width code
  let initial : State width (WordHashCompiledBody.need code) := ⟨store,fun _=>word width 0⟩
  have h:=WordHashImagePreparation.call_charge (addressWidth:=WordHashCompiledDispatch.addressWidth program) program initial (WordHashCompiledDispatch.address_fits program)
  have selected:=WordHashCompiledBody.compile_selected code initial (by omega)
  dsimp only [ABI]
  rw [compile_erasure,need_erasure]
  change _≤overhead width code+64*(WordHashFlatABI.charged code store).2
  dsimp only [program,initial] at h selected
  rw [selected] at h
  dsimp only [overhead]
  omega

def caller {width : Nat} (code : WordHashCallerIR.Code) (store : WordHashFlatCaller.Store width) : WordHashFlatCaller.Store width × Nat :=
  let built:=callerCompile width code
  let program:=built.1
  let initial : State width 1 := ⟨store,fun _=>word width 0⟩
  let invoked:=WordHashImagePreparation.call (addressWidth:=WordHashCompiledDispatch.addressWidth program) program initial
  (invoked.1.core.store,built.2+WordHashImagePreparation.sizeWork program+32+invoked.2)

theorem caller_erasure {width : Nat} (code : WordHashCallerIR.Code) (store : WordHashFlatCaller.Store width) :
    (caller code store).1=WordHashCompiledDispatch.caller code store := by
  rw [WordHashCompiledDispatch.caller_erasure]
  dsimp only [caller]
  rw [callerCompile_erasure]
  rw [WordHashImagePreparation.call_correct (addressWidth:=WordHashCompiledDispatch.addressWidth
    (WordHashCompiledCaller.compile width code)) _ _ (WordHashCompiledDispatch.address_fits _)]
  exact WordHashCompiledCaller.compile_correct _ _ (by omega)

def callerOverhead (width : Nat) (code : WordHashCallerIR.Code) : Nat :=
  let program:=WordHashCompiledCaller.compile width code
  (callerCompile width code).2+WordHashImagePreparation.sizeWork program+32+
    (WordHashImagePreparation.budget program+12*WordHashCodeCompile.size program+WordHashImagePreparation.sizeWork program+17)+1

theorem caller_charge {width : Nat} (code : WordHashCallerIR.Code) (store : WordHashFlatCaller.Store width) :
    (caller code store).2≤callerOverhead width code+64*(WordHashFlatCaller.charged code store).2 := by
  let program:=WordHashCompiledCaller.compile width code
  let initial : State width 1 := ⟨store,fun _=>word width 0⟩
  have h:=WordHashImagePreparation.call_charge (addressWidth:=WordHashCompiledDispatch.addressWidth program) program initial (WordHashCompiledDispatch.address_fits program)
  have selected:=WordHashCompiledCaller.compile_selected code initial (by omega)
  dsimp only [caller]
  rw [callerCompile_erasure]
  dsimp only [program,initial] at h selected
  rw [selected] at h
  dsimp only [callerOverhead]
  omega

def wordProgram {width : Nat} (code : WordHashWordProgram.Code) (store : WordHashFlatCaller.Store width) : WordHashFlatCaller.Store width × Nat :=
  let translated:=wordCompile code
  let invoked:=ABI translated.1 store
  (invoked.1,translated.2+invoked.2+4)

theorem word_erasure {width : Nat} (code : WordHashWordProgram.Code) (store : WordHashFlatCaller.Store width) :
    (wordProgram code store).1=WordHashCompiledDispatch.wordProgram code store := by
  simp only [wordProgram,wordCompile_erasure,ABI_erasure,WordHashCompiledDispatch.wordProgram]

theorem word_charge {width : Nat} (code : WordHashWordProgram.Code) (store : WordHashFlatCaller.Store width) :
    (wordProgram code store).2≤(wordCompile code).2+overhead width (WordHashInteriorLanguage.program code)+
      64*(WordHashInteriorStore.charged code store).2+4 := by
  have h:=ABI_charge (WordHashInteriorLanguage.program code) store
  simp only [wordProgram,wordCompile_erasure]
  change (wordCompile code).2+(ABI (WordHashInteriorLanguage.program code) store).2+4≤
    (wordCompile code).2+overhead width (WordHashInteriorLanguage.program code)+
      64*(WordHashFlatABI.charged (WordHashInteriorLanguage.program code) store).2+4
  omega

end DynamicLexBFS.WordHashSourcePreparation
