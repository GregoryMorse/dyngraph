module
public import WordHashSourcePreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparationShape
open WordHashMachineABI (Expr Code)
open WordHashCompiledBody (Program)
open WordHashSourcePreparation

-- Fixed-source preparation constants must not depend on graph/data width.
def expressionLength : Expr → Nat
  | .literal _ | .input _ | .context _ | .parameter _ | .register _ | .frame _ => 1
  | .add left right | .subtract left right | .multiply left right => expressionLength left+expressionLength right+1
  | .load address => expressionLength address+1

def expressionBudget : Expr → Nat
  | .literal _ | .input _ | .context _ | .parameter _ | .register _ | .frame _ => 12
  | .add left right | .subtract left right | .multiply left right =>
    expressionBudget left+expressionBudget right+(4*expressionLength left+1)+
      (4*(expressionLength left+expressionLength right)+1)+16
  | .load address => expressionBudget address+(4*expressionLength address+1)+12

theorem expression_metrics (width base : Nat) (expr : Expr) :
    (expression width base expr).1.length=expressionLength expr ∧
      (expression width base expr).2=expressionBudget expr := by
  induction expr generalizing base with
  | literal | input | context | parameter | register | frame => exact ⟨rfl,rfl⟩
  | add left right ihl ihr | subtract left right ihl ihr | multiply left right ihl ihr =>
    have hl:=ihl base
    have hr:=ihr (base+1)
    simp only [expression,combine,WordHashImagePreparation.append_erasure,WordHashImagePreparation.append_charge,
      List.length_append,List.length_cons,List.length_nil,hl.1,hl.2,hr.1,hr.2,expressionLength,expressionBudget,and_self]
  | load address ih =>
    have ha:=ih base
    simp only [expression,WordHashImagePreparation.append_erasure,WordHashImagePreparation.append_charge,
      List.length_append,List.length_cons,List.length_nil,ha.1,ha.2,expressionLength,expressionBudget,and_self]

theorem compiled_expression_length (width base : Nat) (expr : Expr) :
    (WordHashExpressionRegisters.compile width base expr).length=expressionLength expr := by
  rw [←expression_erasure]
  exact (expression_metrics _ _ _).1

theorem pair_metrics (width : Nat) (left right : Expr) :
    (pair width left right).1.length=expressionLength left+expressionLength right ∧
      (pair width left right).2=expressionBudget left+expressionBudget right+4*expressionLength left+5 := by
  have hl:=expression_metrics width 0 left
  have hr:=expression_metrics width 1 right
  simp only [pair,WordHashImagePreparation.append_erasure,WordHashImagePreparation.append_charge,List.length_append,
    hl.1,hl.2,hr.1,hr.2]
  constructor
  · trivial
  · omega

def compileBudget : Code → Nat
  | .skip => 4
  | .assign _ expr | .setContext _ expr | .setParameter _ expr | .setFrame _ expr => expressionBudget expr+8
  | .store address value => expressionBudget address+expressionBudget value+4*expressionLength address+5+8
  | .sequence first second => compileBudget first+compileBudget second+8
  | .branch test yes no =>
    expressionBudget (WordHashCompiledBody.testLeft test)+expressionBudget (WordHashCompiledBody.testRight test)+
      4*expressionLength (WordHashCompiledBody.testLeft test)+5+compileBudget yes+compileBudget no+16

theorem compile_charge (width : Nat) (code : Code) : (compile width code).2=compileBudget code := by
  induction code with
  | skip => rfl
  | assign | setContext | setParameter | setFrame => simp only [compile,compileBudget,(expression_metrics _ _ _).2]
  | store => simp only [compile,compileBudget,(pair_metrics _ _ _).2]
  | sequence first second ihf ihs => simp only [compile,compileBudget,ihf,ihs]
  | branch test yes no ihy ihn => simp only [compile,compileBudget,(pair_metrics _ _ _).2,ihy,ihn]

-- The shape records precisely the information read by image size/work/budget.
inductive Shape where
  | skip
  | leaf (length : Nat)
  | sequence (first second : Shape)
  | branch (length : Nat) (yes no : Shape)

def shape {width : Nat} : Program width → Shape
  | .skip => .skip
  | .assign _ code | .store code => .leaf code.length
  | .sequence first second => .sequence (shape first) (shape second)
  | .branch _ code yes no => .branch code.length (shape yes) (shape no)

def size : Shape → Nat
  | .skip => 1
  | .leaf length => length+1
  | .sequence first second => size first+size second
  | .branch length yes no => length+1+size yes+size no

def sizeWork : Shape → Nat
  | .skip => 1
  | .leaf length => length+4
  | .sequence first second => sizeWork first+sizeWork second+2
  | .branch length yes no => length+sizeWork yes+sizeWork no+5

def imageBudget : Shape → Nat
  | .skip => 8
  | .leaf length => 16*length+14
  | .sequence first second => imageBudget first+imageBudget second+4*size first+1+2*sizeWork first+16
  | .branch length yes no =>
    12*length+1+imageBudget yes+imageBudget no+(4*size yes+1)+(4*length+1)+4*(length+1)+2*sizeWork yes+32

theorem shape_metrics {width : Nat} (program : Program width) :
    WordHashCodeCompile.size program=size (shape program) ∧
      WordHashImagePreparation.sizeWork program=sizeWork (shape program) ∧
      WordHashImagePreparation.budget program=imageBudget (shape program) := by
  induction program with
  | skip | assign | store => exact ⟨rfl,rfl,rfl⟩
  | sequence first second ihf ihs =>
    simp only [WordHashCodeCompile.size,WordHashImagePreparation.sizeWork,WordHashImagePreparation.budget,
      shape,size,sizeWork,imageBudget,ihf.1,ihf.2.1,ihf.2.2,ihs.1,ihs.2.1,ihs.2.2,and_self]
  | branch comparison code yes no ihy ihn =>
    simp only [WordHashCodeCompile.size,WordHashImagePreparation.sizeWork,WordHashImagePreparation.budget,
      shape,size,sizeWork,imageBudget,ihy.1,ihy.2.1,ihy.2.2,ihn.1,ihn.2.1,ihn.2.2,and_self]

def sourceShape : Code → Shape
  | .skip => .skip
  | .assign _ expr | .setContext _ expr | .setParameter _ expr | .setFrame _ expr => .leaf (expressionLength expr)
  | .store address value => .leaf (expressionLength address+expressionLength value)
  | .sequence first second => .sequence (sourceShape first) (sourceShape second)
  | .branch test yes no =>
    .branch (expressionLength (WordHashCompiledBody.testLeft test)+expressionLength (WordHashCompiledBody.testRight test))
      (sourceShape yes) (sourceShape no)

theorem compile_shape (width : Nat) (code : Code) :
    shape (WordHashCompiledBody.compile width code)=sourceShape code := by
  induction code <;> simp only [WordHashCompiledBody.compile,WordHashCompiledBody.pair,WordHashCompiledBody.testCode,
    shape,sourceShape,compiled_expression_length,List.length_append, *]

def sourceOverhead (code : Code) : Nat :=
  compileBudget code+(need code).2+sizeWork (sourceShape code)+32+
    (imageBudget (sourceShape code)+12*size (sourceShape code)+sizeWork (sourceShape code)+17)+1

theorem overhead_width (width : Nat) (code : Code) : overhead width code=sourceOverhead code := by
  have hm:=shape_metrics (WordHashCompiledBody.compile width code)
  simp only [compile_shape] at hm
  simp only [overhead,sourceOverhead,compile_charge,hm.1,hm.2.1,hm.2.2]

theorem ABI_fixed_source_charge {width : Nat} (code : Code) (store : WordHashFlatCaller.Store width) :
    (ABI code store).2≤sourceOverhead code+64*(WordHashFlatABI.charged code store).2 := by
  rw [←overhead_width width]
  exact ABI_charge _ _

theorem callerExpression_metrics (width base : Nat) (expr : WordHashCallerIR.Expr) :
    (callerExpression width base expr).1.length=1 ∧ (callerExpression width base expr).2=12 := by
  cases expr <;> exact ⟨rfl,rfl⟩

theorem callerPair_metrics (width : Nat) (left right : WordHashCallerIR.Expr) :
    (callerPair width left right).1.length=2 ∧ (callerPair width left right).2=33 := by
  cases left <;> cases right <;> exact ⟨rfl,rfl⟩

def callerBudget : WordHashCallerIR.Code → Nat
  | .skip => 4
  | .assign _ _ => 20
  | .sequence first second => callerBudget first+callerBudget second+8
  | .branch _ yes no => 33+callerBudget yes+callerBudget no+16

def callerShape : WordHashCallerIR.Code → Shape
  | .skip => .skip
  | .assign _ _ => .leaf 1
  | .sequence first second => .sequence (callerShape first) (callerShape second)
  | .branch _ yes no => .branch 2 (callerShape yes) (callerShape no)

theorem callerCompile_metrics (width : Nat) (code : WordHashCallerIR.Code) :
    (callerCompile width code).2=callerBudget code ∧
      shape (WordHashCompiledCaller.compile width code)=callerShape code := by
  induction code with
  | skip => exact ⟨rfl,rfl⟩
  | assign location expr =>
    have he:=callerExpression_metrics width 0 expr
    simp only [callerCompile,callerBudget,WordHashCompiledCaller.compile,shape,callerShape,he.2]
    constructor
    · trivial
    · rw [←callerExpression_erasure,he.1]
  | sequence first second ihf ihs =>
    simp only [callerCompile,callerBudget,WordHashCompiledCaller.compile,shape,callerShape,ihf.1,ihf.2,ihs.1,ihs.2,and_self]
  | branch test yes no ihy ihn =>
    have ht:=callerPair_metrics width (WordHashCompiledCaller.testLeft test) (WordHashCompiledCaller.testRight test)
    simp only [callerCompile,callerBudget,WordHashCompiledCaller.compile,shape,callerShape,ht.2,ihy.1,ihy.2,ihn.1,ihn.2,
      WordHashCompiledCaller.testCode]
    constructor
    · trivial
    · rw [←callerPair_erasure,ht.1]

def callerSourceOverhead (code : WordHashCallerIR.Code) : Nat :=
  callerBudget code+sizeWork (callerShape code)+32+
    (imageBudget (callerShape code)+12*size (callerShape code)+sizeWork (callerShape code)+17)+1

theorem callerOverhead_width (width : Nat) (code : WordHashCallerIR.Code) :
    callerOverhead width code=callerSourceOverhead code := by
  have hc:=callerCompile_metrics width code
  have hm:=shape_metrics (WordHashCompiledCaller.compile width code)
  rw [hc.2] at hm
  simp only [callerOverhead,callerSourceOverhead,hc.1,hm.1,hm.2.1,hm.2.2]

theorem caller_fixed_source_charge {width : Nat} (code : WordHashCallerIR.Code) (store : WordHashFlatCaller.Store width) :
    (caller code store).2≤callerSourceOverhead code+64*(WordHashFlatCaller.charged code store).2 := by
  rw [←callerOverhead_width width]
  exact caller_charge _ _

def wordSourceOverhead (code : WordHashWordProgram.Code) : Nat :=
  (wordCompile code).2+sourceOverhead (WordHashInteriorLanguage.program code)+4

theorem word_fixed_source_charge {width : Nat} (code : WordHashWordProgram.Code) (store : WordHashFlatCaller.Store width) :
    (wordProgram code store).2≤wordSourceOverhead code+64*(WordHashInteriorStore.charged code store).2 := by
  have h:=word_charge code store
  rw [overhead_width] at h
  unfold wordSourceOverhead
  omega

end DynamicLexBFS.WordHashPreparationShape
