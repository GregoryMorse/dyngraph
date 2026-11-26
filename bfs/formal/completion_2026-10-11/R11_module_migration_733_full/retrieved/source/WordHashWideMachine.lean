module
public import WordHashCompiledCaller

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashWideMachine
open WordHashLookupPacket
open WordHashCompiledBody (State Comparison)

-- Typed opcode ROM, finite word PC, and the existing finite scratch/data state.
-- Encoding typed cells in shared word RAM is a further placement obligation.
inductive Cell (width addressWidth : Nat) where
  | halt
  | expression (instruction : WordHashExpressionRegisters.Instruction width) (next : Word addressWidth)
  | assign (location : WordHashCallerIR.Location) (next : Word addressWidth)
  | store (next : Word addressWidth)
  | jump (next : Word addressWidth)
  | branch (comparison : Comparison) (yes no : Word addressWidth)

abbrev ROM (width addressWidth : Nat) := Word addressWidth → Cell width addressWidth

structure Machine (width slots addressWidth : Nat) where
  core : State width slots
  pc : Word addressWidth

def step {width addressWidth slots : Nat} (rom : ROM width addressWidth) (state : Machine width slots addressWidth) : Machine width slots addressWidth :=
  match rom state.pc with
  | .halt => state
  | .expression instruction next =>
    ⟨{state.core with scratch:=WordHashExpressionRegisters.execute state.core.store instruction state.core.scratch},next⟩
  | .assign location next => ⟨WordHashCompiledBody.assigned location state.core,next⟩
  | .store next => ⟨WordHashCompiledBody.stored state.core,next⟩
  | .jump next => ⟨state.core,next⟩
  | .branch comparison yes no => ⟨state.core,if WordHashCompiledBody.checked comparison state.core then yes else no⟩

def run {width addressWidth slots : Nat} (rom : ROM width addressWidth) (stop : Word addressWidth) (fuel : Word addressWidth) (state : Machine width slots addressWidth) : Machine width slots addressWidth :=
  if state.pc=stop then state
  else if fuel.val=0 then state
  else run rom stop (word addressWidth (fuel.val-1)) (step rom state)
termination_by fuel.val
decreasing_by
  rw [word_value addressWidth _ (by have h:=fuel.isLt;omega)]
  omega

def Inside {width : Nat} (start size : Nat) (pc : Word width) : Prop := start≤pc.val ∧ pc.val<start+size

inductive Path {width addressWidth slots : Nat} (rom : ROM width addressWidth) (allowed : Word addressWidth → Prop) : Nat → Machine width slots addressWidth → Machine width slots addressWidth → Prop where
  | nil (state) : Path rom allowed 0 state state
  | cons {n state final} (here : allowed state.pc) (tail : Path rom allowed n (step rom state) final) :
      Path rom allowed (n+1) state final

theorem path_mono {width addressWidth slots : Nat} (rom : ROM width addressWidth) (left right : Word addressWidth → Prop) (h : ∀ pc,left pc → right pc)
    {n : Nat} {initial final : Machine width slots addressWidth} (path : Path rom left n initial final) : Path rom right n initial final := by
  induction path with
  | nil state => exact Path.nil state
  | cons here tail ih => exact Path.cons (h _ here) ih

theorem path_trans {width addressWidth slots : Nat} (rom : ROM width addressWidth) (allowed : Word addressWidth → Prop)
    {n m : Nat} {initial middle final : Machine width slots addressWidth} (first : Path rom allowed n initial middle)
    (second : Path rom allowed m middle final) : Path rom allowed (n+m) initial final := by
  induction first with
  | nil state => simpa only [Nat.zero_add] using second
  | cons here tail ih =>
    have ht:=Path.cons here (ih second)
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem run_path {width addressWidth slots : Nat} (rom : ROM width addressWidth) (allowed : Word addressWidth → Prop) (stop fuel : Word addressWidth)
    {n : Nat} {initial final : Machine width slots addressWidth} (path : Path rom allowed n initial final)
    (outside : ∀ pc,allowed pc → pc≠stop) (finished : final.pc=stop) (enough : n≤fuel.val) :
    run rom stop fuel initial=final := by
  induction path generalizing fuel with
  | nil state => rw [run,ite_eq_left finished]
  | @cons n state final here tail ih =>
    have hn:=outside state.pc here
    have hf : fuel.val≠0 := by omega
    have hv : (word addressWidth (fuel.val-1)).val=fuel.val-1 := word_value addressWidth _ (by have h:=fuel.isLt;omega)
    rw [run,ite_eq_right hn,ite_eq_right hf]
    exact ih _ finished (by rw [hv];omega)

def write {width addressWidth : Nat} (rom : ROM width addressWidth) (address : Word addressWidth) (cell : Cell width addressWidth) : ROM width addressWidth :=
  fun target=>if target=address then cell else rom target

def install {width addressWidth : Nat} : ROM width addressWidth → Nat → List (Cell width addressWidth) → ROM width addressWidth
  | rom,_,[] => rom
  | rom,start,head::rest => install (write rom (word addressWidth start) head) (start+1) rest

def Loaded {width addressWidth : Nat} (rom : ROM width addressWidth) : Nat → List (Cell width addressWidth) → Prop
  | _,[] => True
  | start,head::rest => rom (word addressWidth start)=head ∧ Loaded rom (start+1) rest

theorem loaded_append {width addressWidth : Nat} (rom : ROM width addressWidth) (start : Nat) (first second : List (Cell width addressWidth)) :
    Loaded rom start (first++second) ↔ Loaded rom start first ∧ Loaded rom (start+first.length) second := by
  induction first generalizing start with
  | nil => simp only [List.nil_append,Loaded,List.length_nil,Nat.add_zero,true_and]
  | cons head rest ih =>
    simp only [List.cons_append,Loaded,List.length_cons,ih]
    constructor
    · rintro ⟨h,hr,ht⟩;exact ⟨⟨h,hr⟩,by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht⟩
    · rintro ⟨⟨h,hr⟩,ht⟩;exact ⟨h,hr,by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht⟩

theorem install_outside {width addressWidth : Nat} (rom : ROM width addressWidth) (start : Nat) (cells : List (Cell width addressWidth))
    (fits : start+cells.length<2^addressWidth) (address : Word addressWidth) (outside : address.val<start ∨ start+cells.length≤address.val) :
    install rom start cells address=rom address := by
  induction cells generalizing rom start with
  | nil => rfl
  | cons head rest ih =>
    have hv : (word addressWidth start).val=start := word_value addressWidth _ (by simp only [List.length_cons] at fits;omega)
    have hn : address≠word addressWidth start := by intro he;have h:=congrArg Fin.val he;rw [hv] at h;simp only [List.length_cons] at outside;omega
    rw [install,ih _ _ (by simp only [List.length_cons] at fits;omega) (by simp only [List.length_cons] at outside;omega)]
    simp only [write,hn,ite_false]

theorem install_loaded {width addressWidth : Nat} (rom : ROM width addressWidth) (start : Nat) (cells : List (Cell width addressWidth))
    (fits : start+cells.length<2^addressWidth) : Loaded (install rom start cells) start cells := by
  induction cells generalizing rom start with
  | nil => trivial
  | cons head rest ih =>
    have hv : (word addressWidth start).val=start := word_value addressWidth _ (by simp only [List.length_cons] at fits;omega)
    have hs : start+1+rest.length<2^addressWidth := by simp only [List.length_cons] at fits;omega
    change install (write rom (word addressWidth start) head) (start+1) rest (word addressWidth start)=head ∧ _
    refine ⟨?_,ih _ _ hs⟩
    rw [install_outside _ _ _ hs _ (by rw [hv];exact Or.inl (by omega))]
    simp only [write,ite_true]

def image {width addressWidth : Nat} (cells : List (Cell width addressWidth)) : ROM width addressWidth := install (fun _=>.halt) 0 cells

theorem image_loaded {width addressWidth : Nat} (cells : List (Cell width addressWidth)) (fits : cells.length<2^addressWidth) : Loaded (image cells) 0 cells :=
  install_loaded _ _ _ (by omega)

theorem inside_start {width : Nat} (start size : Nat) (positive : 0<size) (fits : start+size<2^width) : Inside start size (word width start) := by
  unfold Inside
  rw [word_value width _ (by omega)]
  constructor <;> omega

theorem inside_weaken {width : Nat} (start small low high : Nat) (hlo : low≤start) (hhi : start+small≤low+high)
    (pc : Word width) (h : Inside start small pc) : Inside low high pc := by
  obtain ⟨hl,hh⟩:=h
  exact ⟨by omega,by omega⟩

end DynamicLexBFS.WordHashWideMachine
