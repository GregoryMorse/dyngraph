module
public import WordHashCommonPrimitiveInstalledCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonPrimitiveFootprint
open WordHashLookupPacket (Word)
open WordHashCommonLayout (Layout width)
open WordHashCommonPrimitive (Machine Program Atom run)

inductive Access (layout : Layout) where
  | read (address : Word (width layout))
  | write (address : Word (width layout))

def address {layout : Layout} : Access layout → Word (width layout)
  | .read location | .write location => location

def atomAccess {layout : Layout} (instruction : Atom layout) (state : Machine layout) : List (Access layout) :=
  match instruction with
  | .load _ location => [.read (state.registers location)]
  | .store location _ => [.write (state.registers location)]
  | _ => []

-- The observer uses the SAME execution states at every sequence/branch.
def accesses {layout : Layout} : Program layout → Machine layout → List (Access layout)
  | .skip,_ => []
  | .atom instruction,state => atomAccess instruction state
  | .sequence first second,state => accesses first state++accesses second (run first state)
  | .branch comparison left right yes no,state =>
    if WordHashCommonPrimitive.compare comparison (state.registers left) (state.registers right)
      then accesses yes state else accesses no state

def Located {layout : Layout} (region : Word (width layout) → Prop) (trace : List (Access layout)) : Prop :=
  ∀ access,access∈trace → region (address access)

theorem memory_frame {layout : Layout} (program : Program layout) (state : Machine layout) (target : Word (width layout))
    (avoids : ∀ access,access∈accesses program state → access≠.write target) :
    (run program state).memory target=state.memory target := by
  induction program generalizing state with
  | skip => rfl
  | atom instruction =>
    cases instruction with
    | store location source =>
      have hn : target≠state.registers location := by
        intro same
        apply avoids (.write (state.registers location)) (by simp only [accesses,atomAccess,List.mem_singleton])
        exact congrArg Access.write same.symm
      exact WordHashCommonRAM.write_other _ _ _ _ hn
    | literal | move | load | binary => rfl
  | sequence first second ihf ihs =>
    have hf:=ihf state (fun access member=>avoids access (List.mem_append_left _ member))
    have hs:=ihs (run first state) (fun access member=>avoids access (List.mem_append_right _ member))
    exact hs.trans hf
  | branch comparison left right yes no ihy ihn =>
    dsimp only [accesses] at avoids
    dsimp only [run]
    split
    · rename_i selected
      simp only [selected] at avoids
      exact ihy state avoids
    · rename_i selected
      simp only [selected] at avoids
      exact ihn state avoids

theorem store_accesses (layout : Layout) (location value : Word (width layout)) (state : Machine layout) :
    accesses (WordHashCommonPrimitiveInstall.storeWord layout location value) state=[.write location] := by
  simp [WordHashCommonPrimitiveInstall.storeWord,WordHashCommonPrimitive.block,accesses,atomAccess,
    run,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put]

theorem fields_located (layout : Layout) (pc : Nat) (values : WordHashCommonCode.Fields layout) (n : Nat)
    (state : Machine layout) (hp : pc<layout.length) (hn : n≤6) :
    Located (WordHashCommonLayout.Within layout .code)
      (accesses (WordHashCommonPrimitiveInstall.fields layout pc values n) state) := by
  induction n with
  | zero => intro access member;cases member
  | succ n ih =>
    intro access member
    simp only [WordHashCommonPrimitiveInstall.fields,accesses,store_accesses,List.mem_append,List.mem_singleton] at member
    rcases member with earlier|same
    · exact ih (by omega) access earlier
    · subst access
      exact WordHashCommonLayout.code_within layout pc n hp (by omega)

theorem fields_access_length (layout : Layout) (pc : Nat) (values : WordHashCommonCode.Fields layout) (n : Nat)
    (state : Machine layout) : (accesses (WordHashCommonPrimitiveInstall.fields layout pc values n) state).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [WordHashCommonPrimitiveInstall.fields,accesses,List.length_append,store_accesses,List.length_cons,List.length_nil,ih]

theorem image_located (layout : Layout) (start : Nat) (instructions : List (WordHashCommonImage.Cell layout))
    (state : Machine layout) (fits : start+instructions.length≤layout.length) :
    Located (WordHashCommonLayout.Within layout .code)
      (accesses (WordHashCommonPrimitiveInstall.image layout start instructions) state) := by
  induction instructions generalizing start state with
  | nil => intro access member;cases member
  | cons instruction rest ih =>
    intro access member
    simp only [WordHashCommonPrimitiveInstall.image,accesses,List.mem_append] at member
    rcases member with first|later
    · exact fields_located layout start (WordHashCommonCode.encode layout instruction) 6 state
        (by simp only [List.length_cons] at fits;omega) (by decide) access first
    · exact ih (start+1) _ (by simp only [List.length_cons] at fits;omega) access later

theorem image_access_length (layout : Layout) (start : Nat) (instructions : List (WordHashCommonImage.Cell layout))
    (state : Machine layout) : (accesses (WordHashCommonPrimitiveInstall.image layout start instructions) state).length=6*instructions.length := by
  induction instructions generalizing start state with
  | nil => rfl
  | cons instruction rest ih =>
    simp only [WordHashCommonPrimitiveInstall.image,accesses,List.length_append,WordHashCommonPrimitiveInstall.cell,
      fields_access_length,ih,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem controls_accesses (layout : Layout) (stop : Word layout.addressWidth) (state : Machine layout) :
    accesses (WordHashCommonPrimitiveInstall.controls layout stop) state=
      [.write (WordHashCommonLayout.controlAddress layout 0),.write (WordHashCommonLayout.controlAddress layout 1),
       .write (WordHashCommonLayout.controlAddress layout 2)] := by
  simp only [WordHashCommonPrimitiveInstall.controls,accesses,store_accesses,List.cons_append,List.nil_append]

theorem ready_located (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) (state : Machine layout)
    (room : WordHashCodeCompile.size program≤layout.length) :
    Located (fun location=>WordHashCommonLayout.Within layout .code location ∨ WordHashCommonLayout.Within layout .control location)
      (accesses (WordHashCommonPrimitiveInstall.ready layout program) state) := by
  intro access member
  simp only [WordHashCommonPrimitiveInstall.ready,accesses,controls_accesses,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with image|atZero|atOne|atTwo
  · exact Or.inl (image_located layout 0 _ state (by rw [Nat.zero_add,WordHashWideCompile.compile_length];exact room) access image)
  · subst access;exact Or.inr (WordHashCommonLayout.control_within layout 0 (by decide))
  · subst access;exact Or.inr (WordHashCommonLayout.control_within layout 1 (by decide))
  · subst access;exact Or.inr (WordHashCommonLayout.control_within layout 2 (by decide))

theorem ready_access_length (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) (state : Machine layout) :
    (accesses (WordHashCommonPrimitiveInstall.ready layout program) state).length=6*WordHashCodeCompile.size program+3 := by
  simp only [WordHashCommonPrimitiveInstall.ready,accesses,List.length_append,image_access_length,
    controls_accesses,List.length_cons,List.length_nil,WordHashWideCompile.compile_length]

theorem ready_frame (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) (state : Machine layout)
    (room : WordHashCodeCompile.size program≤layout.length) (target : Word (width layout))
    (outside : ¬WordHashCommonLayout.Within layout .code target ∧ ¬WordHashCommonLayout.Within layout .control target) :
    (run (WordHashCommonPrimitiveInstall.ready layout program) state).memory target=state.memory target := by
  apply memory_frame
  intro access member same
  have hl:=ready_located layout program state room access member
  rw [same] at hl
  rcases hl with code|control
  · exact outside.1 code
  · exact outside.2 control

end DynamicLexBFS.WordHashCommonPrimitiveFootprint
