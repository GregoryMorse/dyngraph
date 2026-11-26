module
public import WordHashCommonInstall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonImage
open WordHashCommonLayout (Layout width codeAddress)
open WordHashCommonRAM (Memory Typed Rep)
open WordHashCommonCode (Loaded)
open WordHashCommonInstall (installCell)

abbrev Cell (layout : Layout) := WordHashWideMachine.Cell layout.dataWidth layout.addressWidth

def install (layout : Layout) : Memory layout → Nat → List (Cell layout) → Memory layout
  | memory,_,[] => memory
  | memory,start,cell::rest => install layout (installCell layout memory start cell) (start+1) rest

def ImageLoaded (layout : Layout) (memory : Memory layout) : Nat → List (Cell layout) → Prop
  | _,[] => True
  | start,cell::rest => Loaded layout memory start cell ∧ ImageLoaded layout memory (start+1) rest

theorem cell_other (layout : Layout) (memory : Memory layout) (pc : Nat) (cell : Cell layout)
    (other index : Nat) (hp : pc<layout.length) (ho : other<layout.length) (hi : index<6) (different : other≠pc) :
    installCell layout memory pc cell (codeAddress layout other index)=memory (codeAddress layout other index) := by
  apply WordHashCommonInstall.installed_outside
  intro field hf same
  exact different (WordHashCommonInstall.address_injective layout ho hp hi hf same).1

theorem install_before (layout : Layout) (memory : Memory layout) (start : Nat) (cells : List (Cell layout))
    (other index : Nat) (fits : start+cells.length≤layout.length) (before : other<start) (hi : index<6) :
    install layout memory start cells (codeAddress layout other index)=memory (codeAddress layout other index) := by
  induction cells generalizing memory start with
  | nil => rfl
  | cons cell rest ih =>
    rw [install,ih _ _ (by simp only [List.length_cons] at fits;omega) (by omega)]
    exact cell_other layout memory start cell other index (by simp only [List.length_cons] at fits;omega) (by omega) hi (by omega)

theorem install_rep {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (start : Nat) (cells : List (Cell layout)) (fits : start+cells.length≤layout.length) :
    Rep layout (install layout memory start cells) state := by
  induction cells generalizing memory start with
  | nil => exact h
  | cons cell rest ih =>
    have hp : start<layout.length := by simp only [List.length_cons] at fits;omega
    have hc:=WordHashCommonInstall.installed_rep h start (WordHashCommonCode.encode layout cell) hp 6 (by decide)
    exact ih hc (start+1) (by simp only [List.length_cons] at fits;omega)

theorem install_loaded (layout : Layout) (memory : Memory layout) (start : Nat) (cells : List (Cell layout))
    (fits : start+cells.length≤layout.length) : ImageLoaded layout (install layout memory start cells) start cells := by
  induction cells generalizing memory start with
  | nil => trivial
  | cons cell rest ih =>
    have hp : start<layout.length := by simp only [List.length_cons] at fits;omega
    have hr : start+1+rest.length≤layout.length := by simp only [List.length_cons] at fits;omega
    have hc:=WordHashCommonInstall.cell_loaded layout memory start cell hp
    change Loaded layout (install layout (installCell layout memory start cell) (start+1) rest) start cell ∧ _
    refine ⟨?_,ih _ _ hr⟩
    constructor
    · rw [install_before layout _ (start+1) rest start 0 hr (by omega) (by decide)]
      exact hc.tag
    · rw [install_before layout _ (start+1) rest start 1 hr (by omega) (by decide)]
      exact hc.a
    · rw [install_before layout _ (start+1) rest start 2 hr (by omega) (by decide)]
      exact hc.b
    · rw [install_before layout _ (start+1) rest start 3 hr (by omega) (by decide)]
      exact hc.c
    · rw [install_before layout _ (start+1) rest start 4 hr (by omega) (by decide)]
      exact hc.d
    · rw [install_before layout _ (start+1) rest start 5 hr (by omega) (by decide)]
      exact hc.next

end DynamicLexBFS.WordHashCommonImage
