module
public import WordHashCommonROMRelation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMReadOnly
open WordHashCommonLayout (Layout width past)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonLoaderPlan (Op step execute)
open WordHashCommonROMInstall (ImageLoaded Loaded codeAddress)
open WordHashCommonROMRelation (Match)

theorem step_extra (cfg : Layout) (op : Op) (state : State cfg)
    (safe : op=.store → (state.core.registers .x).val<past cfg)
    (address : WordHashLookupPacket.Word (width cfg)) (extra : past cfg≤address.val) :
    (step op state).core.memory address=state.core.memory address := by
  cases op with
  | literal | base | mask | add | bitAnd => rfl
  | store =>
    apply WordHashCommonRAM.write_other (layout:=cfg)
    intro same
    have eqv:=congrArg (fun a : WordHashLookupPacket.Word (width cfg)=>a.val) same
    have before:=safe rfl
    omega

theorem execute_extra (cfg : Layout) (ops : List Op) (state : State cfg)
    (safe : WordHashCommonROMStoreSafety.Safe cfg ops state)
    (address : WordHashLookupPacket.Word (width cfg)) (extra : past cfg≤address.val) :
    (execute ops state).1.core.memory address=state.core.memory address := by
  induction ops generalizing state with
  | nil => rfl
  | cons op rest ih => exact (ih (step op state) safe.2).trans (step_extra cfg op state safe.1 address extra)

theorem code_extra (dataWidth pc field : Nat) (hp : pc<WordHashCommonPlanCatalogue.capacity) (hf : field<6) :
    past (layout dataWidth budget)≤(codeAddress dataWidth budget pc field).val := by
  have small : 6*pc+field<WordHashCommonROMFetch.headerOffset := by
    dsimp only [WordHashCommonROMFetch.headerOffset]
    omega
  have room:=Nat.lt_trans small WordHashCommonROMFetch.header_room
  change past (layout dataWidth budget)≤(WordHashCommonROMLayout.address dataWidth budget (6*pc+field)).val
  rw [WordHashCommonROMLayout.address_value dataWidth budget _ room]
  omega

theorem step_image (dataWidth : Nat) (op : Op) (state : State (layout dataWidth budget))
    (safe : op=.store → (state.core.registers .x).val<past (layout dataWidth budget))
    (pc : Nat) (ops : List Op) (room : pc+ops.length≤WordHashCommonPlanCatalogue.capacity)
    (loaded : ImageLoaded dataWidth budget state.core.memory pc ops) :
    ImageLoaded dataWidth budget (step op state).core.memory pc ops := by
  induction ops generalizing pc with
  | nil => trivial
  | cons head rest ih =>
    simp only [List.length_cons] at room
    constructor
    · intro field hf
      rw [step_extra (layout dataWidth budget) op state safe _ (code_extra dataWidth pc field (by omega) hf)]
      exact loaded.1 field hf
    · exact ih (pc+1) (by omega) loaded.2

theorem match_image {dataWidth : Nat} (left right : State (layout dataWidth budget))
    (h : Match dataWidth left right) (pc : Nat) (ops : List Op)
    (room : pc+ops.length≤WordHashCommonPlanCatalogue.capacity)
    (loaded : ImageLoaded dataWidth budget right.core.memory pc ops) :
    ImageLoaded dataWidth budget left.core.memory pc ops := by
  induction ops generalizing pc with
  | nil => trivial
  | cons head rest ih =>
    simp only [List.length_cons] at room
    constructor
    · intro field hf
      rw [h.memory _ (WordHashCommonROMCounter.header_ne_code dataWidth pc field (by omega) hf)]
      exact loaded.1 field hf
    · exact ih (pc+1) (by omega) loaded.2

theorem execute_image (dataWidth : Nat) (plan : List Op) (state : State (layout dataWidth budget))
    (safe : WordHashCommonROMStoreSafety.Safe (layout dataWidth budget) plan state)
    (pc : Nat) (ops : List Op) (room : pc+ops.length≤WordHashCommonPlanCatalogue.capacity)
    (loaded : ImageLoaded dataWidth budget state.core.memory pc ops) :
    ImageLoaded dataWidth budget (execute plan state).1.core.memory pc ops := by
  induction plan generalizing state with
  | nil => exact loaded
  | cons op rest ih => exact ih (step op state) safe.2 (step_image dataWidth op state safe.1 pc ops room loaded)

end DynamicLexBFS.WordHashCommonROMReadOnly
