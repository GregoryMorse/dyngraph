module
public import AddressedNameRelease
public import CertificateIndexPointers
public import CertificateReclaim

@[expose] public section


set_option autoImplicit false

/-! Address images of both certificate indices. Physical writes include
their pointer values. Extending or releasing a certificate association
preserves the indices by their actual current representation invariants.
Vertex keys and cell-slot coverage have further word obligations. -/
namespace DynamicLexBFS.AddressedCertificateMaps
open SparseNameBindings
variable {α : Type}

def cellImage (names slots : State) (map : CertificateCellMap.Map) (physical : Nat) : Option Nat :=
  match slots.reverse physical with
  | none => none
  | some slot => (map slot).map (SparseNameResolve.resolve names)

def doneImage (names : State) (map : CertificateLeafMap.Map α) (vertex : α) : Option Nat :=
  (map vertex).map (SparseNameResolve.resolve names)

theorem cell_lookup (names slots : State) (live starts : List Nat) (hm : Model slots live starts)
    (map : CertificateCellMap.Map) (logical physical : Nat) (hf : slots.forward logical=some physical) :
    cellImage names slots map physical=(map logical).map (SparseNameResolve.resolve names) := by
  rw [cellImage,(hm.inverse logical physical).mp hf]

theorem cell_write (names slots : State) (live starts : List Nat) (hm : Model slots live starts)
    (map : CertificateCellMap.Map) (logical physical : Nat) (value : Option Nat)
    (hf : slots.forward logical=some physical) :
    cellImage names slots (CertificateCellMap.put map logical value)=
      CertificateCellMap.put (cellImage names slots map) physical (value.map (SparseNameResolve.resolve names)) := by
  funext address
  by_cases he : address=physical
  · subst address
    have hr := (hm.inverse logical physical).mp hf
    simp only [cellImage,hr,CertificateCellMap.put,ite_eq_left]
  · cases hr : slots.reverse address with
    | none => simp only [cellImage,hr,CertificateCellMap.put,ite_eq_right he]
    | some other =>
      have ho : other≠logical := by
        intro h
        subst other
        have hold := (hm.inverse logical address).mpr hr
        have hp : physical=address := Option.some.inj (hf.symm.trans hold)
        exact he hp.symm
      simp only [cellImage,hr,CertificateCellMap.put,ite_eq_right he,ite_eq_right ho]

theorem done_write [DecidableEq α] (names : State) (map : CertificateLeafMap.Map α)
    (vertex : α) (logical physical : Nat) (hf : names.forward logical=some physical) :
    doneImage names (CertificateLeafMap.put map vertex logical)=
      CertificateLeafMap.put (doneImage names map) vertex physical := by
  funext other
  by_cases he : other=vertex <;>
    simp only [doneImage,CertificateLeafMap.put,he,ite_true,ite_false,Option.map_some,
      SparseNameResolve.resolve,hf,Option.getD_some]

theorem done_erase [DecidableEq α] (names : State) (map : CertificateLeafMap.Map α) (vertex : α) :
    doneImage names (CertificateReclaim.eraseDone map vertex)=
      CertificateReclaim.eraseDone (doneImage names map) vertex := by
  funext other
  by_cases he : other=vertex <;> simp only [doneImage,CertificateReclaim.eraseDone,he,
    ite_true,ite_false,Option.map_none]

theorem cell_extend (names slots : State) (map : CertificateCellMap.Map)
    (hb : ∀ slot logical,map slot=some logical → logical<names.next) :
    cellImage (reserve (reserve names).1).1 slots map=cellImage names slots map := by
  funext physical
  cases hr : slots.reverse physical with
  | none => simp only [cellImage,hr]
  | some slot =>
    simp only [cellImage,hr]
    change (map slot).map (SparseNameResolve.resolve (reserve (reserve names).1).1)=
      (map slot).map (SparseNameResolve.resolve names)
    cases hf : map slot with
    | none => rfl
    | some logical =>
      exact congrArg Option.some (SparseNameResolve.reserve_twice_old names logical (hb slot logical hf))

theorem done_extend (names : State) (map : CertificateLeafMap.Map α)
    (hb : ∀ vertex logical,map vertex=some logical → logical<names.next) :
    doneImage (reserve (reserve names).1).1 map=doneImage names map := by
  funext vertex
  change (map vertex).map (SparseNameResolve.resolve (reserve (reserve names).1).1)=
    (map vertex).map (SparseNameResolve.resolve names)
  cases hf : map vertex with
  | none => rfl
  | some logical =>
    exact congrArg Option.some (SparseNameResolve.reserve_twice_old names logical (hb vertex logical hf))

theorem cell_release (names slots : State) (map : CertificateCellMap.Map) (physical erased : Nat)
    (hr : names.reverse physical=some erased) (hb : ∀ slot logical,map slot=some logical → logical≠erased) :
    cellImage (release names physical) slots map=cellImage names slots map := by
  funext address
  cases hslot : slots.reverse address with
  | none => simp only [cellImage,hslot]
  | some slot =>
    simp only [cellImage,hslot]
    change (map slot).map (SparseNameResolve.resolve (release names physical))=
      (map slot).map (SparseNameResolve.resolve names)
    cases hf : map slot with
    | none => rfl
    | some logical =>
      exact congrArg Option.some (SparseNameResolve.release_other names physical erased logical hr (hb slot logical hf))

theorem done_release (names : State) (map : CertificateLeafMap.Map α) (physical erased : Nat)
    (hr : names.reverse physical=some erased)
    (hb : ∀ vertex logical,map vertex=some logical → logical≠erased) :
    doneImage (release names physical) map=doneImage names map := by
  funext vertex
  change (map vertex).map (SparseNameResolve.resolve (release names physical))=
    (map vertex).map (SparseNameResolve.resolve names)
  cases hf : map vertex with
  | none => rfl
  | some logical =>
    exact congrArg Option.some (SparseNameResolve.release_other names physical erased logical hr (hb vertex logical hf))

theorem cell_extend_valid (names slots : State) (state : CertificateRecord.State α) (shape : CertificateHeap.Shape α)
    (hv : CertificateRecord.Valid state shape) (hc : names.next=state.next)
    (map : CertificateCellMap.Map) (hm : CertificateCellMap.Rep map shape) :
    cellImage (reserve (reserve names).1).1 slots map=cellImage names slots map := by
  apply cell_extend
  intro slot logical hf
  rw [hc]
  exact CertificateIndexPointers.cell_value_bound state shape hv map hm slot logical hf

theorem done_extend_valid (names : State) (state : CertificateRecord.State α) (shape : CertificateHeap.Shape α)
    (hv : CertificateRecord.Valid state shape) (hc : names.next=state.next)
    (map : CertificateLeafMap.Map α) (hm : CertificateLeafMap.Rep map shape) :
    doneImage (reserve (reserve names).1).1 map=doneImage names map := by
  apply done_extend
  intro vertex logical hf
  rw [hc]
  exact CertificateIndexPointers.done_value_bound state shape hv map hm vertex logical hf

theorem cell_release_valid (names slots : State) (physical erased : Nat) (hr : names.reverse physical=some erased)
    (shape : CertificateHeap.Shape α) (map : CertificateCellMap.Map) (hm : CertificateCellMap.Rep map shape)
    (ha : erased∉CertificateHeap.handles shape) :
    cellImage (release names physical) slots map=cellImage names slots map := by
  exact cell_release names slots map physical erased hr
    (CertificateIndexPointers.cell_removed_value shape map hm erased ha)

theorem done_release_valid (names : State) (physical erased : Nat) (hr : names.reverse physical=some erased)
    (shape : CertificateHeap.Shape α) (map : CertificateLeafMap.Map α) (hm : CertificateLeafMap.Rep map shape)
    (ha : erased∉CertificateHeap.handles shape) :
    doneImage (release names physical) map=doneImage names map := by
  exact done_release names map physical erased hr
    (CertificateIndexPointers.done_removed_value shape map hm erased ha)

end DynamicLexBFS.AddressedCertificateMaps
