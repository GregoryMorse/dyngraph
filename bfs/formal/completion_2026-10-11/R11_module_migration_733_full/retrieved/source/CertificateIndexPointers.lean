module
public import CertificateCellMap
public import CertificateLeafMap

@[expose] public section


set_option autoImplicit false

/-! The maintained cell and completed-vertex indices point to nodes in
the represented certificate. Their value bounds and absence of removed
references follow from the actual index relations and current shape. -/
namespace DynamicLexBFS.CertificateIndexPointers
open CertificateHeap
variable {α : Type}

theorem cell_row_handle (shape : Shape α) (slot logical : Nat)
    (hr : (slot,logical)∈CertificateCellMap.rows shape) : logical∈handles shape := by
  induction shape with
  | cell key source =>
    have he := congrArg Prod.snd (List.mem_singleton.mp hr)
    exact List.mem_singleton.mpr he
  | done _ _ _ => cases hr
  | branch key _ _ left right ihl ihr =>
    rcases List.mem_append.mp hr with hl | hright
    · exact List.mem_cons_of_mem key (List.mem_append_left _ (ihl hl))
    · exact List.mem_cons_of_mem key (List.mem_append_right _ (ihr hright))

theorem done_row_handle (shape : Shape α) (vertex : α) (logical : Nat)
    (hr : (vertex,logical)∈CertificateLeafMap.rows shape) : logical∈handles shape := by
  induction shape with
  | cell _ _ => cases hr
  | done key value _ =>
    have he := congrArg Prod.snd (List.mem_singleton.mp hr)
    exact List.mem_singleton.mpr he
  | branch key _ _ left right ihl ihr =>
    rcases List.mem_append.mp hr with hl | hright
    · exact List.mem_cons_of_mem key (List.mem_append_left _ (ihl hl))
    · exact List.mem_cons_of_mem key (List.mem_append_right _ (ihr hright))

theorem cell_value_bound (state : CertificateRecord.State α) (shape : Shape α)
    (hv : CertificateRecord.Valid state shape) (map : CertificateCellMap.Map)
    (hm : CertificateCellMap.Rep map shape) (slot logical : Nat) (hf : map slot=some logical) :
    logical<state.next := by
  exact hv.bounded logical (cell_row_handle shape slot logical ((hm slot logical).mp hf))

theorem done_value_bound (state : CertificateRecord.State α) (shape : Shape α)
    (hv : CertificateRecord.Valid state shape) (map : CertificateLeafMap.Map α)
    (hm : CertificateLeafMap.Rep map shape) (vertex : α) (logical : Nat) (hf : map vertex=some logical) :
    logical<state.next := by
  exact hv.bounded logical (done_row_handle shape vertex logical ((hm vertex logical).mp hf))

theorem cell_removed_value (shape : Shape α) (map : CertificateCellMap.Map)
    (hm : CertificateCellMap.Rep map shape) (erased : Nat) (ha : erased∉handles shape)
    (slot logical : Nat) (hf : map slot=some logical) : logical≠erased := by
  intro he
  exact ha (he ▸ cell_row_handle shape slot logical ((hm slot logical).mp hf))

theorem done_removed_value (shape : Shape α) (map : CertificateLeafMap.Map α)
    (hm : CertificateLeafMap.Rep map shape) (erased : Nat) (ha : erased∉handles shape)
    (vertex : α) (logical : Nat) (hf : map vertex=some logical) : logical≠erased := by
  intro he
  exact ha (he ▸ done_row_handle shape vertex logical ((hm vertex logical).mp hf))

end DynamicLexBFS.CertificateIndexPointers
