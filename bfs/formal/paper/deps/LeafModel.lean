module
public import StoredEnumeration

@[expose] public section

/-! Rebase an unchanged stored machine on an equivalent history. This
lets the completed operational update expose the canonical replay model
while retaining its actually computed node, partition and index stores. -/
namespace DynamicLexBFS.LeafModel
open History CertificateHeap
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem transport (state : LeafMachine.State α) (seen : List α) (left right : Tree α)
    (hm : LeafMachine.Model state seen left) (he : Equiv left right) :
    LeafMachine.Model state seen right := by
  obtain ⟨cells,order,hv,hQ,hs,hp,hb⟩ := hm.1
  obtain ⟨storedCells,storedOrder,shape,hbase,hstored,hdone⟩ := hm.2
  exact ⟨⟨cells,order,hv,CellwiseReplay.trans hQ (PartitionIdentity.history_cellwise he),hs,hp,hb⟩,
    ⟨storedCells,storedOrder,shape,hbase,hstored.trans he,hdone⟩⟩

theorem reference (state : LeafMachine.State α) (seen : List α) (h reference : Tree α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hm : LeafMachine.Model state seen h) (hb : CertificateMachine.Model state.base cells order shape)
    (he : Equiv (interpret cells shape) reference) : LeafMachine.Model state seen reference := by
  obtain ⟨oldCells,oldOrder,oldShape,hold,hh,_⟩ := hm.2
  have hc := (PartitionIdentity.valid_unique state.base.partition oldCells cells oldOrder order hold.partition hb.partition).1
  have hs := CertificateIdentity.valid_exact_unique state.base.certificate oldShape shape
    hold.certificate hb.certificate hold.footprint
  rw [hc,hs] at hh
  exact transport state seen h reference hm (hh.symm.trans he)

end DynamicLexBFS.LeafModel
