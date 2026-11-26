module
public import SesePhiReturnSubstitution

@[expose] public section

/-! Independent Phi outer data and literal proper blocks imply the actual
returned assembled graph is everywhere valid. No assembly certificate is
an input; the new physical return contributes its proved singleton block. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

theorem sese_fresh_return_singleton_block (internal : V → V → Prop) (label : V → Q) :
    ∀ root, T1T2Collapse (attachReturn
      (inducedRelation (seseOptionInternal internal) (fun x => Option.map label x = none))
      (⟨none, rfl⟩ : {x : Option V // Option.map label x = none}) ⟨none, rfl⟩) root := by
  let point : {x : Option V // Option.map label x = none} := ⟨none, rfl⟩
  let relation := inducedRelation (seseOptionInternal internal) (fun x => Option.map label x = none)
  have one : ∀ x : {x : Option V // Option.map label x = none}, x = point := by
    intro x
    cases x with
    | mk x property =>
      cases x with
      | none => exact Subtype.ext rfl
      | some x => cases property
  have complete : ∀ x, x ∈ [point] := fun x => by rw [one x]; exact List.mem_singleton_self point
  have empty : ∀ a b, ¬ relation a b := by
    intro a b
    rw [one a, one b]
    exact False.elim
  have strong : Strong relation := by
    intro a b
    rw [one a, one b]
    exact Reach.refl
  have flat : Acyclic (deleteVertex relation point) := fun a b edge _ => empty a b edge.2.2
  have everywhere : ∀ root, T1T2Collapse relation root := by
    intro root
    exact (finite_collapse_iff_hu [point] complete (strong root)).mpr
      ⟨(fun _ _ => False), (fun _ _ => False.elim),
        (fun _ _ => False.elim), (fun a b edge _ => False.elim (empty a b edge))⟩
  exact (return_attachment_characterization [point] complete strong flat
    (fun a => empty a a) everywhere).1

theorem sese_phi_substitution_returned_everywhere (vertices : FiniteListing V) {h : V}
    {partition : PointedPartition V h} (data : SeseNormalizedCellData partition)
    (feed : SesePartitionAtom partition)
    (returned : ∀ root, T1T2Collapse (attachReturn data.val.2.2.val feed (sesePartitionRoot partition)) root) :
    ∀ root, T1T2Collapse (attachReturn (seseNormalizedRelation (⟨partition, data⟩ : SeseNormalizedAssembly V h))
      (data.val.2.1 feed).val h) root := by
  let label := sesePartitionLabel partition
  let entry : SesePartitionAtom partition → V := Subtype.val
  let exit : SesePartitionAtom partition → V := fun q => (data.val.2.1 q).val
  have entryIn : ∀ q, label (entry q) = q := sese_partition_entry_label partition
  have exitIn : ∀ q, label (exit q) = q := fun q => (data.val.2.1 q).property
  have rootFiber : ∀ x, label x = label h → x = h := sese_partition_root_fiber partition
  have roots := sese_partition_label_root partition
  have flat : Acyclic (deleteVertex data.val.2.2.val (label h)) := by
    exact Eq.mpr (congrArg (fun root => Acyclic (deleteVertex data.val.2.2.val root)) roots)
      data.val.2.2.property.2.1
  have outerValid : ∀ root, T1T2Collapse (attachReturn data.val.2.2.val feed (label h)) root := by
    exact Eq.mpr (congrArg (fun header => ∀ root,
      T1T2Collapse (attachReturn data.val.2.2.val feed header) root) roots) returned
  have optionEntryIn : ∀ q, Option.map label (Option.map entry q) = q := by
    intro q
    cases q with
    | none => rfl
    | some q => exact congrArg some (entryIn q)
  have optionExitIn : ∀ q, Option.map label (Option.map exit q) = q := by
    intro q
    cases q with
    | none => rfl
    | some q => exact congrArg some (exitIn q)
  have optionRootFiber : ∀ x, Option.map label x = Option.map label (some h) → x = some h := by
    intro x same
    cases x with
    | none => cases same
    | some x => exact congrArg some (rootFiber x (Option.some.inj same))
  have optionBlocks : ∀ q, q ≠ Option.map label (some h) → ∀ root,
      T1T2Collapse (attachReturn
        (inducedRelation (seseOptionInternal data.val.1) (fun x => Option.map label x = q))
        ⟨Option.map exit q, optionExitIn q⟩ ⟨Option.map entry q, optionEntryIn q⟩) root := by
    intro q different
    cases q with
    | none => exact sese_fresh_return_singleton_block data.val.1 label
    | some q =>
      exact sese_option_block_return_valid vertices.elements vertices.complete entryIn exitIn
        data.property.2.2.1 q
        (data.property.2.2.2 q (fun same => different (congrArg some same)))
  have raw := sese_substitution_everywhere (h := some h)
    (attachReturnVertices vertices.elements) (attach_return_vertices_complete vertices.elements vertices.complete)
    optionEntryIn optionExitIn optionRootFiber (sese_option_internal_fibers data.property.2.2.1)
    (attach_return_strong (u := feed) (h := label h) data.val.2.2.property.1)
    (attach_return_loopless (u := feed) (h := label h) data.val.2.2.property.2.2.1)
    (attach_return_flat (u := feed) flat) outerValid optionBlocks
  rw [sese_option_return_substitution entryIn exitIn rootFiber feed] at raw
  exact raw

end ReducibleFlow.Formal

