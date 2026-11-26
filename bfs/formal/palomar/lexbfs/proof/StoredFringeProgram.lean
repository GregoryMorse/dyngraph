module
public import StoredFringeInput

@[expose] public section

/-! Compose maintained leaf lookup, stored parent walks and stable grouping.
The shape is a proof witness; execution reads only the indexed stores and
the supplied suffix/residue enumeration. Its construction is separate. -/
namespace DynamicLexBFS.StoredFringeProgram
open History CertificateHeap
variable {α : Type}

theorem labels_map (F : MemoWalk.Forest) (input : List (α × Nat)) :
    StoredCertificateFringe.labels F input = input.map (fun z => (z.1,MemoWalk.target F z.2)) := by
  induction input with
  | nil => rfl
  | cons z zs ih =>
    exact congrArg (List.cons (z.1,MemoWalk.target F z.2)) ih

def reconstruct (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (shape : Shape α) (T : Nat) (hv : CertificateRecord.Valid state.certificate shape)
    (he : CertificateFootprint.Exact state.certificate shape) (input : List α) : FringeProgram.Result α :=
  let prepared := LeafInput.prepare state done input
  let out := FringeProgram.reconstruct (StoredCertificateWalk.forest state.certificate shape T hv he) prepared.1
  ⟨out.cells,prepared.2+out.charge⟩

theorem reconstruct_groups (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (shape : Shape α) (T : Nat) (hv : CertificateRecord.Valid state.certificate shape)
    (he : CertificateFootprint.Exact state.certificate shape) (input : List α) :
    (reconstruct state done shape T hv he input).cells =
      FringeGrouping.groups ((LeafInput.prepare state done input).1.map
        (fun z => (z.1,MemoWalk.target (StoredCertificateWalk.forest state.certificate shape T hv he) z.2))) := by
  change (FringeProgram.reconstruct _ _).cells = _
  rw [StoredCertificateFringe.reconstruct_groups state.certificate shape cells T hv he,labels_map]

theorem reconstruct_charge (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (shape : Shape α) (T : Nat) (hv : CertificateRecord.Valid state.certificate shape)
    (he : CertificateFootprint.Exact state.certificate shape) (input : List α) :
    (reconstruct state done shape T hv he input).charge ≤
      21 * input.length + 8 * EventCharge.laterEvents T (interpret cells shape) := by
  have h := StoredCertificateFringe.reconstruct_charge state.certificate shape cells T hv he
    (LeafInput.prepare state done input).1
  rw [StoredFringeInput.prepare_length] at h
  change (LeafInput.prepare state done input).2 + (FringeProgram.reconstruct _ _).charge ≤ _
  rw [LeafInput.prepare_charge]
  omega

/-- The result contains the actual cut-root handles and exact ordered
member lists, not only a permutation or groups by unspecified targets.
The input-order equation describes the old stored state, not the output. -/
theorem recorded_correct_cost [DecidableEq α] (E : α → α → Bool) (r : α)
    (V pre suffix input : List α) (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (pre ++ suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (run E 1 (pre ++ suffix) (Size.initial r V)))
    (hi : input = suffix ++ (fringe (interpret cells shape)).flatten) :
    let out := reconstruct state done shape pre.length hm.certificate hm.footprint input
    out.cells = StoredCut.cutCells cells pre.length shape ∧
    out.cells.map Prod.snd = fringe (cut pre.length (interpret cells shape)) ∧
    out.charge ≤ 21 * input.length + 8 * EventCharge.laterEvents pre.length (interpret cells shape) := by
  have hcells : (reconstruct state done shape pre.length hm.certificate hm.footprint input).cells =
      StoredCut.cutCells cells pre.length shape := by
    rw [reconstruct_groups state done cells,hi,
      StoredFringeInput.stored_ordered_targets E r V pre suffix state done cells order shape hm hd hr hn hv he,
      StoredCut.groups_cutLabels cells pre.length shape hm.certificate.unique]
  refine ⟨hcells,?_,reconstruct_charge state done cells shape pre.length hm.certificate hm.footprint input⟩
  rw [hcells,StoredCut.cutCells_fringe]

end DynamicLexBFS.StoredFringeProgram
