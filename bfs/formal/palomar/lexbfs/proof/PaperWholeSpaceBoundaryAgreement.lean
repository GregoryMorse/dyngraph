module
public import PaperWholeSpaceSearchAgreement
public import StoredExecutable

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

/-! LEX:thm:correct and LEX:complexity:certificate_space. In a cut, the
release-aware drain removes the same ordered members as the reference.
The preserved heap and cell-map fields also yield identical fringe groups
and boundary-surgery inputs. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryAgreement
open History CertificateHeap PaperWholeSpaceStoredFinish

theorem input_agrees (left right : LeafMachine.State Nat) (same : Common left right) (input : List Nat) :
    LeafInput.prepare left.base left.done input=LeafInput.prepare right.base right.done input := by
  induction input with
  | nil => rfl
  | cons v rest ih =>
    have lookup : CertificateLeafMap.locate left.base left.done v=CertificateLeafMap.locate right.base right.done v := by
      simp only [CertificateLeafMap.locate,same.fields.members,same.fields.map,same.done]
    simp only [LeafInput.prepare,lookup,ih]

theorem groups_agree (left right : LeafMachine.State Nat) (same : Common left right) (T : Nat)
    (l : StoredExecutable.Supported left.base) (r : StoredExecutable.Supported right.base) (input : List Nat) :
    StoredExecutable.reconstruct left.base left.done T l input =
      StoredExecutable.reconstruct right.base right.done T r input := by
  have forest : StoredExecutable.forest left.base T l=StoredExecutable.forest right.base T r := by
    have h := same.fields.certificate
    unfold StoredExecutable.forest
    simp only [h]
  simp only [StoredExecutable.reconstruct,input_agrees left right same input,forest]

theorem cut_rows_agree (left right : LeafMachine.State Nat) (same : Common left right) (T : Nat)
    (l : StoredExecutable.Supported left.base) (r : StoredExecutable.Supported right.base) (input : List Nat) :
    let first := StoredExecutable.prepare left.base left.done T l input
    let second := StoredExecutable.prepare right.base right.done T r input
    first.view=second.view ∧ first.rows=second.rows := by
  have view : CollapseView.ofMachine left.base left.done=CollapseView.ofMachine right.base right.done := by
    simp only [CollapseView.ofMachine,same.fields.certificate,same.fields.map,same.fields.slot,same.done]
  constructor <;> simp [StoredExecutable.prepare,groups_agree left right same T l r input,view]

theorem reseed_members (rows : List (Nat × List Nat)) (left right : IndexedRefinement.State Nat)
    (same : left.members=right.members) : (NamedSeed.append rows left).1.members=(NamedSeed.append rows right).1.members := by
  induction rows generalizing left right with
  | nil => exact same
  | cons row rest ih =>
    obtain ⟨cell,vertices⟩ := row
    apply ih (IndexedSeed.appendCell left cell vertices).1 (IndexedSeed.appendCell right cell vertices).1
    change (IndexedSeed.insertMany cell vertices left.members).1=(IndexedSeed.insertMany cell vertices right.members).1
    rw [same]

theorem reseed_common (out : BoundaryLocal.Output Nat) (left right : IndexedRefinement.State Nat)
    (cells : Nat → List Nat) (shape : Shape Nat) (position : PositionStore.Store Nat) (T : Nat)
    (model : CollapseView.Model out.state cells shape)
    (l : IndexedRefinement.Valid left (fun _ => []) [])
    (r : IndexedRefinement.Valid right (fun _ => []) [])
    (same : left.members=right.members)
    (rows : out.rows=CutContext.liveCells cells shape) (nonzero : ∀ c∈out.rows.map Prod.fst,0<c) :
    Common (StoredUpdate.start (BoundarySeed.seed out left) position T)
      (StoredUpdate.start (BoundarySeed.seed out right) position T) := by
  have lState := BoundarySeed.seed_correct_cost out left cells shape model l rows nonzero
  have rState := BoundarySeed.seed_correct_cost out right cells shape model r rows nonzero
  refine ⟨⟨?_,rfl,rfl,rfl⟩,rfl,rfl,⟨cells,out.rows.map Prod.fst,shape,lState.1,rState.1⟩⟩
  exact reseed_members out.rows left right same

theorem corrected_agrees (left right : LeafMachine.State Nat) (same : Common left right)
    (T : Nat) (ins : Bool) (pivot y : Nat) (position : PositionStore.Store Nat)
    (l : StoredExecutable.Supported left.base) (r : StoredExecutable.Supported right.base)
    (input : List Nat) (partition : IndexedRefinement.State Nat)
    (cells : Nat → List Nat) (shape : Shape Nat)
    (drained : IndexedRefinement.Valid partition (fun _ => []) [])
    (members : partition.members=(IndexedDrain.drain input right.base.partition).1.members)
    (drainedRight : IndexedRefinement.Valid (IndexedDrain.drain input right.base.partition).1 (fun _ => []) [])
    (assembled :
      let cut := StoredExecutable.prepare left.base left.done T l input
      let out := BoundaryAssemble.assemble cut.view cut.rows ins pivot y T
      CollapseView.Model out.state cells shape ∧ out.rows=CutContext.liveCells cells shape ∧
        (∀ c∈out.rows.map Prod.fst, 0<c)) :
    let cut := StoredExecutable.prepare left.base left.done T l input
    let out := BoundaryAssemble.assemble cut.view cut.rows ins pivot y T
    Common (StoredUpdate.start (BoundarySeed.seed out partition) position T)
      (StoredUpdate.start (StoredExecutable.correct right.base right.done T r input ins pivot y) position T) := by
  let cut := StoredExecutable.prepare left.base left.done T l input
  let out := BoundaryAssemble.assemble cut.view cut.rows ins pivot y T
  have sameCut := cut_rows_agree left right same T l r input
  have aligned : out=BoundaryAssemble.assemble (StoredExecutable.prepare right.base right.done T r input).view
      (StoredExecutable.prepare right.base right.done T r input).rows ins pivot y T := by
    change BoundaryAssemble.assemble cut.view cut.rows ins pivot y T=_
    rw [show cut.view=_ from sameCut.1,show cut.rows=_ from sameCut.2]
  have agree := reseed_common out partition (IndexedDrain.drain input right.base.partition).1
    cells shape position T assembled.1 drained drainedRight members assembled.2.1 assembled.2.2
  change Common (StoredUpdate.start (BoundarySeed.seed out partition) position T)
    (StoredUpdate.start (StoredExecutable.correct right.base right.done T r input ins pivot y) position T)
  change Common (StoredUpdate.start (BoundarySeed.seed out partition) position T)
    (StoredUpdate.start (BoundarySeed.seed
      (BoundaryAssemble.assemble (StoredExecutable.prepare right.base right.done T r input).view
        (StoredExecutable.prepare right.base right.done T r input).rows ins pivot y T)
      (IndexedDrain.drain input right.base.partition).1) position T)
  rw [←aligned]
  exact agree

end DynamicLexBFS.PaperWholeSpaceBoundaryAgreement
