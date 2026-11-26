module
public import BoundaryAssemble

@[expose] public section

/-! Build the corrected joint partition/certificate state in the supplied
drained linked stores. Named seeding consumes the actual assembled rows. -/
namespace DynamicLexBFS.BoundarySeed
open History CertificateHeap
variable {α : Type} [DecidableEq α]

def seed (out : BoundaryLocal.Output α) (partition : IndexedRefinement.State α) : CutPartition.Output α :=
  let built := NamedSeed.append out.rows partition
  ⟨CollapseView.join out.state built.1,out.state.stores.done,out.charge+built.2+4⟩

theorem seed_correct_cost (out : BoundaryLocal.Output α) (partition : IndexedRefinement.State α)
    (cells : Nat → List α) (shape : Shape α) (hm : CollapseView.Model out.state cells shape)
    (hp : IndexedRefinement.Valid partition (fun _ => []) [])
    (hr : out.rows = CutContext.liveCells cells shape)
    (hz : ∀ c ∈ out.rows.map Prod.fst, 0 < c) :
    CertificateMachine.Model (seed out partition).state cells (out.rows.map Prod.fst) shape ∧
    CertificateLeafMap.Rep (seed out partition).done shape ∧
    (out.rows.map Prod.fst).map cells = fringe (interpret cells shape) ∧
    (seed out partition).charge ≤ out.charge+13*(fringe (interpret cells shape)).flatten.length+4 := by
  have hk : (out.rows.map Prod.fst).Nodup := by
    rw [hr]
    exact (CutContext.live_keys_sublist cells shape).nodup hm.slotsUnique
  have hn : (out.rows.map Prod.snd).flatten.Nodup := by
    rw [hr,CutContext.live_cells_fringe]
    exact (HistoryLinear.fringe_sublist (interpret cells shape)).nodup hm.verticesUnique
  have hne : ∀ row ∈ out.rows, row.2 ≠ [] := by
    intro row hrow
    rw [hr] at hrow
    exact (CutContext.live_cell_contents cells shape row hrow).2
  have h := NamedSeedContents.seed_correct_cost out.rows partition hp hk hz hn hne
  have hc : CutSeeding.contents out.rows = cells := by
    rw [hr]
    exact CutSeeding.live_contents cells shape hm.active
  rw [hc] at h
  have joined := CollapseView.join_model out.state (NamedSeed.append out.rows partition).1 cells
    (out.rows.map Prod.fst) shape hm h.1
  refine ⟨joined.1,joined.2,?_,?_⟩
  · rw [h.2.1,hr,CutContext.live_cells_fringe]
  · have hcost := h.2.2
    have hmass : (out.rows.map Prod.snd).flatten.length = (fringe (interpret cells shape)).flatten.length := by
      rw [hr,CutContext.live_cells_fringe]
    rw [hmass] at hcost
    simp only [seed]
    omega

def rebuild (state : CollapseView.State α) (partition : IndexedRefinement.State α)
    (rows : List (Nat × List α)) (ins : Bool) (pivot y : α) (time : Nat) : CutPartition.Output α :=
  seed (BoundaryAssemble.assemble state rows ins pivot y time) partition

theorem rebuild_correct_cost (state : CollapseView.State α) (partition : IndexedRefinement.State α)
    (cells : Nat → List α) (shape : Shape α) (ins : Bool) (pivot y : α) (time : Nat) (A : α → Bool)
    (hm : CollapseView.Model state cells shape) (hp : IndexedRefinement.Valid partition (fun _ => []) [])
    (hc : BoundaryClassified.Classified pivot time A (interpret cells shape))
    (hy : y ∈ (fringe (interpret cells shape)).flatten) (ha : A y = !ins)
    (hz : ∀ c ∈ (CutContext.liveCells cells shape).map Prod.fst, 0 < c) :
    let out := rebuild state partition (CutContext.liveCells cells shape) ins pivot y time
    (∃ newCells newShape order, CertificateMachine.Model out.state newCells order newShape ∧
      CertificateLeafMap.Rep out.done newShape ∧
      interpret newCells newShape = Dynamic.amend ins pivot y time (interpret cells shape) ∧
      order.map newCells = fringe (interpret newCells newShape)) ∧
    out.charge ≤ 34*(fringe (interpret cells shape)).flatten.length+84 := by
  obtain ⟨newCells,newShape,h⟩ := BoundaryAssemble.assemble_correct_cost state cells shape ins pivot y time A hm hc hy ha hz
  have hs := seed_correct_cost _ partition newCells newShape h.model hp h.rows h.positive
  have hmass := h.members.length_eq
  rw [h.rows,CutContext.live_cells_fringe] at hmass
  refine ⟨⟨newCells,newShape,_,hs.1,hs.2.1,h.history,hs.2.2.1⟩,?_⟩
  have hcharge := h.charge
  have hseed := hs.2.2.2
  change (seed (BoundaryAssemble.assemble state (CutContext.liveCells cells shape) ins pivot y time) partition).charge ≤ _
  omega

theorem recorded_rebuild_correct_cost (state : CollapseView.State α) (partition : IndexedRefinement.State α)
    (cells : Nat → List α) (shape : Shape α) (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre suffix : List α) (stored : Tree α) (hm : CollapseView.Model state cells shape)
    (hp : IndexedRefinement.Valid partition (fun _ => []) [])
    (hold : Equiv stored (run E 1 (pre ++ pivot :: suffix) (Size.initial r V)))
    (hcut : interpret cells shape = cut (pre.length+1) stored)
    (hy : y ∈ (fringe (cut (pre.length+1) stored)).flatten) (ha : E pivot y = !ins)
    (hz : ∀ c ∈ (CutContext.liveCells cells shape).map Prod.fst, 0 < c) :
    let out := rebuild state partition (CutContext.liveCells cells shape) ins pivot y (pre.length+1)
    (∃ newCells newShape order, CertificateMachine.Model out.state newCells order newShape ∧
      CertificateLeafMap.Rep out.done newShape ∧
      interpret newCells newShape = Dynamic.amend ins pivot y (pre.length+1) (cut (pre.length+1) stored) ∧
      order.map newCells = fringe (interpret newCells newShape)) ∧
    out.charge ≤ 34*(fringe (cut (pre.length+1) stored)).flatten.length+84 := by
  have hc : BoundaryClassified.Classified pivot (pre.length+1) (E pivot) (interpret cells shape) := by
    rw [hcut]
    exact BoundaryClassified.recorded_cut_classified E r pivot V pre suffix stored hold
  simpa only [hcut] using rebuild_correct_cost state partition cells shape ins pivot y (pre.length+1) (E pivot)
    hm hp hc (by simpa only [hcut] using hy) ha hz

end DynamicLexBFS.BoundarySeed
