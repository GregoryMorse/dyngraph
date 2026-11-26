module
public import CutCollect

@[expose] public section

/-! Restore the cut partition in the existing linked stores. Actual front
removals provide the empty seeding state; no new member/outer map replaces
the old one. Certificate and leaf-index clearing is the proved cut loop. -/
namespace DynamicLexBFS.CutReuse
open History CertificateHeap
variable {α : Type} [DecidableEq α]

def rebuild (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (input : List α) (groups : List (Nat × List α)) : CutPartition.Output α :=
  let drained := IndexedDrain.drain input state.partition
  let cleared := CutCollect.execute groups (CollapseView.ofMachine state done)
  let seeded := NamedSeed.append cleared.rows drained.1
  ⟨CollapseView.join cleared.state seeded.1,cleared.state.stores.done,
    drained.2+cleared.charge+seeded.2+4⟩

theorem stored_projection (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (input : List α) (groups : List (Nat × List α)) :
    let reused := rebuild state done input groups
    let fresh := CutPartition.rebuild (CollapseView.ofMachine state done) groups
    reused.state.certificate = fresh.state.certificate ∧
      reused.state.cellNode = fresh.state.cellNode ∧ reused.state.nextSlot = fresh.state.nextSlot ∧
      reused.done = fresh.done := by
  simp [rebuild,CutPartition.rebuild,CollapseView.join,CutCollect.state_eq]

theorem rebuild_correct_cost (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α) (T : Nat) (suffix input : List α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hs : RecordedSupport.Supported (interpret cells shape))
    (hi : input = suffix ++ (fringe (interpret cells shape)).flatten) :
    let groups := StoredCut.cutCells cells T shape
    let out := rebuild state done input groups
    (∃ newCells newShape newOrder, CertificateMachine.Model out.state newCells newOrder newShape ∧
      CertificateLeafMap.Rep out.done newShape ∧
      interpret newCells newShape = cut T (interpret cells shape) ∧
      newOrder.map newCells = groups.map Prod.snd) ∧
    out.charge ≤ 18 * input.length + 4 * StoredCutForest.nodeMass (StoredCutForest.roots cells T shape) +
      19 * groups.length + 7 * (groups.map Prod.snd).flatten.length + 6 := by
  let groups := StoredCut.cutCells cells T shape
  let Q := groups.map Prod.snd
  let view := CollapseView.ofMachine state done
  let drained := IndexedDrain.drain input state.partition
  let collected := CutCollect.execute groups view
  have hview := CollapseView.of_machine_model state done cells order shape hm hd
  have hdrain := IndexedDrainBound.drain_input state cells order shape suffix input hm hi
  obtain ⟨newCells,newShape,h⟩ := CutRebuild.execute_correct view cells .hole shape T hview hs
  have hrows : collected.rows = CutContext.liveCells newCells newShape := by
    change (CutCollect.execute groups view).rows = _
    rw [CutCollect.rows_eq,h.live]
  have hvalues : collected.rows.map Prod.snd = Q := CutCollect.rows_values groups view
  have hkeys : (collected.rows.map Prod.fst).Nodup := by
    rw [hrows]
    exact (CutContext.live_keys_sublist newCells newShape).nodup h.model.slotsUnique
  have hfresh : ∀ c ∈ collected.rows.map Prod.fst, c ∉ 0 :: ([] : List Nat) := by
    intro c hc hb
    have hp := CutCollect.rows_positive groups view hm.positive c hc
    have he : c = 0 := List.mem_singleton.mp hb
    omega
  have hmap : (CutContext.liveCells newCells newShape).map Prod.snd = Q := by
    rw [h.live,CutContext.assign_values]
  have hn : (collected.rows.map Prod.snd).flatten.Nodup := by
    rw [hvalues,← hmap,CutContext.live_cells_fringe]
    exact (HistoryLinear.fringe_sublist (interpret newCells newShape)).nodup h.model.verticesUnique
  have hne : ∀ row ∈ collected.rows, row.2 ≠ [] := by
    intro row hr
    rw [hrows] at hr
    exact (CutContext.live_cell_contents newCells newShape row hr).2
  have hc : NamedSeed.rowCells collected.rows (fun _ => []) = newCells := by
    rw [NamedSeedContents.row_cells_empty collected.rows hkeys,hrows]
    exact CutSeeding.live_contents newCells newShape h.model.active
  have seed := NamedSeed.append_correct_cost collected.rows drained.1 (fun _ => []) []
    hdrain.1 hkeys hfresh hn (fun v _ => IndexedDrainBound.empty_owner drained.1 hdrain.1 v) hne
  have hp := seed.1
  have hq := seed.2.1
  rw [hc] at hp hq
  have hmodel : CollapseView.Model collected.state newCells newShape := by
    rw [show collected.state = (CutLoop.execute groups view).1 from CutCollect.state_eq groups view]
    exact h.model
  have joined := CollapseView.join_model _ _ newCells (collected.rows.map Prod.fst) newShape hmodel hp
  refine ⟨⟨newCells,newShape,collected.rows.map Prod.fst,?_,?_,h.history,?_⟩,?_⟩
  · simpa only [rebuild] using joined.1
  · exact joined.2
  · simpa only [List.map_nil,List.nil_append,hvalues] using hq
  · change (rebuild state done input groups).charge ≤ _
    simp only [rebuild]
    change drained.2 + collected.charge + (NamedSeed.append collected.rows drained.1).2 + 4 ≤
        18 * input.length + 4 * StoredCutForest.nodeMass (StoredCutForest.roots cells T shape) +
        19 * groups.length + 7 * Q.flatten.length + 6
    have hcharge : collected.charge = (CutLoop.execute groups view).2 + 5 * groups.length :=
      CutCollect.charge_eq groups view
    have hlen : collected.rows.length = groups.length := CutCollect.rows_length groups view
    rw [seed.2.2,hvalues,hcharge,hlen]
    have hcut := h.charge
    change (CutLoop.execute groups view).2 ≤
      4 * StoredCutForest.nodeMass (StoredCutForest.roots cells T shape) + 8 * groups.length at hcut
    have hd := hdrain.2
    change drained.2 ≤ 18 * input.length + 2 at hd
    omega

theorem rebuild_linear (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α) (T born : Nat) (suffix input : List α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hs : RecordedSupport.Supported (interpret cells shape))
    (ht : Fringe.Chronological born (interpret cells shape))
    (hi : input = suffix ++ (fringe (interpret cells shape)).flatten) :
    let groups := StoredCut.cutCells cells T shape
    let out := rebuild state done input groups
    (∃ newCells newShape newOrder, CertificateMachine.Model out.state newCells newOrder newShape ∧
      CertificateLeafMap.Rep out.done newShape ∧
      interpret newCells newShape = cut T (interpret cells shape) ∧
      newOrder.map newCells = groups.map Prod.snd) ∧
    out.charge ≤ 18 * input.length + 30 * (groups.map Prod.snd).flatten.length +
      8 * EventCharge.laterEvents T (interpret cells shape) + 6 := by
  have h := rebuild_correct_cost state done cells order shape T suffix input hm hd hs hi
  refine ⟨h.1,?_⟩
  have hne : ∀ C ∈ (StoredCut.cutCells cells T shape).map Prod.snd, C ≠ [] := by
    rw [StoredCut.cutCells_fringe]
    exact Completion.fringe_cells_nonempty _
  have hcount := IndexedSeed.group_count_le_mass _ hne
  simp only [List.length_map] at hcount
  have hmass := StoredCutForest.roots_mass cells T born shape ht
  have hlen := congrArg List.length (StoredCutForest.roots_cells cells T shape)
  simp only [List.length_map] at hlen
  rw [hlen] at hmass
  have hcost := h.2
  omega

end DynamicLexBFS.CutReuse
