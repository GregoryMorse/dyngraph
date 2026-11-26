module
public import CutSeeding

@[expose] public section

/-! Rebuild the joint certificate and indexed live partition from computed
cut groups. All node clearing and member-list insertion is performed by the
procedure; the output representation is established by its correctness proof. -/
namespace DynamicLexBFS.CutPartition
open History CertificateHeap CertificateContext
variable {α : Type} [DecidableEq α]

def members : List (Nat × List α) → List (List α) × Nat
  | [] => ([],0)
  | (_,C) :: rest =>
    let out := members rest
    (C :: out.1,out.2+3)

omit [DecidableEq α] in
theorem members_values (groups : List (Nat × List α)) : (members groups).1 = groups.map Prod.snd := by
  induction groups with
  | nil => rfl
  | cons _ _ ih => simp only [members,List.map_cons,ih]

omit [DecidableEq α] in
theorem members_charge (groups : List (Nat × List α)) : (members groups).2 = 3 * groups.length := by
  induction groups with
  | nil => rfl
  | cons _ _ ih => simp only [members,List.length_cons,ih]; omega

structure Output (α : Type) where
  state : CertificateMachine.State α
  done : CertificateLeafMap.Map α
  charge : Nat

def rebuild (state : CollapseView.State α) (groups : List (Nat × List α)) : Output α :=
  let cleared := CutLoop.execute groups state
  let held := members groups
  let seeded := IndexedSeed.appendGroups held.1 state.nextSlot IndexedSeed.empty
  ⟨CollapseView.join cleared.1 seeded.1,cleared.1.stores.done,cleared.2+held.2+seeded.2.2+4⟩

theorem rebuild_correct_cost (state : CollapseView.State α) (cells : Nat → List α)
    (shape : Shape α) (T : Nat) (hm : CollapseView.Model state cells shape)
    (hs : RecordedSupport.Supported (interpret cells shape)) :
    let groups := StoredCut.cutCells cells T shape
    let out := rebuild state groups
    (∃ newCells newShape order, CertificateMachine.Model out.state newCells order newShape ∧
      CertificateLeafMap.Rep out.done newShape ∧
      interpret newCells newShape = cut T (interpret cells shape) ∧
      order.map newCells = groups.map Prod.snd) ∧
    out.charge ≤ 4 * StoredCutForest.nodeMass (StoredCutForest.roots cells T shape) +
      19 * groups.length + 7 * (groups.map Prod.snd).flatten.length + 4 := by
  let groups := StoredCut.cutCells cells T shape
  let Q := groups.map Prod.snd
  obtain ⟨newCells,newShape,h⟩ := CutRebuild.execute_correct state cells .hole shape T hm hs
  have hmap : (CutContext.liveCells newCells newShape).map Prod.snd = Q := by
    rw [h.live,CutContext.assign_values]
  have hn : Q.flatten.Nodup := by
    rw [← hmap,CutContext.live_cells_fringe]
    exact (HistoryLinear.fringe_sublist (interpret newCells newShape)).nodup h.model.verticesUnique
  have hne : ∀ C ∈ Q, C ≠ [] := by
    intro C hc
    rw [← hmap] at hc
    obtain ⟨row,hr,he⟩ := List.mem_map.mp hc
    rw [← he]
    exact (CutContext.live_cell_contents newCells newShape row hr).2
  have hc := CutSeeding.view_seeded _ newCells newShape Q state.nextSlot h.model h.live
  have seed := IndexedSeed.append_groups_correct_cost IndexedSeed.empty (fun _ => []) [] Q state.nextSlot
    IndexedSeed.empty_valid hn (by intro v _; rfl) hne hm.positive (by simp)
  obtain ⟨order,hp,hq,_⟩ := seed.1
  rw [hc] at hp hq
  have joined := CollapseView.join_model _ _ newCells order newShape h.model hp
  refine ⟨⟨newCells,newShape,order,?_,?_,h.history,?_⟩,?_⟩
  · simpa only [rebuild,members_values] using joined.1
  · exact joined.2
  · simpa only [List.map_nil,List.nil_append] using hq
  · change (rebuild state groups).charge ≤ _
    simp only [rebuild,members_values,members_charge]
    change (CutLoop.execute groups state).2 + 3 * groups.length +
      (IndexedSeed.appendGroups Q state.nextSlot IndexedSeed.empty).2.2 + 4 ≤
        4 * StoredCutForest.nodeMass (StoredCutForest.roots cells T shape) +
        19 * groups.length + 7 * Q.flatten.length + 4
    rw [seed.2]
    have hcut := h.charge
    change (CutLoop.execute groups state).2 ≤
      4 * StoredCutForest.nodeMass (StoredCutForest.roots cells T shape) + 8 * groups.length at hcut
    have hlen : Q.length = groups.length := by simp only [Q,List.length_map]
    omega

theorem rebuild_linear (state : CollapseView.State α) (cells : Nat → List α)
    (shape : Shape α) (T born : Nat) (hm : CollapseView.Model state cells shape)
    (hs : RecordedSupport.Supported (interpret cells shape))
    (ht : Fringe.Chronological born (interpret cells shape)) :
    let groups := StoredCut.cutCells cells T shape
    let out := rebuild state groups
    (∃ newCells newShape order, CertificateMachine.Model out.state newCells order newShape ∧
      CertificateLeafMap.Rep out.done newShape ∧
      interpret newCells newShape = cut T (interpret cells shape) ∧
      order.map newCells = groups.map Prod.snd) ∧
    out.charge ≤ 30 * (groups.map Prod.snd).flatten.length +
      8 * EventCharge.laterEvents T (interpret cells shape) + 4 := by
  have h := rebuild_correct_cost state cells shape T hm hs
  refine ⟨h.1,?_⟩
  obtain ⟨newCells,newShape,order,hmodel,_,_,hgroups⟩ := h.1
  have hne : ∀ C ∈ (StoredCut.cutCells cells T shape).map Prod.snd, C ≠ [] := by
    intro C hc
    rw [← hgroups] at hc
    obtain ⟨c,hc,he⟩ := List.mem_map.mp hc
    rw [← he]
    exact (hmodel.partition.live c).mpr hc
  have hcount := IndexedSeed.group_count_le_mass _ hne
  simp only [List.length_map] at hcount
  have hmass := StoredCutForest.roots_mass cells T born shape ht
  have hlen := congrArg List.length (StoredCutForest.roots_cells cells T shape)
  simp only [List.length_map] at hlen
  rw [hlen] at hmass
  have hcost := h.2
  omega

end DynamicLexBFS.CutPartition
