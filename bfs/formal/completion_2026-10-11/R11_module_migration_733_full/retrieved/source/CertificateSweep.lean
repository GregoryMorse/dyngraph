module
public import CertificatePending

@[expose] public section


/-! The complete neighbor-driven pass records persistent certificate
events and maintains its cell map while refining the indexed partition.
Correctness, storage preservation and charge concern this SAME loop. -/
namespace DynamicLexBFS.CertificateSweep
open History CertificateHeap CertificateContext CertificateMachine CertificatePending
variable {α : Type} [DecidableEq α]

def Matches (cells : Nat → List α) (groups : List (Nat × List α)) (A : α → Bool) : Prop :=
  ∀ g ∈ groups, g.2.Nodup ∧ g.2 ≠ [] ∧ ∀ v, v ∈ g.2 ↔ v ∈ cells g.1 ∧ A v = true

omit [DecidableEq α] in
theorem as_contract (cells : Nat → List α) (groups : List (Nat × List α)) (A : α → Bool)
    (hm : Matches cells groups A) : NeighborSweep.Contract cells groups := by
  intro g hg
  have h := hm g hg
  exact ⟨h.1,h.2.1,fun v hv => ((h.2.2 v).mp hv).1⟩

omit [DecidableEq α] in
theorem keys_bound (state : State α) (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (groups : List (Nat × List α)) (A : α → Bool) (hm : Model state cells order shape)
    (hg : Matches cells groups A) : ∀ c ∈ groups.map Prod.fst, c < state.nextSlot := by
  intro c hc
  obtain ⟨g,hmem,hkey⟩ := List.mem_map.mp hc
  have hl := NeighborSweep.contract_head_live state.partition cells order groups g hm.partition
    (as_contract cells groups A hg) hmem
  simpa only [hkey] using hm.slotBound g.1 (hm.active g.1 hl)

theorem tail_matches (state : State α) (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (source : Nat) (hits : List α) (groups : List (Nat × List α)) (A : α → Bool)
    (hm : Model state cells order shape) (hg : Matches cells ((source,hits) :: groups) A)
    (hk : (((source,hits) :: groups).map Prod.fst).Nodup) :
    Matches (IndexedCells.batchMembers cells source state.nextSlot hits) groups A := by
  have hb := keys_bound state cells order shape ((source,hits) :: groups) A hm hg
  intro g hmem
  have h := hg g (List.mem_cons_of_mem _ hmem)
  have hkey : g.1 ∈ groups.map Prod.fst := List.mem_map.mpr ⟨g,hmem,rfl⟩
  have hgs : g.1 ≠ source := fun he => (List.nodup_cons.mp hk).1 (he ▸ hkey)
  have hgn : g.1 ≠ state.nextSlot := by
    have hlt := hb g.1 (List.mem_cons_of_mem _ hkey)
    omega
  refine ⟨h.1,h.2.1,?_⟩
  intro v
  simpa [IndexedCells.batchMembers,hgs,hgn] using h.2.2 v

def loop : List (Nat × List α) → α → Nat → State α → State α × Nat
  | [], _, _, state => (state,0)
  | (source,hits) :: groups, pivot, time, state =>
    let first := CertificateMachine.split state source hits pivot time
    let rest := loop groups pivot time first.1
    (rest.1,first.2+rest.2)

theorem loop_next (groups : List (Nat × List α)) (pivot : α) (time : Nat) (state : State α) :
    (loop groups pivot time state).1.nextSlot = state.nextSlot+groups.length := by
  induction groups generalizing state with
  | nil => simp [loop]
  | cons g groups ih =>
    rcases g with ⟨source,hits⟩
    simp only [loop,ih,List.length_cons]
    change state.nextSlot+1+groups.length = _
    omega

theorem loop_partition (groups : List (Nat × List α)) (pivot : α) (time : Nat) (state : State α) :
    (loop groups pivot time state).1.partition =
      (NeighborSweep.loop groups state.nextSlot state.partition).1 := by
  induction groups generalizing state with
  | nil => rfl
  | cons g groups ih =>
    rcases g with ⟨source,hits⟩
    simp only [loop,ih,NeighborSweep.loop]
    rfl

/-- Complete grouped recording with no certificate scan or assumed final
history. The pending-cell argument proves each original cell is recorded
once, including empty misses; the maintained map supplies every target. -/
theorem loop_correct_cost (state : State α) (cells : Nat → List α) (order : List Nat)
    (shape : Shape α) (groups : List (Nat × List α)) (pivot : α) (time : Nat) (A : α → Bool)
    (hm : Model state cells order shape) (hg : Matches cells groups A)
    (hk : (groups.map Prod.fst).Nodup) :
    ∃ resultOrder resultShape,
      Model (loop groups pivot time state).1 (NeighborSweep.loopCells groups state.nextSlot cells)
        resultOrder resultShape ∧
      Equiv (interpret (NeighborSweep.loopCells groups state.nextSlot cells) resultShape)
        (pending cells (groups.map Prod.fst) pivot time A shape) ∧
      (loop groups pivot time state).2 ≤
        12 * (groups.map (fun g => g.2.length)).sum + 25 * groups.length := by
  induction groups generalizing state cells order shape with
  | nil =>
    refine ⟨order,shape,hm,?_,by simp [loop]⟩
    simpa only [NeighborSweep.loopCells,List.map_nil,pending_nil] using Equiv.refl (interpret cells shape)
  | cons g groups ih =>
    rcases g with ⟨source,hits⟩
    have hh := hg (source,hits) (by simp)
    have hlive := NeighborSweep.contract_head_live state.partition cells order ((source,hits)::groups)
      (source,hits) hm.partition (as_contract cells _ A hg) (by simp)
    obtain ⟨pre,post,horder⟩ := IndexedSplit.member_split source order hlive
    obtain ⟨target,ctx,hlookup,hshape,hmodel,_,hcost⟩ :=
      CertificateMachine.split_correct_cost state cells pre post source shape hits pivot time A
        (horder ▸ hm) hh.1 hh.2.1 hh.2.2
    have ht := tail_matches state cells order shape source hits groups A hm hg hk
    have hsource : source ∉ groups.map Prod.fst := (List.nodup_cons.mp hk).1
    have hkeys := keys_bound state cells order shape ((source,hits)::groups) A hm hg
    have hfkey : state.nextSlot ∉ groups.map Prod.fst := by
      intro hmem
      have hb := hkeys state.nextSlot (List.mem_cons_of_mem _ hmem)
      omega
    have hfresh : state.nextSlot ∉ slots shape := by
      intro hmem
      have hb := hm.slotBound state.nextSlot hmem
      omega
    have hempty : cells state.nextSlot = [] := by
      by_cases he : cells state.nextSlot = []
      · exact he
      · exact False.elim (hfresh (hm.active state.nextSlot ((hm.partition.live state.nextSlot).mp he)))
    have hstep := one_hit cells ctx target source state.nextSlot state.certificate.next pivot time hits A
      (groups.map Prod.fst) (hshape ▸ hm.slotsUnique) (hshape ▸ hfresh) hsource hfkey hempty
      (IndexedCells.cells_nodup state.partition.members cells hm.partition.members source) hh.1 hh.2.1 hh.2.2
    rw [← hshape] at hstep
    obtain ⟨outOrder,outShape,hvalid,hhistory,hrest⟩ := ih
      (CertificateMachine.split state source hits pivot time).1
      (IndexedCells.batchMembers cells source state.nextSlot hits)
      (IndexedRefinement.orderSpec pre post source state.nextSlot (IndexedSplit.removeHits (cells source) hits))
      _ hmodel ht (List.nodup_cons.mp hk).2
    refine ⟨outOrder,outShape,hvalid,hhistory.trans hstep,?_⟩
    simp only [loop,List.map_cons,List.sum_cons,List.length_cons]
    omega

def refine (state : State α) (neighbors : List α) (pivot : α) (time : Nat) : State α × Nat :=
  let collected := NeighborGroups.collect state.partition.members.owner neighbors
  let grouped := FringeGrouping.groups collected.1
  let result := loop grouped pivot time state
  (result.1,collected.2+FringeGrouping.groupingCost collected.1+result.2)

omit [DecidableEq α] in
theorem computed_matches (state : State α) (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (neighbors : List α) (A : α → Bool) (hm : Model state cells order shape)
    (ha : ∀ v, v ∈ neighbors ↔ A v = true) (hn : neighbors.Nodup) :
    Matches cells (NeighborGroups.groups state.partition.members.owner neighbors) A := by
  intro g hg
  rcases g with ⟨source,hits⟩
  have h := NeighborGroups.grouped_hit_contract state.partition.members.owner cells neighbors A
    hm.partition.members.1 ha hn source hits hg
  exact ⟨h.1,NeighborGroups.group_nonempty state.partition.members.owner neighbors source hits hg,h.2⟩

theorem refine_partition (state : State α) (neighbors : List α) (pivot : α) (time : Nat) :
    (refine state neighbors pivot time).1.partition =
      (NeighborSweep.refine state.partition neighbors state.nextSlot).1 := by
  exact loop_partition _ pivot time state

/-- The actual adjacency list determines the recorded events. This SAME
program preserves its indexed partition, persistent history and map and
has selected charge <=50d. No supplied hit groups or new history remain. -/
theorem refine_correct_cost (state : State α) (cells : Nat → List α) (order : List Nat)
    (shape : Shape α) (neighbors : List α) (pivot : α) (time : Nat) (A : α → Bool)
    (hm : Model state cells order shape) (ha : ∀ v, v ∈ neighbors ↔ A v = true) (hn : neighbors.Nodup) :
    ∃ resultOrder resultShape,
      Model (refine state neighbors pivot time).1
        (NeighborSweep.loopCells (NeighborGroups.groups state.partition.members.owner neighbors) state.nextSlot cells)
        resultOrder resultShape ∧
      Equiv (interpret
        (NeighborSweep.loopCells (NeighborGroups.groups state.partition.members.owner neighbors) state.nextSlot cells)
        resultShape) (History.refine pivot time A (interpret cells shape)) ∧
      (refine state neighbors pivot time).2 ≤ 50 * neighbors.length := by
  have hg := computed_matches state cells order shape neighbors A hm ha hn
  obtain ⟨outOrder,outShape,hvalid,hhistory,hcost⟩ := loop_correct_cost state cells order shape
    (NeighborGroups.groups state.partition.members.owner neighbors) pivot time A hm hg
    (NeighborGroups.touched_keys_unique state.partition.members.owner neighbors)
  rw [computed_pending state.partition.members.owner cells neighbors pivot time A shape hm.partition.members.1 ha] at hhistory
  refine ⟨outOrder,outShape,hvalid,hhistory,?_⟩
  have hmass := NeighborGroups.grouped_mass state.partition.members.owner neighbors
  have hcount := FringeGrouping.groups_length_le (NeighborGroups.labels state.partition.members.owner neighbors)
  have hlength := NeighborGroups.labels_length state.partition.members.owner neighbors
  have hgroup := NeighborGroups.grouping_charge_bound state.partition.members.owner neighbors
  rw [hmass] at hcost
  change (NeighborGroups.groups state.partition.members.owner neighbors).length ≤ _ at hcount
  unfold NeighborGroups.groupingCharge at hgroup
  change (NeighborGroups.collect state.partition.members.owner neighbors).2 +
    FringeGrouping.groupingCost (NeighborGroups.labels state.partition.members.owner neighbors) +
    (loop (NeighborGroups.groups state.partition.members.owner neighbors) pivot time state).2 ≤ _
  omega

end DynamicLexBFS.CertificateSweep
