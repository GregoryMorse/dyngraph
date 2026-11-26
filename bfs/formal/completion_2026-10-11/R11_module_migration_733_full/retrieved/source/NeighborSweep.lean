module
public import IndexedRefinement

@[expose] public section


/-! A complete pass over computed touched-cell groups. A maintained
counter reserves distinct fresh handles; the invariant proves that each
reserved handle is outside the current live partition. The selected
primitive charge includes counter work but excludes physical allocation,
reclamation and certificate recording. -/
namespace DynamicLexBFS.NeighborSweep
open IndexedRefinement
variable {α : Type} [DecidableEq α]

def Contract (cells : Nat → List α) (groups : List (Nat × List α)) : Prop :=
  ∀ g ∈ groups, g.2.Nodup ∧ g.2 ≠ [] ∧ ∀ v ∈ g.2, v ∈ cells g.1

def loop : List (Nat × List α) → Nat → State α → State α × Nat × Nat
  | [], next, state => (state,next,0)
  | (source,hits) :: gs, next, state =>
    let first := split state source next hits
    let rest := loop gs (next+1) first.1
    (rest.1,rest.2.1,first.2 + rest.2.2 + 3)

def loopCells : List (Nat × List α) → Nat → (Nat → List α) → Nat → List α
  | [], _, cells => cells
  | (source,hits) :: gs, next, cells =>
    loopCells gs (next+1) (IndexedCells.batchMembers cells source next hits)

theorem loop_next (groups : List (Nat × List α)) (next : Nat) (state : State α) :
    (loop groups next state).2.1 = next + groups.length := by
  induction groups generalizing next state with
  | nil => simp [loop]
  | cons g gs ih =>
    rcases g with ⟨source,hits⟩
    simp only [loop, ih, List.length_cons]
    omega

omit [DecidableEq α] in
theorem contract_head_live (state : State α) (cells : Nat → List α) (order : List Nat)
    (groups : List (Nat × List α)) (g : Nat × List α)
    (hr : Valid state cells order) (hc : Contract cells groups) (hg : g ∈ groups) : g.1 ∈ order := by
  apply (hr.live g.1).mp
  intro he
  have hh := hc g hg
  cases hs : g.2 with
  | nil => exact hh.2.1 hs
  | cons v vs =>
    have hm := hh.2.2 v (by simp [hs])
    simp [he] at hm

theorem tail_contract (state : State α) (cells : Nat → List α) (order : List Nat)
    (source next : Nat) (hits : List α) (groups : List (Nat × List α))
    (hr : Valid state cells order) (hc : Contract cells ((source,hits) :: groups))
    (hn : (((source,hits) :: groups).map Prod.fst).Nodup)
    (hb : ∀ c ∈ order, c < next) :
    Contract (IndexedCells.batchMembers cells source next hits) groups := by
  intro g hg
  have hh := hc g (List.mem_cons_of_mem _ hg)
  have hgs : g.1 ≠ source := by
    intro he
    have hm : g.1 ∈ groups.map Prod.fst := List.mem_map.mpr ⟨g,hg,rfl⟩
    exact (List.nodup_cons.mp hn).1 (he ▸ hm)
  have hgn : g.1 ≠ next := by
    have hlt := hb g.1 (contract_head_live state cells order _ g hr hc (by simp [hg]))
    omega
  refine ⟨hh.1, hh.2.1, ?_⟩
  intro v hv
  simpa [IndexedCells.batchMembers, hgs, hgn] using hh.2.2 v hv

omit [DecidableEq α] in
theorem order_bound_after (pre post : List Nat) (source next : Nat) (miss : List α)
    (hb : ∀ c ∈ pre ++ source :: post, c < next) :
    ∀ c ∈ orderSpec pre post source next miss, c < next+1 := by
  intro c hc
  unfold orderSpec at hc
  rcases List.mem_append.mp hc with hc | hc
  · have h := hb c (List.mem_append_left _ hc)
    omega
  · rcases List.mem_cons.mp hc with he | hc
    · omega
    · split at hc
      · have h := hb c (List.mem_append_right _ (List.mem_cons_of_mem _ hc))
        omega
      · have h := hb c (List.mem_append_right _ hc)
        omega

theorem loop_correct_cost (state : State α) (cells : Nat → List α) (order : List Nat)
    (groups : List (Nat × List α)) (next : Nat) (hr : Valid state cells order)
    (hc : Contract cells groups) (hn : (groups.map Prod.fst).Nodup)
    (hp : 0 < next) (hb : ∀ c ∈ order, c < next) :
    (∃ resultOrder, Valid (loop groups next state).1 (loopCells groups next cells) resultOrder ∧
      ∀ c ∈ resultOrder, c < (loop groups next state).2.1) ∧
      (loop groups next state).2.2 ≤
        12 * (groups.map (fun g => g.2.length)).sum + 15 * groups.length := by
  induction groups generalizing state cells order next with
  | nil =>
    refine ⟨⟨order,hr,?_⟩,?_⟩
    · exact hb
    · simp [loop]
  | cons g groups ih =>
    rcases g with ⟨source,hits⟩
    have hsource := contract_head_live state cells order ((source,hits)::groups)
      (source,hits) hr hc (by simp)
    obtain ⟨pre, post, he⟩ := IndexedSplit.member_split source order hsource
    have hf : next ∉ 0 :: order := by
      intro hm
      rcases List.mem_cons.mp hm with he | hm
      · omega
      · have h := hb next hm
        omega
    have hh := hc (source,hits) (by simp)
    have hs := split_correct_cost state cells pre post source next hits
      (he ▸ hr) (he ▸ hf) hh.1 hh.2.2 hh.2.1
    have ht := tail_contract state cells order source next hits groups hr hc hn hb
    have hbound := order_bound_after pre post source next
      (IndexedSplit.removeHits (cells source) hits) (he ▸ hb)
    have hi := ih (split state source next hits).1 (IndexedCells.batchMembers cells source next hits)
      (orderSpec pre post source next (IndexedSplit.removeHits (cells source) hits)) (next+1)
      hs.1 ht (List.nodup_cons.mp hn).2 (by omega) hbound
    constructor
    · simpa only [loop, loopCells] using hi.1
    · simp only [loop, List.map_cons, List.sum_cons, List.length_cons]
      have hcost := hs.2
      have hrest := hi.2
      omega

def refine (state : State α) (neighbors : List α) (next : Nat) : State α × Nat × Nat :=
  let collected := NeighborGroups.collect state.members.owner neighbors
  let grouped := FringeGrouping.groups collected.1
  let result := loop grouped next state
  (result.1,result.2.1,collected.2 + FringeGrouping.groupingCost collected.1 + result.2.2)

omit [DecidableEq α] in
theorem computed_contract (state : State α) (cells : Nat → List α) (order : List Nat)
    (neighbors : List α) (A : α → Bool) (hr : Valid state cells order)
    (ha : ∀ v, v ∈ neighbors ↔ A v = true) (hn : neighbors.Nodup) :
    Contract cells (NeighborGroups.groups state.members.owner neighbors) := by
  intro g hg
  rcases g with ⟨source,hits⟩
  have hh := NeighborGroups.grouped_hit_contract state.members.owner cells neighbors A
    hr.members.1 ha hn source hits hg
  exact ⟨hh.1, NeighborGroups.group_nonempty state.members.owner neighbors source hits hg,
    fun v hv => ((hh.2 v).mp hv).1⟩

theorem refine_preserves_cost (state : State α) (cells : Nat → List α) (order : List Nat)
    (neighbors : List α) (A : α → Bool) (next : Nat) (hr : Valid state cells order)
    (ha : ∀ v, v ∈ neighbors ↔ A v = true) (hn : neighbors.Nodup)
    (hp : 0 < next) (hb : ∀ c ∈ order, c < next) :
    (∃ resultOrder,
      Valid (refine state neighbors next).1
        (loopCells (NeighborGroups.groups state.members.owner neighbors) next cells) resultOrder ∧
      ∀ c ∈ resultOrder, c < (refine state neighbors next).2.1) ∧
      (refine state neighbors next).2.2 ≤ 40 * neighbors.length := by
  have hl := loop_correct_cost state cells order _ next hr
    (computed_contract state cells order neighbors A hr ha hn)
    (NeighborGroups.touched_keys_unique state.members.owner neighbors) hp hb
  refine ⟨?_, ?_⟩
  · simpa only [refine, NeighborGroups.groups, NeighborGroups.labels] using hl.1
  · have hm := NeighborGroups.grouped_mass state.members.owner neighbors
    have hk := FringeGrouping.groups_length_le (NeighborGroups.labels state.members.owner neighbors)
    have hn' := NeighborGroups.labels_length state.members.owner neighbors
    have hg := NeighborGroups.grouping_charge_bound state.members.owner neighbors
    have hloop := hl.2
    rw [hm] at hloop
    change (NeighborGroups.collect state.members.owner neighbors).2 +
      FringeGrouping.groupingCost (NeighborGroups.labels state.members.owner neighbors) +
      (loop (NeighborGroups.groups state.members.owner neighbors) next state).2.2 ≤ _
    change (NeighborGroups.groups state.members.owner neighbors).length ≤ _ at hk
    unfold NeighborGroups.groupingCharge at hg
    omega

end DynamicLexBFS.NeighborSweep
