module
public import NeighborSweep

@[expose] public section


/-! Ordered semantics for the computed neighbor pass. Lookup/expanded
are ghost specifications. The executable procedure remains NeighborSweep
with indexed mutations; no specification scan is charged as constant. -/
namespace DynamicLexBFS.NeighborOrder
open IndexedRefinement NeighborSweep
variable {α : Type} [DecidableEq α]

def lookup : List (Nat × List α) → Nat → Option (List α)
  | [], _ => none
  | (source,hits) :: gs, c => if c = source then some hits else lookup gs c

def cellImage (groups : List (Nat × List α)) (cells : Nat → List α) (c : Nat) : List (List α) :=
  match lookup groups c with
  | none => [cells c]
  | some hits => Partition.nonempty hits ++ Partition.nonempty (IndexedSplit.removeHits (cells c) hits)

def expanded (groups : List (Nat × List α)) (cells : Nat → List α) (order : List Nat) :=
  order.flatMap (cellImage groups cells)

omit [DecidableEq α] in
theorem lookup_none (groups : List (Nat × List α)) (c : Nat) :
    lookup groups c = none ↔ c ∉ groups.map Prod.fst := by
  induction groups with
  | nil => simp [lookup]
  | cons g gs ih =>
    rcases g with ⟨source,hits⟩
    by_cases hc : c = source <;> simp [lookup, hc, ih]

omit [DecidableEq α] in
theorem lookup_member (groups : List (Nat × List α)) (c : Nat) (hits : List α)
    (hl : lookup groups c = some hits) : (c,hits) ∈ groups := by
  induction groups with
  | nil => simp [lookup] at hl
  | cons g gs ih =>
    rcases g with ⟨source,hs⟩
    by_cases hc : c = source
    · have he : hs = hits := by simpa [lookup, hc] using hl
      simp [hc,he]
    · exact List.mem_cons_of_mem _ (ih (by simpa [lookup,hc] using hl))

theorem expanded_nil (cells : Nat → List α) (order : List Nat) :
    expanded [] cells order = order.map cells := by
  induction order with
  | nil => rfl
  | cons c cs ih => simpa [expanded, cellImage, lookup] using congrArg (List.cons (cells c)) ih

theorem expanded_split (cells : Nat → List α) (pre post : List Nat) (source fresh : Nat)
    (hits : List α) (groups : List (Nat × List α))
    (hn : (pre ++ source :: post).Nodup) (hf : fresh ∉ pre ++ source :: post)
    (he : cells fresh = []) (hh : hits ≠ [])
    (hgs : source ∉ groups.map Prod.fst) (hgf : fresh ∉ groups.map Prod.fst) :
    expanded groups (IndexedCells.batchMembers cells source fresh hits)
      (orderSpec pre post source fresh (IndexedSplit.removeHits (cells source) hits)) =
      expanded ((source,hits)::groups) cells (pre ++ source :: post) := by
  have hfs : fresh ≠ source := fun h => hf (by simp [h])
  have hsp : source ∉ pre := by
    intro h
    exact (List.nodup_append.mp hn).2.2 source h source (by simp) rfl
  have hsq : source ∉ post := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  have hfp : fresh ∉ pre := fun hm => hf (List.mem_append_left _ hm)
  have hfq : fresh ∉ post := fun hm => hf (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
  have frame : ∀ xs : List Nat, source ∉ xs → fresh ∉ xs →
      expanded groups (IndexedCells.batchMembers cells source fresh hits) xs =
        expanded ((source,hits)::groups) cells xs := by
    intro xs hs ht
    have hm : xs.map (cellImage groups (IndexedCells.batchMembers cells source fresh hits)) =
        xs.map (cellImage ((source,hits)::groups) cells) := by
      apply List.map_congr_left
      intro c hc
      have hcs : c ≠ source := fun he => hs (he ▸ hc)
      have hcf : c ≠ fresh := fun he => ht (he ▸ hc)
      simp [cellImage, lookup, IndexedCells.batchMembers, hcs, hcf]
    simpa only [expanded, List.flatMap_def] using congrArg List.flatten hm
  have hp := frame pre hsp hfp
  have hq := frame post hsq hfq
  unfold expanded at hp hq
  have hlgs := (lookup_none groups source).mpr hgs
  have hlgf := (lookup_none groups fresh).mpr hgf
  have hsimage : cellImage groups (IndexedCells.batchMembers cells source fresh hits) source =
      [IndexedSplit.removeHits (cells source) hits] := by
    simp [cellImage, hlgs, IndexedCells.batchMembers]
  have hfimage : cellImage groups (IndexedCells.batchMembers cells source fresh hits) fresh = [hits] := by
    simp [cellImage, hlgf, IndexedCells.batchMembers, hfs, he]
  have hhimage : cellImage ((source,hits)::groups) cells source =
      Partition.nonempty hits ++ Partition.nonempty (IndexedSplit.removeHits (cells source) hits) := by
    simp [cellImage, lookup]
  by_cases hempty : IndexedSplit.removeHits (cells source) hits = [] <;>
    simp only [orderSpec, hempty, ite_true, ite_false, expanded, List.flatMap_append,
      List.flatMap_cons, hp, hq, hsimage, hfimage, hhimage] <;>
    simp [Partition.nonempty, hh, hempty]

theorem loop_order_correct (state : State α) (cells : Nat → List α) (order : List Nat)
    (groups : List (Nat × List α)) (next : Nat) (hr : Valid state cells order)
    (hc : Contract cells groups) (hn : (groups.map Prod.fst).Nodup)
    (hp : 0 < next) (hb : ∀ c ∈ order, c < next) :
    ∃ resultOrder, Valid (loop groups next state).1 (loopCells groups next cells) resultOrder ∧
      resultOrder.map (loopCells groups next cells) = expanded groups cells order ∧
      ∀ c ∈ resultOrder, c < (loop groups next state).2.1 := by
  induction groups generalizing state cells order next with
  | nil => exact ⟨order,hr,(expanded_nil cells order).symm,hb⟩
  | cons g groups ih =>
    rcases g with ⟨source,hits⟩
    have hsource := contract_head_live state cells order ((source,hits)::groups)
      (source,hits) hr hc (by simp)
    obtain ⟨pre, post, he⟩ := IndexedSplit.member_split source order hsource
    have hf : next ∉ 0 :: order := by
      intro hm
      rcases List.mem_cons.mp hm with he | hm
      · omega
      · have h := hb next hm; omega
    have hh := hc (source,hits) (by simp)
    have hs := split_correct_cost state cells pre post source next hits
      (he ▸ hr) (he ▸ hf) hh.1 hh.2.2 hh.2.1
    have ht := tail_contract state cells order source next hits groups hr hc hn hb
    have hbound := order_bound_after pre post source next
      (IndexedSplit.removeHits (cells source) hits) (he ▸ hb)
    obtain ⟨out,hvalid,himage,hout⟩ := ih (split state source next hits).1
      (IndexedCells.batchMembers cells source next hits)
      (orderSpec pre post source next (IndexedSplit.removeHits (cells source) hits)) (next+1)
      hs.1 ht (List.nodup_cons.mp hn).2 (by omega) hbound
    have hnext : next ∉ order := fun hm => hf (List.mem_cons_of_mem _ hm)
    have hempty : cells next = [] := by
      by_cases hh : cells next = []
      · exact hh
      · exact False.elim (hnext ((hr.live next).mp hh))
    have hng : next ∉ groups.map Prod.fst := by
      intro hm
      obtain ⟨g,hg,hge⟩ := List.mem_map.mp hm
      have h := hb g.1 (contract_head_live state cells order ((source,hits)::groups) g hr hc (by simp [hg]))
      omega
    have heq := expanded_split cells pre post source next hits groups
      (he ▸ (List.nodup_cons.mp hr.outer.1).2) (he ▸ hnext) hempty hh.2.1
      (List.nodup_cons.mp hn).1 hng
    refine ⟨out,hvalid,?_,hout⟩
    change out.map (loopCells groups (next+1) (IndexedCells.batchMembers cells source next hits)) = _
    rw [himage, heq, ← he]

theorem computed_cell_image (owner : α → Option Nat) (cells : Nat → List α)
    (neighbors : List α) (A : α → Bool) (c : Nat) (hr : IndexedOwners.Rep owner cells)
    (ha : ∀ v, v ∈ neighbors ↔ A v = true) (hn : neighbors.Nodup)
    (hc : (cells c).Nodup) (hne : cells c ≠ []) :
    IndexedSplit.Cellwise (cellImage (NeighborGroups.groups owner neighbors) cells c)
      (Partition.splitCell A (cells c)) := by
  cases he : lookup (NeighborGroups.groups owner neighbors) c with
  | none =>
    have hkey := (lookup_none (NeighborGroups.groups owner neighbors) c).mp he
    have hfalse : ∀ v ∈ cells c, A v = false := by
      intro v hv
      apply Bool.eq_false_iff.mpr
      intro hA
      have hm := (NeighborGroups.members_exact owner cells neighbors A hr ha c v).mpr ⟨hv,hA⟩
      obtain ⟨z,hz,_⟩ := List.mem_map.mp hm
      have hzf := List.mem_filter.mp hz
      have hzc : z.2 = c := by simpa using hzf.2
      exact hkey ((FringeGrouping.groups_key_membership (NeighborGroups.labels owner neighbors) c).mpr
        (List.mem_map.mpr ⟨z,hzf.1,hzc⟩))
    have hhit : (cells c).filter A = [] := List.filter_eq_nil_iff.mpr
      (fun v hv => Bool.eq_false_iff.mp (hfalse v hv))
    have hmiss : (cells c).filter (fun v => !A v) = cells c := by
      apply List.filter_eq_self.mpr
      intro v hv
      simp [hfalse v hv]
    simpa [cellImage, he, Partition.splitCell, hhit, hmiss, Partition.nonempty, hne] using
      cellwise_refl [cells c]
  | some hits =>
    have hg := lookup_member (NeighborGroups.groups owner neighbors) c hits he
    have hh := NeighborGroups.grouped_hit_contract owner cells neighbors A hr ha hn c hits hg
    have hp : hits.Perm ((cells c).filter A) := by
      apply (List.perm_ext_iff_of_nodup hh.1 (hc.filter A)).mpr
      intro v
      simpa only [List.mem_filter] using hh.2 v
    have hrem : IndexedSplit.removeHits (cells c) hits = (cells c).filter (fun v => !A v) := by
      rw [IndexedSplit.remove_hits_filter _ _ hc]
      apply List.filter_congr
      intro v hv
      have hA : hits.contains v = A v := by
        cases hAv : A v with
        | false =>
          apply Bool.eq_false_iff.mpr
          intro hhit
          exact Bool.noConfusion (hAv.symm.trans ((hh.2 v).mp (List.contains_iff_mem.mp hhit)).2)
        | true => exact List.contains_iff_mem.mpr ((hh.2 v).mpr ⟨hv,hAv⟩)
      rw [hA]
    simpa only [cellImage, he, hrem] using IndexedSplit.partition_output (cells c) hits A hp

theorem expanded_cellwise (groups : List (Nat × List α)) (cells : Nat → List α)
    (order : List Nat) (A : α → Bool)
    (hh : ∀ c ∈ order, IndexedSplit.Cellwise (cellImage groups cells c) (Partition.splitCell A (cells c))) :
    IndexedSplit.Cellwise (expanded groups cells order) (Partition.refine A (order.map cells)) := by
  induction order with
  | nil => exact .nil
  | cons c cs ih =>
    exact IndexedSplit.cellwise_append (hh c (by simp))
      (ih (fun d hd => hh d (List.mem_cons_of_mem _ hd)))

/-- The same neighbor-driven program has both ordered refinement
correctness and its selected primitive bound. It reads actual ownership,
mutates shared lists, removes empty misses and visits only computed groups.
Allocator/reclamation and certificate costs are not included in 40d. -/
theorem refine_correct_cost (state : State α) (cells : Nat → List α) (order : List Nat)
    (neighbors : List α) (A : α → Bool) (next : Nat) (hr : Valid state cells order)
    (ha : ∀ v, v ∈ neighbors ↔ A v = true) (hn : neighbors.Nodup)
    (hp : 0 < next) (hb : ∀ c ∈ order, c < next) :
    ∃ resultOrder,
      Valid (refine state neighbors next).1
        (loopCells (NeighborGroups.groups state.members.owner neighbors) next cells) resultOrder ∧
      IndexedSplit.Cellwise
        (resultOrder.map (loopCells (NeighborGroups.groups state.members.owner neighbors) next cells))
        (Partition.refine A (order.map cells)) ∧
      (refine state neighbors next).2.2 ≤ 40 * neighbors.length := by
  obtain ⟨out,hvalid,himage,_⟩ := loop_order_correct state cells order _ next hr
    (computed_contract state cells order neighbors A hr ha hn)
    (NeighborGroups.touched_keys_unique state.members.owner neighbors) hp hb
  refine ⟨out, ?_, ?_, (refine_preserves_cost state cells order neighbors A next hr ha hn hp hb).2⟩
  · simpa only [refine, NeighborGroups.groups, NeighborGroups.labels] using hvalid
  · rw [himage]
    apply expanded_cellwise
    intro c hc
    exact computed_cell_image state.members.owner cells neighbors A c hr.members.1 ha hn
      (IndexedCells.cells_nodup state.members cells hr.members c) ((hr.live c).mpr hc)

end DynamicLexBFS.NeighborOrder
