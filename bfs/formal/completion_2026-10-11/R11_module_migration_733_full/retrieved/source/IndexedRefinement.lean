module
public import IndexedCells

@[expose] public section


/-! Ordered live-cell splicing composed with maintained member transfer.
The fresh cell handle is supplied by an allocator interface; allocation
and the full multi-cell neighbor loop remain separate operations. -/
namespace DynamicLexBFS.IndexedRefinement
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  members : IndexedCells.State α
  outer : IndexedLinks.Heap Nat

structure Valid (state : State α) (cells : Nat → List α) (order : List Nat) : Prop where
  members : IndexedCells.Rep state.members cells
  outer : IndexedLinks.Rep state.outer 0 order
  live : ∀ c, cells c ≠ [] ↔ c ∈ order

def splice (heap : IndexedLinks.Heap Nat) (source fresh : Nat) (dropSource : Bool) :=
  let inserted := IndexedLinks.run (IndexedLinks.insertBefore source fresh) heap
  if dropSource then
    let removed := IndexedLinks.run (IndexedLinks.unlink source) inserted.2.1
    (removed.2.1, inserted.2.2 + removed.2.2 + 1)
  else (inserted.2.1, inserted.2.2 + 1)

theorem splice_correct_cost (heap : IndexedLinks.Heap Nat) (source fresh : Nat)
    (pre post : List Nat) (dropSource : Bool)
    (hr : IndexedLinks.Rep heap 0 (pre ++ source :: post))
    (hf : fresh ∉ 0 :: (pre ++ source :: post)) :
    IndexedLinks.Rep (splice heap source fresh dropSource).1 0
      (pre ++ fresh :: (if dropSource then post else source :: post)) ∧
      (splice heap source fresh dropSource).2 = if dropSource then 10 else 6 := by
  have hi := IndexedLinks.insert_rep heap 0 fresh pre (source :: post) hr hf
  cases dropSource with
  | false => simpa [splice, IndexedLinks.insert_run] using hi
  | true =>
    have hu := IndexedLinks.unlink_rep (IndexedLinks.insertBeforeState heap source fresh)
      0 source (pre ++ [fresh]) post (by simpa [List.append_assoc] using hi)
    simpa [splice, IndexedLinks.insert_run, IndexedLinks.unlink_run,
      List.append_assoc] using hu

def split (state : State α) (source fresh : Nat) (hits : List α) : State α × Nat :=
  let moved := IndexedCells.transfer fresh hits state.members
  let ordered := splice state.outer source fresh (IndexedCells.emptyCell moved.1 source)
  (⟨moved.1,ordered.1⟩, moved.2 + ordered.2 + 2)

def orderSpec (pre post : List Nat) (source fresh : Nat) (miss : List α) :=
  pre ++ fresh :: (if miss = [] then post else source :: post)

theorem live_after_split (cells : Nat → List α) (pre post : List Nat) (source fresh : Nat)
    (hits : List α) (hn : (pre ++ source :: post).Nodup)
    (hl : ∀ c, cells c ≠ [] ↔ c ∈ pre ++ source :: post)
    (hf : fresh ∉ pre ++ source :: post) (he : cells fresh = []) (hh : hits ≠ []) :
    ∀ c, IndexedCells.batchMembers cells source fresh hits c ≠ [] ↔
      c ∈ orderSpec pre post source fresh (IndexedSplit.removeHits (cells source) hits) := by
  have hfs : fresh ≠ source := fun h => hf (by simp [h])
  have hsp : source ∉ pre := by
    intro h
    exact (List.nodup_append.mp hn).2.2 source h source (by simp) rfl
  have hsq : source ∉ post := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  intro c
  by_cases hcs : c = source
  · subst c
    by_cases hempty : IndexedSplit.removeHits (cells source) hits = [] <;>
      simp [IndexedCells.batchMembers, orderSpec, hempty, hsp, hsq, Ne.symm hfs]
  · by_cases hcf : c = fresh
    · subst c
      simp [IndexedCells.batchMembers, hfs, he, hh, orderSpec]
    · by_cases hempty : IndexedSplit.removeHits (cells source) hits = [] <;>
        simpa [IndexedCells.batchMembers, orderSpec, hcs, hcf, hempty] using hl c

theorem split_correct_cost (state : State α) (cells : Nat → List α) (pre post : List Nat)
    (source fresh : Nat) (hits : List α) (hr : Valid state cells (pre ++ source :: post))
    (hf : fresh ∉ 0 :: (pre ++ source :: post))
    (hn : hits.Nodup) (hh : ∀ v ∈ hits, v ∈ cells source) (hne : hits ≠ []) :
    Valid (split state source fresh hits).1 (IndexedCells.batchMembers cells source fresh hits)
      (orderSpec pre post source fresh (IndexedSplit.removeHits (cells source) hits)) ∧
      (split state source fresh hits).2 ≤ 12 * hits.length + 12 := by
  have hfo : fresh ∉ pre ++ source :: post := fun h => hf (List.mem_cons_of_mem _ h)
  have hsf : source ≠ fresh := fun h => hfo (by simp [← h])
  have hempty : cells fresh = [] := by
    by_cases h : cells fresh = []
    · exact h
    · exact False.elim (hfo ((hr.live fresh).mp h))
  have hm := IndexedCells.transfer_correct_cost state.members cells source fresh hits
    hr.members hsf hn hh
  have hout := splice_correct_cost state.outer source fresh pre post
    (IndexedCells.emptyCell (IndexedCells.transfer fresh hits state.members).1 source) hr.outer hf
  have hflag := IndexedCells.empty_cell_iff (IndexedCells.transfer fresh hits state.members).1
    (IndexedCells.batchMembers cells source fresh hits) hm.1 source
  have ho : IndexedLinks.Rep (split state source fresh hits).1.outer 0
      (orderSpec pre post source fresh (IndexedSplit.removeHits (cells source) hits)) := by
    by_cases he : IndexedSplit.removeHits (cells source) hits = []
    · have htrue := hflag.mpr (by simpa [IndexedCells.batchMembers] using he)
      simpa only [split, orderSpec, ite_eq_left he, htrue, ite_true] using hout.1
    · have hfalse : IndexedCells.emptyCell (IndexedCells.transfer fresh hits state.members).1 source = false := by
        apply Bool.eq_false_iff.mpr
        intro hb
        exact he (by simpa [IndexedCells.batchMembers] using hflag.mp hb)
      simpa only [split, orderSpec, ite_eq_right he, hfalse, Bool.false_eq_true, ite_false] using hout.1
  refine ⟨⟨hm.1, ho, live_after_split cells pre post source fresh hits
    (List.nodup_cons.mp hr.outer.1).2 hr.live hfo hempty hne⟩, ?_⟩
  have hc : (splice state.outer source fresh
      (IndexedCells.emptyCell (IndexedCells.transfer fresh hits state.members).1 source)).2 ≤ 10 := by
    rw [hout.2]
    split <;> omega
  change (IndexedCells.transfer fresh hits state.members).2 +
    (splice state.outer source fresh
      (IndexedCells.emptyCell (IndexedCells.transfer fresh hits state.members).1 source)).2 + 2 ≤ _
  rw [hm.2]
  omega

omit [DecidableEq α] in
theorem cellwise_refl (Q : List (List α)) : IndexedSplit.Cellwise Q Q := by
  induction Q with
  | nil => exact .nil
  | cons C Q ih => exact .cons (.refl C) ih

theorem split_output (cells : Nat → List α) (pre post : List Nat) (source fresh : Nat)
    (hits : List α) (hn : (pre ++ source :: post).Nodup)
    (hf : fresh ∉ pre ++ source :: post) (he : cells fresh = []) (hh : hits ≠ []) :
    (orderSpec pre post source fresh (IndexedSplit.removeHits (cells source) hits)).map
      (IndexedCells.batchMembers cells source fresh hits) =
      pre.map cells ++ Partition.nonempty hits ++
        Partition.nonempty (IndexedSplit.removeHits (cells source) hits) ++ post.map cells := by
  have hfs : fresh ≠ source := fun h => hf (by simp [h])
  have hsp : source ∉ pre := by
    intro h
    exact (List.nodup_append.mp hn).2.2 source h source (by simp) rfl
  have hsq : source ∉ post := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  have hfp : fresh ∉ pre := fun hm => hf (List.mem_append_left _ hm)
  have hfq : fresh ∉ post := fun hm => hf (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
  have mapframe : ∀ xs : List Nat, source ∉ xs → fresh ∉ xs →
      xs.map (IndexedCells.batchMembers cells source fresh hits) = xs.map cells := by
    intro xs hs ht
    apply List.map_congr_left
    intro c hc
    have hcs : c ≠ source := fun e => hs (e ▸ hc)
    have hct : c ≠ fresh := fun e => ht (e ▸ hc)
    simp [IndexedCells.batchMembers, hcs, hct]
  have hp := mapframe pre hsp hfp
  have hq := mapframe post hsq hfq
  by_cases hempty : IndexedSplit.removeHits (cells source) hits = [] <;>
    simp [orderSpec, hempty, List.map_append, hp, hq, IndexedCells.batchMembers,
      hfs, he, Partition.nonempty, hh, List.append_assoc]

theorem computed_split_correct_cost (state : State α) (cells : Nat → List α) (order : List Nat)
    (neighbors : List α) (A : α → Bool) (source fresh : Nat) (hits : List α)
    (hr : Valid state cells order) (hf : fresh ∉ 0 :: order)
    (ha : ∀ v, v ∈ neighbors ↔ A v = true) (hn : neighbors.Nodup)
    (hg : (source,hits) ∈ NeighborGroups.groups state.members.owner neighbors) :
    ∃ pre post, order = pre ++ source :: post ∧
      Valid (split state source fresh hits).1 (IndexedCells.batchMembers cells source fresh hits)
        (orderSpec pre post source fresh (IndexedSplit.removeHits (cells source) hits)) ∧
      IndexedSplit.Cellwise
        ((orderSpec pre post source fresh (IndexedSplit.removeHits (cells source) hits)).map
          (IndexedCells.batchMembers cells source fresh hits))
        (pre.map cells ++ Partition.splitCell A (cells source) ++ post.map cells) ∧
      (split state source fresh hits).2 ≤ 12 * hits.length + 12 := by
  have hc := NeighborGroups.grouped_hit_contract state.members.owner cells neighbors A
    hr.members.1 ha hn source hits hg
  have hh := NeighborGroups.group_nonempty state.members.owner neighbors source hits hg
  have hs : cells source ≠ [] := by
    intro hempty
    cases hits with
    | nil => exact hh rfl
    | cons v vs =>
      have hv := ((hc.2 v).mp (by simp)).1
      simp [hempty] at hv
  have hm := (hr.live source).mp hs
  obtain ⟨pre, post, he⟩ := IndexedSplit.member_split source order hm
  have hfresh : fresh ∉ pre ++ source :: post := fun h => hf (List.mem_cons_of_mem _ (he ▸ h))
  have hsf : source ≠ fresh := fun h => hfresh (by simp [← h])
  have hfc : cells fresh = [] := by
    by_cases h : cells fresh = []
    · exact h
    · exact False.elim (hf (List.mem_cons_of_mem _ ((hr.live fresh).mp h)))
  have hstate := split_correct_cost state cells pre post source fresh hits
    (he ▸ hr) (he ▸ hf) hc.1 (fun v hv => ((hc.2 v).mp hv).1) hh
  have hcell := IndexedCells.grouped_transfer_correct_cost state.members cells neighbors A
    source fresh hits hr.members ha hn hsf hfc hg
  have hrem : IndexedSplit.removeHits (cells source) hits =
      (cells source).filter (fun v => !A v) := by
    simpa [IndexedCells.batchMembers] using hcell.2.1
  refine ⟨pre, post, he, hstate.1, ?_, hstate.2⟩
  rw [split_output cells pre post source fresh hits
    (he ▸ (List.nodup_cons.mp hr.outer.1).2) hfresh hfc hh, hrem]
  have hw := IndexedSplit.cellwise_append
    (IndexedSplit.cellwise_append (cellwise_refl (pre.map cells)) hcell.2.2.2.1)
    (cellwise_refl (post.map cells))
  simpa only [List.append_assoc] using hw

end DynamicLexBFS.IndexedRefinement
