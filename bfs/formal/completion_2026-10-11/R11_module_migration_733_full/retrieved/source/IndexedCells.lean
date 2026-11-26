module
public import NeighborGroups

@[expose] public section


/-! A maintained member-list heap and indexed vertex owners. Ghost cell
contents occur only in Rep and postconditions. The executable movement
reads the owner once, edits actual links and writes the moved owner. -/
namespace DynamicLexBFS.IndexedCells
variable {α : Type} [DecidableEq α]

abbrev Address (α : Type) := Sum Nat α
def sentinel (c : Nat) : Address α := .inl c
def member (v : α) : Address α := .inr v

structure State (α : Type) where
  links : IndexedLinks.Heap (Address α)
  owner : α → Option Nat

def Rep (state : State α) (cells : Nat → List α) : Prop :=
  IndexedOwners.Rep state.owner cells ∧
    ∀ c, IndexedLinks.Rep state.links (sentinel c) ((cells c).map member)

omit [DecidableEq α] in
theorem member_injective : Function.Injective (member (α := α)) := by
  intro v w he
  exact Sum.inr.inj he

omit [DecidableEq α] in
theorem cells_nodup (state : State α) (cells : Nat → List α) (hr : Rep state cells) :
    ∀ c, (cells c).Nodup := by
  intro c
  exact List.Pairwise.of_map member (fun a b hn he => hn (congrArg member he))
    (List.nodup_cons.mp (hr.2 c).1).2

omit [DecidableEq α] in
theorem address_disjoint (state : State α) (cells : Nat → List α) (hr : Rep state cells)
    (c d : Nat) (hd : c ≠ d) :
    ∀ a ∈ sentinel c :: (cells c).map member, a ∉ sentinel d :: (cells d).map member := by
  intro a ha hb
  cases a with
  | inl k =>
    have hc : k = c := by simpa [sentinel, member] using ha
    have he : k = d := by simpa [sentinel, member] using hb
    exact hd (hc.symm.trans he)
  | inr v =>
    have hc : v ∈ cells c := by simpa [sentinel, member] using ha
    have he : v ∈ cells d := by simpa [sentinel, member] using hb
    exact IndexedOwners.distinct_cells state.owner cells hr.1 c d hd v hc he

/-- Unused sentinels denote empty lists through the default self-link.
Physical fresh-handle allocation is separate from this heap semantics. -/
def empty : State α := ⟨⟨id,id⟩, fun _ => none⟩

omit [DecidableEq α] in
theorem empty_rep : Rep (empty (α := α)) (fun _ => []) := by
  constructor
  · intro v c; simp [empty]
  · intro c; simp [empty, IndexedLinks.Rep, IndexedLinks.Path]

def emptyCell (state : State α) (c : Nat) : Bool :=
  decide (state.links.next (sentinel c) = sentinel c)

theorem empty_cell_iff (state : State α) (cells : Nat → List α) (hr : Rep state cells) (c : Nat) :
    emptyCell state c = true ↔ cells c = [] := by
  have hp := IndexedLinks.path_first state.links.next (sentinel c) (sentinel c)
    ((cells c).map member) (hr.2 c).2.1
  simp only [emptyCell, decide_eq_true_eq, hp]
  cases cells c <;> simp [sentinel, member]

def move (state : State α) (v : α) (target : Nat) : State α × Nat :=
  match state.owner v with
  | none => (state, 1)
  | some source =>
    if source = target then (state, 2) else
      let result := IndexedLinks.run (IndexedLinks.moveBefore (member v) (sentinel target)) state.links
      (⟨result.2.1, IndexedOwners.put state.owner v (some target)⟩, result.2.2 + 3)

def moveSpec (owner : α → Option Nat) (cells : Nat → List α) (v : α) (target : Nat) :=
  match owner v with
  | none => cells
  | some source => if source = target then cells else IndexedOwners.moveMembers cells source target v

theorem moving_lists (state : State α) (cells : Nat → List α) (v : α) (source target : Nat)
    (hr : Rep state cells) (ho : state.owner v = some source) (hd : source ≠ target) :
    ∀ c, IndexedLinks.Rep
      (IndexedLinks.run (IndexedLinks.moveBefore (member v) (sentinel target)) state.links).2.1
      (sentinel c) ((IndexedOwners.moveMembers cells source target v c).map member) := by
  have hv := (hr.1 v source).mp ho
  obtain ⟨pre, post, he⟩ := IndexedSplit.member_split v (cells source) hv
  have hn := cells_nodup state cells hr source
  have hvpre : v ∉ pre := by
    have hnp : (pre ++ v :: post).Nodup := he ▸ hn
    intro hm
    exact (List.nodup_append.mp hnp).2.2 v hm v (by simp) rfl
  have herase : (cells source).erase v = pre ++ post := by
    rw [he, List.erase_append_right _ hvpre, List.erase_cons_head]
  have hs : IndexedLinks.Rep state.links (sentinel source)
      (pre.map member ++ member v :: post.map member) := by
    simpa only [he, List.map_append, List.map_cons] using hr.2 source
  have hdis := address_disjoint state cells hr source target hd
  have hdis' : ∀ a ∈ sentinel source :: (pre.map member ++ member v :: post.map member),
      a ∉ sentinel target :: (cells target).map member := by
    simpa only [he, List.map_append, List.map_cons] using hdis
  have hm := IndexedLinks.move_correct_cost state.links (sentinel source) (sentinel target)
    (member v) (pre.map member) (post.map member) ((cells target).map member) hs (hr.2 target) hdis'
  intro c
  by_cases hc : c = source
  · subst c
    simpa [IndexedOwners.moveMembers, IndexedOwners.appendMembers,
      IndexedOwners.eraseMembers, hd, herase] using hm.1
  · by_cases ht : c = target
    · subst c
      simpa [IndexedOwners.moveMembers, IndexedOwners.appendMembers,
        IndexedOwners.eraseMembers, Ne.symm hd] using hm.2.1
    · let cut := IndexedLinks.unlinkState state.links (member v)
      have hsrc := address_disjoint state cells hr source c (Ne.symm hc)
      have hdst := address_disjoint state cells hr target c (Ne.symm ht)
      have hlinks := IndexedLinks.link_members state.links (sentinel source) (member v)
        (pre.map member) (post.map member) hs
      have hp : state.links.prev (member v) ∉ sentinel c :: (cells c).map member := by
        apply hsrc
        simpa only [he, List.map_append, List.map_cons] using hlinks.1
      have hq : state.links.next (member v) ∉ sentinel c :: (cells c).map member := by
        apply hsrc
        simpa only [he, List.map_append, List.map_cons] using hlinks.2
      have hcut := IndexedLinks.unlink_frame state.links (member v) (sentinel c)
        ((cells c).map member) (hr.2 c) hp hq
      have htarget : IndexedLinks.Rep cut (sentinel target) ((cells target).map member) :=
        IndexedLinks.unlink_frame state.links (member v) (sentinel target)
          ((cells target).map member) (hr.2 target)
          (hdis' _ hlinks.1) (hdis' _ hlinks.2)
      have hpivot : cut.prev (sentinel target) = IndexedLinks.last (sentinel target)
          ((cells target).map member) := by
        simpa using (IndexedLinks.links_gap cut (sentinel target)
          ((cells target).map member) [] (by simpa using htarget)).1
      have hfinal := IndexedLinks.insert_frame cut (sentinel target) (member v) (sentinel c)
        ((cells c).map member) hcut
        (by rw [hpivot]; exact hdst _ (IndexedLinks.last_member _ _))
        (hdst _ (by simp))
        (hsrc _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,hv,rfl⟩)))
      simpa [IndexedLinks.move_run, IndexedOwners.moveMembers, IndexedOwners.appendMembers,
        IndexedOwners.eraseMembers, hc, ht, cut] using hfinal

theorem move_correct_cost (state : State α) (cells : Nat → List α) (v : α) (target : Nat)
    (hr : Rep state cells) :
    Rep (move state v target).1 (moveSpec state.owner cells v target) ∧
      (move state v target).2 ≤ 12 := by
  cases ho : state.owner v with
  | none => simpa [move, moveSpec, ho] using hr
  | some source =>
    by_cases hd : source = target
    · simpa [move, moveSpec, ho, hd] using hr
    · have hm := moving_lists state cells v source target hr ho hd
      have hh := IndexedOwners.move_rep state.owner cells source target v hr.1 ho
        (cells_nodup state cells hr source)
      simp only [move, moveSpec, ho, ite_eq_right hd]
      refine ⟨⟨hh, hm⟩, ?_⟩
      rw [IndexedLinks.move_run]
      exact Nat.le_refl 12

def erase (state : State α) (v : α) : State α × Nat :=
  match state.owner v with
  | none => (state, 1)
  | some _ =>
    let result := IndexedLinks.run (IndexedLinks.unlink (member v)) state.links
    (⟨result.2.1, IndexedOwners.put state.owner v none⟩, result.2.2 + 2)

theorem erase_correct_cost (state : State α) (cells : Nat → List α) (v : α) (source : Nat)
    (hr : Rep state cells) (ho : state.owner v = some source) :
    Rep (erase state v).1 (IndexedOwners.eraseMembers cells source v) ∧
      (erase state v).2 = 6 := by
  have hv := (hr.1 v source).mp ho
  obtain ⟨pre, post, he⟩ := IndexedSplit.member_split v (cells source) hv
  have hn := cells_nodup state cells hr source
  have hvpre : v ∉ pre := by
    have hp : (pre ++ v :: post).Nodup := he ▸ hn
    intro hvp
    exact (List.nodup_append.mp hp).2.2 v hvp v (by simp) rfl
  have herase : (cells source).erase v = pre ++ post := by
    rw [he, List.erase_append_right _ hvpre, List.erase_cons_head]
  have hs : IndexedLinks.Rep state.links (sentinel source)
      (pre.map member ++ member v :: post.map member) := by
    simpa only [he, List.map_append, List.map_cons] using hr.2 source
  simp only [erase, ho]
  refine ⟨⟨IndexedOwners.erase_rep state.owner cells source v hr.1 ho hn, ?_⟩, ?_⟩
  · intro c
    by_cases hc : c = source
    · subst c
      simpa [IndexedOwners.eraseMembers, herase, IndexedLinks.unlink_run] using
        IndexedLinks.unlink_rep state.links (sentinel source) (member v)
          (pre.map member) (post.map member) hs
    · have hd := address_disjoint state cells hr source c (Ne.symm hc)
      have hl := IndexedLinks.link_members state.links (sentinel source) (member v)
        (pre.map member) (post.map member) hs
      have hframe := IndexedLinks.unlink_frame state.links (member v) (sentinel c)
        ((cells c).map member) (hr.2 c)
        (hd _ (by simpa only [he, List.map_append, List.map_cons] using hl.1))
        (hd _ (by simpa only [he, List.map_append, List.map_cons] using hl.2))
      simpa [IndexedLinks.unlink_run, IndexedOwners.eraseMembers, hc] using hframe
  · rw [IndexedLinks.unlink_run]

def insert (state : State α) (v : α) (target : Nat) : State α × Nat :=
  match state.owner v with
  | some _ => (state, 1)
  | none =>
    let result := IndexedLinks.run (IndexedLinks.insertBefore (sentinel target) (member v)) state.links
    (⟨result.2.1, IndexedOwners.put state.owner v (some target)⟩, result.2.2 + 2)

theorem insert_correct_cost (state : State α) (cells : Nat → List α) (v : α) (target : Nat)
    (hr : Rep state cells) (ho : state.owner v = none) :
    Rep (insert state v target).1 (IndexedOwners.appendMembers cells target v) ∧
      (insert state v target).2 = 7 := by
  have hv := (IndexedOwners.absent_iff state.owner cells hr.1 v).mp ho
  have hf : ∀ c, member v ∉ sentinel c :: (cells c).map member := by
    intro c
    simpa [sentinel, member] using hv c
  simp only [insert, ho]
  refine ⟨⟨IndexedOwners.append_rep state.owner cells target v hr.1 ho, ?_⟩, ?_⟩
  · intro c
    by_cases hc : c = target
    · subst c
      have hi := IndexedLinks.insert_rep state.links (sentinel target) (member v)
        ((cells target).map member) [] (by simpa using hr.2 target) (by simpa using hf target)
      simpa [IndexedOwners.appendMembers, IndexedLinks.insert_run] using hi
    · have hd := address_disjoint state cells hr target c (Ne.symm hc)
      have hp : state.links.prev (sentinel target) =
          IndexedLinks.last (sentinel target) ((cells target).map member) := by
        simpa using (IndexedLinks.links_gap state.links (sentinel target)
          ((cells target).map member) [] (by simpa using hr.2 target)).1
      have hi := IndexedLinks.insert_frame state.links (sentinel target) (member v) (sentinel c)
        ((cells c).map member) (hr.2 c)
        (by rw [hp]; exact hd _ (IndexedLinks.last_member _ _)) (hd _ (by simp)) (hf c)
      simpa [IndexedLinks.insert_run, IndexedOwners.appendMembers, hc] using hi
  · rw [IndexedLinks.insert_run]

def transfer (target : Nat) : List α → State α → State α × Nat
  | [], state => (state, 0)
  | v :: vs, state =>
    let first := move state v target
    let rest := transfer target vs first.1
    (rest.1, first.2 + rest.2)

def batchMembers (cells : Nat → List α) (source target : Nat) (hits : List α) : Nat → List α :=
  fun c => if c = source then IndexedSplit.removeHits (cells source) hits
    else if c = target then cells target ++ hits else cells c

theorem batch_members_nil (cells : Nat → List α) (source target : Nat) :
    batchMembers cells source target [] = cells := by
  funext c
  by_cases hs : c = source <;> by_cases ht : c = target <;>
    simp_all [batchMembers, IndexedSplit.removeHits]

theorem batch_members_cons (cells : Nat → List α) (source target : Nat)
    (v : α) (vs : List α) (hd : source ≠ target) :
    batchMembers (IndexedOwners.moveMembers cells source target v) source target vs =
      batchMembers cells source target (v :: vs) := by
  funext c
  by_cases hs : c = source
  · subst c
    simp [batchMembers, IndexedOwners.moveMembers, IndexedOwners.appendMembers,
      IndexedOwners.eraseMembers, hd, IndexedSplit.removeHits]
  · by_cases ht : c = target
    · subst c
      simp [batchMembers, IndexedOwners.moveMembers, IndexedOwners.appendMembers,
        IndexedOwners.eraseMembers, Ne.symm hd, List.append_assoc]
    · simp [batchMembers, IndexedOwners.moveMembers, IndexedOwners.appendMembers,
        IndexedOwners.eraseMembers, hs, ht]

theorem transfer_correct_cost (state : State α) (cells : Nat → List α)
    (source target : Nat) (hits : List α) (hr : Rep state cells)
    (hd : source ≠ target) (hn : hits.Nodup) (hh : ∀ v ∈ hits, v ∈ cells source) :
    Rep (transfer target hits state).1 (batchMembers cells source target hits) ∧
      (transfer target hits state).2 = 12 * hits.length := by
  induction hits generalizing state cells with
  | nil => simpa [transfer, batch_members_nil] using hr
  | cons v vs ih =>
    have hv := hh v (by simp)
    have ho := (hr.1 v source).mpr hv
    have hm : Rep (move state v target).1 (IndexedOwners.moveMembers cells source target v) := by
      simpa only [moveSpec, ho, ite_eq_right hd] using (move_correct_cost state cells v target hr).1
    have hcost : (move state v target).2 = 12 := by
      simp [move, ho, hd, IndexedLinks.move_run]
    have htail : ∀ w ∈ vs, w ∈ IndexedOwners.moveMembers cells source target v source := by
      intro w hw
      have hne : w ≠ v := fun he => (List.nodup_cons.mp hn).1 (he ▸ hw)
      have hwm := hh w (by simp [hw])
      simp [IndexedOwners.moveMembers, IndexedOwners.appendMembers, IndexedOwners.eraseMembers,
        hd, (cells_nodup state cells hr source).mem_erase_iff, hne, hwm]
    have hi := ih _ _ hm (List.nodup_cons.mp hn).2 htail
    constructor
    · simpa only [transfer, batch_members_cons cells source target v vs hd] using hi.1
    · simp only [transfer, hcost, hi.2, List.length_cons]
      omega

/-- The hit list is computed from adjacency and the actual owner store.
Its completeness/distinctness conditions are derived, not supplied. The
target is an empty, distinct cell; allocating/placing its outer handle
is outside this member-list operation. -/
theorem grouped_transfer_correct_cost (state : State α) (cells : Nat → List α)
    (neighbors : List α) (A : α → Bool) (source target : Nat) (hits : List α)
    (hr : Rep state cells) (ha : ∀ v, v ∈ neighbors ↔ A v = true)
    (hn : neighbors.Nodup) (hd : source ≠ target) (ht : cells target = [])
    (hg : (source,hits) ∈ NeighborGroups.groups state.owner neighbors) :
    Rep (transfer target hits state).1 (batchMembers cells source target hits) ∧
      batchMembers cells source target hits source = (cells source).filter (fun v => !A v) ∧
      batchMembers cells source target hits target = hits ∧
      IndexedSplit.Cellwise
        (Partition.nonempty hits ++ Partition.nonempty ((cells source).filter (fun v => !A v)))
        (Partition.splitCell A (cells source)) ∧
      (transfer target hits state).2 = 12 * hits.length := by
  have hc := NeighborGroups.grouped_hit_contract state.owner cells neighbors A hr.1 ha hn source hits hg
  have hm := transfer_correct_cost state cells source target hits hr hd hc.1
    (fun v hv => ((hc.2 v).mp hv).1)
  have hfilter : IndexedSplit.removeHits (cells source) hits =
      (cells source).filter (fun v => !A v) := by
    rw [IndexedSplit.remove_hits_filter _ _ (cells_nodup state cells hr source)]
    apply List.filter_congr
    intro v hv
    have he : hits.contains v = A v := by
      cases hA : A v with
      | false =>
        apply Bool.eq_false_iff.mpr
        intro hhit
        exact Bool.noConfusion (hA.symm.trans
          ((hc.2 v).mp (List.contains_iff_mem.mp hhit)).2)
      | true => exact List.contains_iff_mem.mpr ((hc.2 v).mpr ⟨hv,hA⟩)
    rw [he]
  have hp : hits.Perm ((cells source).filter A) := by
    apply (List.perm_ext_iff_of_nodup hc.1 ((cells_nodup state cells hr source).filter A)).mpr
    intro v
    simpa only [List.mem_filter] using hc.2 v
  exact ⟨hm.1, by simpa [batchMembers] using hfilter,
    by simp [batchMembers, Ne.symm hd, ht], IndexedSplit.partition_output _ _ A hp, hm.2⟩

end DynamicLexBFS.IndexedCells
