module
public import OrdinaryBFSInitialParent
public import OrdinaryBFSChildBlock

@[expose] public section

set_option autoImplicit false

/-! BFS:22 and BFS:28. A retained old child block can be skipped when its
first vertex is at the cursor and all old vertices before it have already
been emitted. Prefix cardinality then precludes any removed child inside
the remaining block. Both indexed maps agree with the skipped writes. -/
namespace DynamicLexBFS.OrdinaryBFSFastAlignment
open OrdinaryBFSState OrdinaryBFSNumberingSweep
variable {α : Type} [DecidableEq α]

def retained (old : State α) (owner : α) (done : List α) : List α :=
  (old.children owner).filter (fun v => decide (v ∉ done))

omit [DecidableEq α] in
theorem consecutive_ranks (rank : α → Nat) (first : α) (rest : List α)
    (ordered : (first::rest).Pairwise (fun u v => rank u < rank v))
    (filled : ∀ u ∈ first::rest, ∀ v ∈ first::rest, ∀ k,
      rank u < k → k < rank v → ∃ w ∈ first::rest, rank w = k) :
    ∀ j v, (first::rest)[j]? = some v → rank v = rank first+j := by
  induction rest generalizing first with
  | nil =>
    intro j v found
    cases j with
    | zero => simp at found; simp [found]
    | succ j => simp at found
  | cons second rest ih =>
    obtain ⟨before,tailOrdered⟩ := List.pairwise_cons.mp ordered
    have step : rank second = rank first+1 := by
      have lt := before second (by simp)
      by_cases adjacent : rank second = rank first+1
      · exact adjacent
      · obtain ⟨w,member,atGap⟩ := filled first (by simp) second (by simp) (rank first+1) (by omega) (by omega)
        rcases List.mem_cons.mp member with firstEq | later
        · simp [firstEq] at atGap
        · rcases List.mem_cons.mp later with secondEq | inRest
          · simp [secondEq] at atGap
            omega
          · have laterRank := (List.pairwise_cons.mp tailOrdered).1 w inRest
            omega
    have tailFilled (u : α) (hu : u ∈ second::rest) (v : α) (hv : v ∈ second::rest)
        (k : Nat) (left : rank u < k) (right : k < rank v) :
        ∃ w ∈ second::rest, rank w = k := by
      have earlier := before u hu
      obtain ⟨w,mem,atGap⟩ := filled u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) k left right
      rcases List.mem_cons.mp mem with eq | kept
      · simp [eq] at atGap
        omega
      · exact ⟨w,kept,atGap⟩
    intro j v found
    cases j with
    | zero => simp at found; simp [found]
    | succ j =>
      have value := ih second tailOrdered tailFilled j v (by simpa using found)
      omega

theorem old_ranks_ordered (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old) :
    old.order.Pairwise (fun u v => old.order.idxOf u < old.order.idxOf v) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj earlier
  simpa only [h.view.bfs.2.1.idxOf_getElem i hi,h.view.bfs.2.1.idxOf_getElem j hj] using earlier

theorem rank_of_take (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (cut : Nat) (v : α) (member : v ∈ old.order.take cut) : old.order.idxOf v < cut := by
  obtain ⟨j,valid,value⟩ := List.mem_take_iff_getElem.mp member
  have inside : j < old.order.length := by omega
  have rank := h.view.bfs.2.1.idxOf_getElem j inside
  rw [value] at rank
  omega

theorem before_first_child (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (owner first v : α) (rest : List α) (row : old.children owner = first::rest) (member : v ∈ old.order) :
    old.order.idxOf v < old.order.idxOf first ↔
      old.level v ≤ old.level owner ∨
        ∃ p, old.parent v = some p ∧ old.level v = old.level owner+1 ∧ old.order.idxOf p < old.order.idxOf owner := by
  have fst : first ∈ old.children owner := by simp [row]
  obtain ⟨firstMem,firstParent,firstDepth⟩ := OrdinaryBFSInitialParent.child_depth E r old h owner first fst
  have firstRoot : first ≠ r := by intro eq; subst first; rw [h.view.root_parent] at firstParent; cases firstParent
  have ownerMem := (earlier_parent E r old h first owner firstMem firstRoot firstParent).1
  have compare (a b : α) (ha : a ∈ old.order) (hb : b ∈ old.order) (he : old.order.idxOf a ≤ old.order.idxOf b) :
      old.level a ≤ old.level b := by
    simpa only [at_index old.order r a ha,at_index old.order r b hb] using
      h.view.sorted (old.order.idxOf a) (old.order.idxOf b) he (List.idxOf_lt_length_of_mem hb)
  have equal_at (a b : α) (ha : a ∈ old.order) (hb : b ∈ old.order) (eq : old.order.idxOf a = old.order.idxOf b) : a = b := by
    have value := congrArg (Relabel.position old.order r) eq
    simpa only [at_index old.order r a ha,at_index old.order r b hb] using value
  constructor
  · intro earlier
    by_cases low : old.level v ≤ old.level owner
    · exact Or.inl low
    · have top := compare v first member firstMem (Nat.le_of_lt earlier)
      have sameDepth : old.level v = old.level owner+1 := by omega
      have vRoot : v ≠ r := by intro eq; rw [eq,h.view.root_level] at sameDepth; omega
      obtain ⟨p,pMem,_,parent,_⟩ := h.view.parents v member vRoot
      have nonStrict := parent_order E r old h v first p owner member firstMem vRoot firstRoot parent firstParent earlier
      by_cases strictly : old.order.idxOf p < old.order.idxOf owner
      · exact Or.inr ⟨p,parent,sameDepth,strictly⟩
      · have parents : p = owner := equal_at p owner pMem ownerMem (by omega)
        subst p
        have inRow : v ∈ old.children owner := by rw [h.childLists owner]; exact List.mem_filter.mpr ⟨member,decide_eq_true parent⟩
        have ordered : (first::rest).Pairwise (fun a b => old.order.idxOf a < old.order.idxOf b) := by
          rw [←row,h.childLists owner]
          exact (old_ranks_ordered E r old h).sublist List.filter_sublist
        rw [row] at inRow
        rcases List.mem_cons.mp inRow with eq | after
        · rw [eq] at earlier
          omega
        · have later := (List.pairwise_cons.mp ordered).1 v after
          omega
  · intro classified
    apply Nat.lt_of_not_ge
    intro after
    rcases classified with low | ⟨p,parent,depth,prior⟩
    · have top := compare first v firstMem member after
      omega
    · have vRoot : v ≠ r := by intro eq; rw [eq,h.view.root_level] at depth; omega
      by_cases eq : old.order.idxOf first = old.order.idxOf v
      · have same := equal_at first v firstMem member eq
        rw [same,parent] at firstParent
        have diff : p = owner := Option.some.inj firstParent
        rw [diff] at prior
        omega
      · have later := parent_order E r old h first v owner p firstMem member firstRoot vRoot firstParent parent (by omega)
        omega

theorem covered_prefix (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (done : List α) (cut : Nat) (inside : cut ≤ old.order.length)
    (length : done.length = cut) (includes : old.order.take cut ⊆ done) : done ⊆ old.order.take cut := by
  intro v emitted
  by_cases mem : v ∈ old.order.take cut
  · exact mem
  · have distinct : (v::old.order.take cut).Nodup := List.nodup_cons.mpr ⟨mem,h.view.bfs.2.1.take⟩
    have subset : v::old.order.take cut ⊆ done := by
      intro x hx
      rcases List.mem_cons.mp hx with eq | kept
      · exact eq.symm ▸ emitted
      · exact includes kept
    have impossible := distinct.length_le_of_subset subset
    simp [List.length_take,Nat.min_eq_left inside,length] at impossible
    omega

theorem retained_aligned (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (baseNext : Nat) (n : Numbering α) (done : List α) (owner first : α) (rest : List α)
    (writes : Prefix (fromState old baseNext) n done)
    (row : retained old owner done = first::rest)
    (atCursor : n.index first = some n.next)
    (includes : old.order.take (old.order.idxOf first) ⊆ done) : Aligned n (first::rest) := by
  have tagged (v : α) : v ∈ first::rest ↔ v ∈ old.children owner ∧ v ∉ done := by
    rw [←row]
    simp [retained]
  have oldMember (v : α) (mem : v ∈ first::rest) : v ∈ old.order :=
    (OrdinaryBFSInitialParent.child_depth E r old h owner v ((tagged v).mp mem).1).1
  have firstMem := oldMember first (by simp)
  have firstNew := ((tagged first).mp (by simp)).2
  have firstIndex : n.index first = some (old.order.idxOf first+1) := by
    rw [writes.indexRest first firstNew]
    simp [fromState,h.index first,firstMem]
  have cursor : n.next = old.order.idxOf first+1 := Option.some.inj (atCursor.symm.trans firstIndex)
  have doneLength : done.length = old.order.idxOf first := by have width := writes.next; omega
  have before : done ⊆ old.order.take (old.order.idxOf first) :=
    covered_prefix E r old h done _ (Nat.le_of_lt (List.idxOf_lt_length_of_mem firstMem)) doneLength includes
  have fullRowOrdered : (old.children owner).Pairwise (fun u v => old.order.idxOf u < old.order.idxOf v) := by
    rw [h.childLists owner]
    exact (old_ranks_ordered E r old h).sublist List.filter_sublist
  have ordered : (first::rest).Pairwise (fun u v => old.order.idxOf u < old.order.idxOf v) := by
    rw [←row,retained]
    exact fullRowOrdered.sublist List.filter_sublist
  have filled (u : α) (hu : u ∈ first::rest) (v : α) (hv : v ∈ first::rest) (k : Nat)
      (lo : old.order.idxOf u < k) (hi : k < old.order.idxOf v) :
      ∃ w ∈ first::rest, old.order.idxOf w = k := by
    have top := List.idxOf_lt_length_of_mem (oldMember v hv)
    have inside : k < old.order.length := by omega
    let w := Relabel.position old.order r k
    have atK : old.order.idxOf w = k := ActualDistances.position_index old.order r h.view.bfs.2.1 k inside
    have between : w ∈ old.children owner := by
      apply OrdinaryBFSChildBlock.child_interval E r old h owner (old.order.idxOf u) k (old.order.idxOf v)
        (Nat.le_of_lt lo) (Nat.le_of_lt hi) top
      · rw [at_index old.order r u (oldMember u hu)]
        exact ((tagged u).mp hu).1
      · rw [at_index old.order r v (oldMember v hv)]
        exact ((tagged v).mp hv).1
    have headBound : old.order.idxOf first ≤ old.order.idxOf u := by
      rcases List.mem_cons.mp hu with eq | later
      · simp [eq]
      · exact Nat.le_of_lt ((List.pairwise_cons.mp ordered).1 u later)
    have unplaced : w ∉ done := by
      intro placed
      have early := rank_of_take E r old h _ w (before placed)
      omega
    exact ⟨w,(tagged w).mpr ⟨between,unplaced⟩,atK⟩
  intro j v found
  have rowMem := List.mem_of_getElem? found
  have mem := oldMember v rowMem
  have unplaced := ((tagged v).mp rowMem).2
  have rank := consecutive_ranks old.order.idxOf first rest ordered filled j v found
  have location : old.order.idxOf v+1 = n.next+j := by omega
  have original : (fromState old baseNext).index v = some (n.next+j) := by
    simp [fromState,h.index v,mem,location]
  exact ⟨(writes.indexRest v unplaced).trans original,
    (writes.readRest _ (by omega)).trans ((base_inverse E r old h baseNext).1 v _ original).2⟩

end DynamicLexBFS.OrdinaryBFSFastAlignment
