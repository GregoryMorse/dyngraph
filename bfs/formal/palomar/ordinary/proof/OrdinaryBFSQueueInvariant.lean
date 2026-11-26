module
public import OrdinaryBFSQueue

@[expose] public section

set_option autoImplicit false

/-! Scanning a FIFO row extends the settled prefix by its head and appends
only the row's undiscovered vertices. The invariant relates actual writes
to first predecessors, walk lengths, the scanned-edge frontier and the
ordinary BFS three-point rule. -/
namespace DynamicLexBFS.OrdinaryBFSQueueInvariant
open OrdinaryBFSState OrdinaryBFSQueue Completion Relabel
variable {α : Type} [DecidableEq α]

def ThreePointPrefix (E : α → α → Bool) (r : α) (order : List α) (settled : Nat) : Prop :=
  ∀ i j k, i < settled → i < j → j < k → k < order.length →
    E (position order r i) (position order r k) = true →
    E (position order r i) (position order r j) = false →
    ∃ q, q < i ∧ E (position order r q) (position order r j) = true

structure Frontier (E : α → α → Bool) (r : α) (V : List α)
    (s : State α) (done pending : List α) : Prop where
  split : s.order = done ++ pending
  stored : Stored s
  root : s.order.head? = some r
  rootLevel : s.level r = 0
  inUniverse : s.order ⊆ V
  earliest : s.parent = ParentState.first E r done
  parents : ∀ v ∈ s.order, v ≠ r → ∃ p ∈ done,
    E p v = true ∧ s.parent v = some p ∧ s.level v = s.level p + 1
  walks : ∀ v ∈ s.order, Metric.Walk E r v (s.level v)
  edges : ∀ u ∈ done, ∀ v, E u v = true → v ∈ s.order ∧ s.level v ≤ s.level u + 1
  band : ∀ u ∈ pending, ∀ v ∈ s.order, s.level v ≤ s.level u + 1
  triple : ThreePointPrefix E r s.order done.length

omit [DecidableEq α] in
theorem head_mem (xs : List α) (r : α) (h : xs.head? = some r) : r ∈ xs := by
  cases xs with
  | nil => cases h
  | cons v vs =>
    have eq : v = r := Option.some.inj h
    subst r
    exact List.mem_cons_self

omit [DecidableEq α] in
theorem prefix_pos (r : α) (xs ys : List α) (i : Nat) (inside : i < xs.length) :
    position (xs ++ ys) r i = position xs r i := by
  rw [position_eq _ _ _ (by simp; omega), position_eq _ _ _ inside]
  exact List.getElem_append_left inside

omit [DecidableEq α] in
theorem suffix_pos (r : α) (xs ys : List α) (i : Nat) (lo : xs.length ≤ i)
    (hi : i < (xs ++ ys).length) : position (xs ++ ys) r i ∈ ys := by
  rw [position_eq _ _ _ hi, List.getElem_append_right lo]
  exact List.getElem_mem _

omit [DecidableEq α] in
theorem head_pos (r u : α) (done pending : List α) :
    position (done ++ u :: pending) r done.length = u := by
  rw [position_eq _ _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
  simp

theorem sorted_indices (s : State α) (stored : Stored s) (r : α) (i j : Nat)
    (le : i ≤ j) (length : j < s.order.length) : s.level (position s.order r i) ≤ s.level (position s.order r j) := by
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · subst j
    exact Nat.le_refl _
  · have inside : i < s.order.length := by omega
    have hh := List.pairwise_iff_getElem.mp stored.sorted i j
      (by simpa using inside) (by simpa using length) lt
    simpa only [position_eq _ _ _ inside, position_eq _ _ _ length, List.getElem_map] using hh

theorem seed_frontier (E : α → α → Bool) (r : α) (V : List α) (hr : r ∈ V) :
    Frontier E r V (seed r) [] [r] := by
  refine ⟨rfl,seed_stored r,rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v hv
    have eq : v = r := by simpa [seed] using hv
    exact eq.symm ▸ hr
  · funext v
    by_cases h : v = r <;> simp [seed, ParentState.first, h]
  · intro v hv different
    exact (different (by simpa [seed] using hv)).elim
  · intro v hv
    have eq : v = r := by simpa [seed] using hv
    subst v
    exact .root
  · simp
  · simp [seed]
  · intro i _ _ hi
    simp at hi

theorem step_triple (E : α → α → Bool) (r : α) (V : List α)
    (s t : State α) (done pending : List α) (u : α) (adj extra : List α)
    (h : Frontier E r V s done (u::pending)) (result : Row s t u (s.level u+1) adj extra)
    (row : ∀ v, v ∈ adj ↔ E u v = true) :
    ThreePointPrefix E r t.order (done ++ [u]).length := by
  have sLong : done.length < s.order.length := by rw [h.split]; simp
  have tLong : s.order.length ≤ t.order.length := by rw [result.order]; simp
  intro i j k hdone hij hjk hk edge missing
  have jIn : j < t.order.length := by omega
  have tPrefix : ∀ q, q < s.order.length → position t.order r q = position s.order r q := by
    intro q bound
    rw [result.order]
    exact prefix_pos r s.order extra q bound
  have tExtra : ∀ q, s.order.length ≤ q → q < t.order.length → position t.order r q ∈ extra := by
    intro q lo hi
    rw [result.order] at hi ⊢
    exact suffix_pos r _ _ q lo hi
  by_cases hi : i < done.length
  · have iIn : i < s.order.length := by omega
    have iDone : position s.order r i ∈ done := by
      rw [h.split, prefix_pos r done (u::pending) i hi]
      exact position_mem done r i hi
    rw [tPrefix i iIn] at edge missing
    have kKnown := (h.edges _ iDone _ edge).1
    have kOld : k < s.order.length := by
      apply Classical.byContradiction
      intro no
      exact ((result.new_iff _).1 (tExtra k (by omega) hk)).2 kKnown
    have jOld : j < s.order.length := by omega
    rw [tPrefix k kOld] at edge
    rw [tPrefix j jOld] at missing
    obtain ⟨q, hq, arc⟩ := h.triple i j k hi hij hjk kOld edge missing
    exact ⟨q, hq, by rw [tPrefix q (by omega),tPrefix j jOld]; exact arc⟩
  · have eq : i = done.length := by simp only [List.length_append, List.length_singleton] at hdone; omega
    subst i
    have head : position t.order r done.length = u := by
      rw [tPrefix _ sLong,h.split]
      exact head_pos r u done pending
    rw [head] at missing
    have jOld : j < s.order.length := by
      apply Classical.byContradiction
      intro no
      have incident := (row _).1 ((result.new_iff _).1 (tExtra j (by omega) jIn)).1
      rw [incident] at missing
      cases missing
    rw [tPrefix j jOld] at missing
    have vKnown := position_mem s.order r j jOld
    have root0 : position s.order r 0 = r := by
      simpa [position, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?] using
        congrArg (fun v => v.getD r) h.root
    have nonroot : position s.order r j ≠ r := by
      intro same
      have zero : 0 < s.order.length := by omega
      have equality := (List.Nodup.getD_inj jOld zero h.stored.unique).mp (same.trans root0.symm)
      omega
    obtain ⟨p,hp,incident,_,_⟩ := h.parents _ vKnown nonroot
    obtain ⟨q,hq,whereQ⟩ := position_exists done r p hp
    refine ⟨q,hq,?_⟩
    rw [tPrefix q (by omega),tPrefix j jOld]
    have atQ : position s.order r q = p := by
      rw [h.split,prefix_pos r done (u::pending) q hq]
      exact whereQ
    rw [atQ]
    exact incident

theorem step_frontier (E : α → α → Bool) (r : α) (V : List α)
    (s : State α) (done pending : List α) (u : α) (adj : List α)
    (h : Frontier E r V s done (u::pending)) (closed : Closed E V) (row : ∀ v, v ∈ adj ↔ E u v = true) :
    ∃ extra, Frontier E r V (scan u (s.level u+1) adj s) (done ++ [u]) (pending ++ extra) := by
  let t := scan u (s.level u+1) adj s
  have uOld : u ∈ s.order := by rw [h.split]; simp
  have uPending : u ∈ u :: pending := by simp
  have sLong : done.length < s.order.length := by rw [h.split]; simp
  obtain ⟨extra,result⟩ := scan_spec s h.stored u (s.level u+1) adj (h.band u uPending)
  have old : s.order ⊆ t.order := by
    intro v hv
    rw [result.order]
    exact List.mem_append_left _ hv
  have newArc (v : α) (hv : v ∈ extra) : E u v = true := (row v).1 ((result.new_iff v).1 hv).1
  have inDone (v : α) (hv : v ∈ done) : v ∈ s.order := by
    rw [h.split]
    exact List.mem_append_left _ hv
  have rootOld : r ∈ s.order := head_mem s.order r h.root
  have oldNone (v : α) (missing : v ∉ s.order) : s.parent v = none := by
    rw [h.earliest,ParentState.first]
    split
    · rfl
    · apply List.find?_eq_none.mpr
      intro p hp edge
      exact missing (h.edges p hp v edge).1
  refine ⟨extra,?_,result.stored,?_,?_,?_,?_,?_,?_,?_,?_,step_triple E r V s t done pending u adj extra h result row⟩
  · rw [result.order,h.split]
    simp [List.append_assoc]
  · rw [result.order,List.head?_append,h.root]
    rfl
  · exact (result.old r rootOld).2.trans h.rootLevel
  · intro v hv
    rw [result.order] at hv
    rcases List.mem_append.mp hv with earlier | fresh
    · exact h.inUniverse earlier
    · exact closed u (h.inUniverse uOld) v (newArc v fresh)
  · rw [←ParentState.hit_correct, ←h.earliest]
    funext v
    by_cases hr : v = r
    · subst v
      have eq : s.parent r = none := by simp [h.earliest, ParentState.first]
      exact (result.old r rootOld).1.trans (by simp [ParentState.hit,eq])
    · by_cases prior : v ∈ s.order
      · obtain ⟨p,_,_,hp,_⟩ := h.parents v prior hr
        rw [(result.old v prior).1]
        simp [ParentState.hit,hr,hp]
      · by_cases hv : v ∈ extra
        · rw [(result.added v hv).1]
          simp [ParentState.hit,hr,oldNone v prior,newArc v hv]
        · have absent : v ∉ t.order := by rw [result.order]; simp [prior,hv]
          have miss : E u v ≠ true := fun arc => hv ((result.new_iff v).2 ⟨(row v).2 arc,prior⟩)
          rw [result.outside v absent]
          simp [ParentState.hit,hr,oldNone v prior,miss]
  · intro v hv hr
    rw [result.order] at hv
    rcases List.mem_append.mp hv with hv | hw
    · obtain ⟨p,hp,arc,parent,level⟩ := h.parents v hv hr
      refine ⟨p,List.mem_append_left _ hp,arc,(result.old v hv).1.trans parent,?_⟩
      rw [(result.old v hv).2,(result.old p (inDone p hp)).2]
      exact level
    · refine ⟨u,by simp,newArc v hw,(result.added v hw).1,?_⟩
      exact (result.added v hw).2.trans (congrArg (· + 1) (result.old u uOld).2.symm)
  · intro v hv
    rw [result.order] at hv
    rcases List.mem_append.mp hv with hv | hw
    · rw [(result.old v hv).2]
      exact h.walks v hv
    · rw [(result.added v hw).2]
      exact .step (h.walks u uOld) (newArc v hw)
  · intro p hp v arc
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨hv,le⟩ := h.edges p hp v arc
      refine ⟨old hv,?_⟩
      simpa only [(result.old v hv).2,(result.old p (inDone p hp)).2] using le
    · have equal : p = u := by simpa using hp
      subst p
      have same := (result.old u uOld).2
      by_cases hv : v ∈ s.order
      · refine ⟨old hv,?_⟩
        rw [(result.old v hv).2,same]
        exact h.band u uPending v hv
      · have hx := (result.new_iff v).2 ⟨(row v).2 arc,hv⟩
        refine ⟨?_,?_⟩
        · rw [result.order]
          exact List.mem_append_right _ hx
        · rw [(result.added v hx).2,same]
          exact Nat.le_refl _
  · intro p hp v hv
    rw [result.order] at hv
    cases List.mem_append.mp hp with
    | inl pp =>
      have pOld : p ∈ s.order := by rw [h.split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ pp)
      rw [(result.old p pOld).2]
      rcases List.mem_append.mp hv with past | fresh
      · rw [(result.old v past).2]
        exact h.band p (List.mem_cons_of_mem _ pp) v past
      · rw [(result.added v fresh).2]
        obtain ⟨j,hj,pos⟩ := position_exists pending r p pp
        have indexIn : (done ++ [u]).length+j < s.order.length := by rw [h.split]; simp; omega
        have pPos : position s.order r ((done ++ [u]).length+j) = p := by
          have split : s.order = (done ++ [u]) ++ pending := by rw [h.split]; simp [List.append_assoc]
          rw [split, position_eq _ _ _ (by simp; omega), List.getElem_append_right (by omega)]
          simpa [position_eq _ _ _ hj] using pos
        have uPos : position s.order r done.length = u := by rw [h.split]; exact head_pos r u done pending
        have le := sorted_indices s h.stored r done.length ((done ++ [u]).length+j) (by simp; omega) indexIn
        rw [uPos,pPos] at le
        omega
    | inr pp =>
      rw [(result.added p pp).2]
      rcases List.mem_append.mp hv with past | fresh
      · rw [(result.old v past).2]
        have le := h.band u uPending v past
        omega
      · rw [(result.added v fresh).2]
        omega

end DynamicLexBFS.OrdinaryBFSQueueInvariant
