module

public import LNF.Reducible.InsertionStagePrefix

public section

/-! The actual insertion K sequence, partitioned at the source preorder.
The recomputation phase is strictly decreasing. Every reattachment walk of
an adopted target subtree begins at the actual source, so that whole second
phase is at or above it. Thus the first-phase takeWhile view contains EVERY
later-ranked K header, and its literal remaining suffix contains none.
These are views of existing computed lists, not alternate repair programs.
Full repair/caller reconstruction remains open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- Strictly decreasing current ranks make the literal leading rank test
complete for every qualifying member, not merely sound for its first items. -/
theorem decreasing_rank_takeWhile_mem (J : Jungle V) (source : V) (candidates : List V)
    (ordered : candidates.Pairwise (fun a b => J.pre (some b) < J.pre (some a))) (key : V) :
    key ∈ candidates.takeWhile (fun h => decide (J.pre (some source) < J.pre (some h))) ↔
      key ∈ candidates ∧ J.pre (some source) < J.pre (some key) := by
  induction candidates with
  | nil => simp
  | cons head rest ih =>
    have tailOrder := (List.pairwise_cons.mp ordered).2
    by_cases later : J.pre (some source) < J.pre (some head)
    · rw [List.takeWhile_cons_of_pos (by simpa only [decide_eq_true_eq] using later)]
      rw [List.mem_cons, ih tailOrder]
      constructor
      · rintro (same | ⟨member, rank⟩)
        · subst key
          exact ⟨List.mem_cons_self .., later⟩
        · exact ⟨List.mem_cons_of_mem _ member, rank⟩
      · rintro ⟨member, rank⟩
        rcases List.mem_cons.mp member with same | member
        · exact Or.inl same
        · exact Or.inr ⟨member, rank⟩
    · rw [List.takeWhile_cons_of_neg (by simpa only [decide_eq_true_eq] using later)]
      constructor
      · intro impossible
        exact False.elim (List.not_mem_nil impossible)
      · rintro ⟨member, rank⟩
        rcases List.mem_cons.mp member with same | member
        · subst key
          exact False.elim (later rank)
        · have below := (List.pairwise_cons.mp ordered).1 key member
          omega

omit [DecidableEq V] in
/-- After the first failed rank test, descending order places EVERY remaining
member at or above the source. The suffix is the literal dropWhile list. -/
theorem decreasing_rank_dropWhile_bound (J : Jungle V) (source : V) (candidates : List V)
    (ordered : candidates.Pairwise (fun a b => J.pre (some b) < J.pre (some a)))
    (key : V) (member : key ∈ candidates.dropWhile (fun h => decide (J.pre (some source) < J.pre (some h)))) :
    J.pre (some key) ≤ J.pre (some source) := by
  induction candidates with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons head rest ih =>
    by_cases later : J.pre (some source) < J.pre (some head)
    · rw [List.dropWhile_cons_of_pos (by simpa only [decide_eq_true_eq] using later)] at member
      exact ih (List.pairwise_cons.mp ordered).2 member
    · rw [List.dropWhile_cons_of_neg (by simpa only [decide_eq_true_eq] using later)] at member
      rcases List.mem_cons.mp member with same | member
      · subst key
        omega
      · have below := (List.pairwise_cons.mp ordered).1 key member
        omega

omit [DecidableEq V] in
/-- The ONLY real outside parent of an exact adopted target subtree is the
source, at the target itself. This follows from the reported current subtree
and actual TREE link, not a boundary-parent promise supplied by the caller. -/
theorem insertion_subtree_boundary_parent (J : Jungle V) (source target : V) (moved : List V)
    (adopted : J.realTreeEdge source target) (subtree : ∀ v, v ∈ moved ↔ J.Anc target v)
    (v p : V) (member : v ∈ moved) (parent : J.parent v = some p) (outside : p ∉ moved) :
    v = target ∧ p = source := by
  have below := (subtree v).mp member
  cases below with
  | refl => exact ⟨rfl, Option.some.inj (parent.symm.trans adopted)⟩
  | @tail previous finish history tree =>
    have same : p = previous := Option.some.inj (parent.symm.trans tree)
    have insideParent : p ∈ moved := (subtree p).mpr (same.symm ▸ history)
    exact False.elim (outside insideParent)

/-- Every member of the actual shared reattachment walk is an ancestor of
that derived source parent, hence has current preorder at most the source. -/
theorem insertion_reattachment_candidate_pre (J : Jungle V) (vertices moved : List V)
    (registered : ∀ v, v ∈ vertices) (source target : V) (adopted : J.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ J.Anc target v) (head : V)
    (member : head ∈ reattachmentCandidates J vertices moved) : J.pre (some head) ≤ J.pre (some source) := by
  obtain ⟨v, p, included, parent, outside, ancestor⟩ :=
    (reattachmentCandidates_exact J vertices moved registered head).mp member
  have same := (insertion_subtree_boundary_parent J source target moved adopted subtree v p included parent outside).2
  rw [same] at ancestor
  exact ((ancestor_iff_interval J head source).mp ancestor).1

/-- Literal leading later-ranked view of the computed recomputation list. -/
@[expose] def insertionRepairPrefix (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (vertices moved : List V) (source : V) : List V :=
  (recomputeCandidates new vertices moved (affectedSet old new headers strict types vertices moved)).takeWhile
    (fun h => decide (new.pre (some source) < new.pre (some h)))

/-- Literal remaining recomputation list followed by the actual shared walks. -/
@[expose] def insertionRepairSuffix (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (vertices moved : List V) (source : V) : List V :=
  (recomputeCandidates new vertices moved (affectedSet old new headers strict types vertices moved)).dropWhile
    (fun h => decide (new.pre (some source) < new.pre (some h))) ++ reattachmentCandidates new vertices moved

/-- Exact prefix membership in terms of the actual computed A and moved set. -/
theorem insertionRepairPrefix_mem (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (vertices moved : List V)
    (registered : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (source head : V) :
    head ∈ insertionRepairPrefix old new headers strict types vertices moved source ↔
      (head ∈ moved ∨ head ∈ affectedSet old new headers strict types vertices moved) ∧
        new.pre (some source) < new.pre (some head) := by
  rw [insertionRepairPrefix, decreasing_rank_takeWhile_mem new source _
    (recomputeCandidates_order new vertices moved _ unique) head,
    recomputeCandidates_mem new vertices moved _ registered head]

/-- The prefix contains EVERY qualifying header in the full ACTUAL K,
including the concatenated walk phase, which is proved unable to add one. -/
theorem insertionRepairPrefix_mem_candidates (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (vertices moved : List V)
    (registered : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (source target : V)
    (adopted : new.realTreeEdge source target) (subtree : ∀ v, v ∈ moved ↔ new.Anc target v) (head : V) :
    head ∈ insertionRepairPrefix old new headers strict types vertices moved source ↔
      head ∈ repairCandidates old new headers strict types vertices moved ∧ new.pre (some source) < new.pre (some head) := by
  rw [insertionRepairPrefix_mem old new headers strict types vertices moved registered unique source head]
  constructor
  · rintro ⟨selected, rank⟩
    refine ⟨(repairCandidates_mem old new headers strict types vertices moved registered head).mpr ?_, rank⟩
    exact selected.elim Or.inl (fun affected => Or.inr (Or.inl affected))
  · rintro ⟨selected, rank⟩
    rcases (repairCandidates_mem old new headers strict types vertices moved registered head).mp selected with movedMember | affected | walked
    · exact ⟨Or.inl movedMember, rank⟩
    · exact ⟨Or.inr affected, rank⟩
    · have before := insertion_reattachment_candidate_pre new vertices moved registered source target adopted subtree head walked
      omega

/-- Exact list equality, preserving source order, duplicates and both phases. -/
theorem insertionRepairPrefix_suffix (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (vertices moved : List V) (source : V) :
    repairCandidates old new headers strict types vertices moved = insertionRepairPrefix old new headers strict types vertices moved source ++ insertionRepairSuffix old new headers strict types vertices moved source := by
  unfold repairCandidates insertionRepairPrefix insertionRepairSuffix
  rw [← List.append_assoc, List.takeWhile_append_dropWhile]

/-- Every actually computed prefix header excludes the inserted source;
this discharges the earlier capture-frame condition from source data. -/
theorem insertionRepairPrefix_safe (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (vertices moved : List V)
    (registered : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (source : V) :
    ∀ head, head ∈ insertionRepairPrefix old new headers strict types vertices moved source → ¬ new.Anc head source := by
  intro head member
  exact insertion_capture_safe_of_pre new source head
    ((insertionRepairPrefix_mem old new headers strict types vertices moved registered unique source head).mp member).2

/-- EVERY header in the complete actual remaining K suffix is at or above
the source. No sorted-order or source-exclusion premise is supplied for it. -/
theorem insertionRepairSuffix_pre (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (vertices moved : List V)
    (registered : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (source target : V)
    (adopted : new.realTreeEdge source target) (subtree : ∀ v, v ∈ moved ↔ new.Anc target v) :
    ∀ head, head ∈ insertionRepairSuffix old new headers strict types vertices moved source → new.pre (some head) ≤ new.pre (some source) := by
  intro head member
  rcases List.mem_append.mp member with recomputed | walked
  · exact decreasing_rank_dropWhile_bound new source _ (recomputeCandidates_order new vertices moved _ unique) head recomputed
  · exact insertion_reattachment_candidate_pre new vertices moved registered source target adopted subtree head walked

end LNF.Reducible
