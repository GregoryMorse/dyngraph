module

public import LNF.Reducible.ClearOverlay

public section

/-! Actual affected-set construction and lost-header coverage. The inclusive
walk reads committed old headers, stops at the first new DFS ancestor, and
uses old strict ranks. Candidate coverage is derived from R1 and D2. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- Includes the first valid real header; NONE is never a vertex. -/
@[expose] def affectedChain (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (origin : V) (current : Option V) : List V :=
  match current with
  | none => []
  | some h => h :: if intervalAncestor new h origin then [] else
      match _next : headers h with
      | none => []
      | some p => affectedChain old new headers strict origin (some p)
termination_by match current with | none => 0 | some h => old.pre (some h)
decreasing_by exact strict h p _next

omit [DecidableEq V] in
theorem affectedChain_none (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (origin : V) : affectedChain old new headers strict origin none = [] := by rw [affectedChain]

omit [DecidableEq V] in
theorem affectedChain_head (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (origin h : V) : h ∈ affectedChain old new headers strict origin (some h) := by
  rw [affectedChain]
  exact List.mem_cons_self

omit [DecidableEq V] in
theorem affectedChain_stop (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (origin h : V) (ancestor : intervalAncestor new h origin) :
    affectedChain old new headers strict origin (some h) = [h] := by
  rw [affectedChain]
  simp only [if_pos ancestor]

omit [DecidableEq V] in
theorem affectedChain_step (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (origin h p : V) (invalid : ¬ intervalAncestor new h origin) (link : headers h = some p) :
    affectedChain old new headers strict origin (some h) = h :: affectedChain old new headers strict origin (some p) := by
  rw [affectedChain]
  simp only [if_neg invalid]
  rw [link]

omit [DecidableEq V] in
theorem affectedChain_end (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (origin h : V) (invalid : ¬ intervalAncestor new h origin) (terminal : headers h = none) :
    affectedChain old new headers strict origin (some h) = [h] := by
  rw [affectedChain]
  simp only [if_neg invalid]
  rw [terminal]

inductive AffectedRun (new : Jungle V) (headers : V → Option V) (origin : V) : Option V → List V → Prop where
  | empty : AffectedRun new headers origin none []
  | stop {h : V} : intervalAncestor new h origin → AffectedRun new headers origin (some h) [h]
  | step {h : V} {rest : List V} : ¬ intervalAncestor new h origin →
      AffectedRun new headers origin (headers h) rest → AffectedRun new headers origin (some h) (h :: rest)

omit [DecidableEq V] in
theorem affectedChain_run (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (origin : V) (current : Option V) :
    AffectedRun new headers origin current (affectedChain old new headers strict origin current) := by
  cases current with
  | none => rw [affectedChain_none]; exact AffectedRun.empty
  | some h =>
    by_cases ancestor : intervalAncestor new h origin
    · rw [affectedChain_stop old new headers strict origin h ancestor]
      exact AffectedRun.stop ancestor
    · cases link : headers h with
      | none =>
        rw [affectedChain_end old new headers strict origin h ancestor link]
        apply AffectedRun.step ancestor
        rw [link]
        exact AffectedRun.empty
      | some p =>
        rw [affectedChain_step old new headers strict origin h p ancestor link]
        apply AffectedRun.step ancestor
        rw [link]
        exact affectedChain_run old new headers strict origin (some p)
termination_by match current with | none => 0 | some h => old.pre (some h)
decreasing_by exact strict h p link

omit [DecidableEq V] in
/-- Every element visited from h is a committed header ancestor of h. -/
theorem affectedChain_members (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (origin h k : V) (included : k ∈ affectedChain old new headers strict origin (some h)) :
    Reach (HeaderEdge headers) k h := by
  by_cases ancestor : intervalAncestor new h origin
  · rw [affectedChain_stop old new headers strict origin h ancestor] at included
    have same : k = h := List.mem_singleton.mp included
    subst k
    exact Reach.refl
  · cases link : headers h with
    | none =>
      rw [affectedChain_end old new headers strict origin h ancestor link] at included
      have same : k = h := List.mem_singleton.mp included
      subst k
      exact Reach.refl
    | some p =>
      rw [affectedChain_step old new headers strict origin h p ancestor link] at included
      rcases List.mem_cons.mp included with same | before
      · subst k; exact Reach.refl
      · exact Reach.tail (affectedChain_members old new headers strict origin p k before) link
termination_by old.pre (some h)
decreasing_by exact strict h p link

omit [DecidableEq V] in
theorem affectedChain_nodup (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (origin : V) (current : Option V) : (affectedChain old new headers strict origin current).Nodup := by
  cases current with
  | none => rw [affectedChain_none]; exact List.nodup_nil
  | some h =>
    by_cases ancestor : intervalAncestor new h origin
    · rw [affectedChain_stop old new headers strict origin h ancestor]
      simp
    · cases link : headers h with
      | none => rw [affectedChain_end old new headers strict origin h ancestor link]; simp
      | some p =>
        rw [affectedChain_step old new headers strict origin h p ancestor link]
        apply List.nodup_cons.mpr
        refine ⟨?_, affectedChain_nodup old new headers strict origin (some p)⟩
        intro repeated
        have history := affectedChain_members old new headers strict origin p h repeated
        have order := header_reach_pre old headers (fun p v edge => strict v p edge) history
        have smaller := strict h p link
        omega
termination_by match current with | none => 0 | some h => old.pre (some h)
decreasing_by exact strict h p link

@[expose] def affectedFor (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (v : V) : List V :=
  (if types v = .reducible then [v] else []) ++ affectedChain old new headers strict v (headers v)

/-- The registry filter implements finite set union, independently of moved iteration order. -/
@[expose] def affectedSet (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (vertices moved : List V) : List V :=
  vertices.filter (fun h => decide (h ∈ moved.flatMap (affectedFor old new headers strict types)))

theorem affectedSet_mem (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (vertices moved : List V) (registered : ∀ v, v ∈ vertices) (h : V) :
    h ∈ affectedSet old new headers strict types vertices moved ↔
      ∃ v, v ∈ moved ∧ ((types v = .reducible ∧ h = v) ∨
        h ∈ affectedChain old new headers strict v (headers v)) := by
  simp [affectedSet, registered h, List.mem_flatMap, affectedFor, List.mem_append, and_or_left]

theorem affectedSet_nodup (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (vertices moved : List V) (unique : vertices.Nodup) :
    (affectedSet old new headers strict types vertices moved).Nodup := unique.filter _

theorem affectedSet_order_independent (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (types : V → LoopType) (vertices moved other : List V) (same : ∀ v, v ∈ moved ↔ v ∈ other) :
    affectedSet old new headers strict types vertices moved = affectedSet old new headers strict types vertices other := by
  apply List.filter_congr
  intro h _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.mem_flatMap]
  exact ⟨fun ⟨v, included, visited⟩ => ⟨v, (same v).mp included, visited⟩,
    fun ⟨v, included, visited⟩ => ⟨v, (same v).mpr included, visited⟩⟩

omit [DecidableEq V] in
theorem header_reach_step (headers : V → Option V) (h v : V)
    (different : h ≠ v) (history : Reach (HeaderEdge headers) h v) :
    ∃ p, headers v = some p ∧ Reach (HeaderEdge headers) h p := by
  cases history with
  | refl => exact False.elim (different rfl)
  | @tail p _ before link => exact ⟨p, link, before⟩

/-- A walk reaches a requested header or stops below it at a new DFS ancestor. -/
theorem affectedChain_covers_or_stops (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (origin h current : V) (history : Reach (HeaderEdge headers) h current) :
    h ∈ affectedChain old new headers strict origin (some current) ∨
      ∃ stop, new.Anc stop origin ∧ Reach (HeaderEdge headers) h stop ∧
        Reach (HeaderEdge headers) stop current ∧ stop ≠ h := by
  by_cases same : h = current
  · subst current; exact Or.inl (affectedChain_head old new headers strict origin h)
  · by_cases ancestor : intervalAncestor new current origin
    · exact Or.inr ⟨current, (ancestor_iff_interval new current origin).mpr ancestor,
        history, Reach.refl, Ne.symm same⟩
    · obtain ⟨p, link, before⟩ := header_reach_step headers h current same history
      rcases affectedChain_covers_or_stops old new headers strict origin h p before with visited | ⟨stop, valid, first, second, different⟩
      · rw [affectedChain_step old new headers strict origin current p ancestor link]
        exact Or.inl (List.mem_cons_of_mem current visited)
      · exact Or.inr ⟨stop, valid, first, Reach.tail second link, different⟩
termination_by old.pre (some current)
decreasing_by exact strict _ p link

omit [DecidableEq V] in
theorem header_reach_ancestor (old : Jungle V) (headers : V → Option V)
    (links : ∀ v p, headers v = some p → old.Anc p v) {h v : V}
    (history : Reach (HeaderEdge headers) h v) : old.Anc h v := by
  induction history with
  | refl => exact ancestor_refl old h
  | @tail p v _ edge ih => exact ancestor_trans ih (links v p edge)

/-- Premature valid stops are moved vertices whose own affected walks resume coverage. -/
theorem lost_header_affected (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (links : ∀ v p, headers v = some p → old.Anc p v) (types : V → LoopType)
    (vertices moved : List V) (registered : ∀ v, v ∈ vertices)
    (region : SubtreeRegion old new (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.parent v = new.parent v)
    (h v : V) (history : Reach (HeaderEdge headers) h v) (lost : ¬ new.Anc h v) :
    h ∈ affectedSet old new headers strict types vertices moved := by
  have included : v ∈ moved := by
    by_cases movedV : v ∈ moved
    · exact movedV
    · exact False.elim (lost ((outside_moved_ancestry_iff old new (fun w => w ∈ moved)
        region parents h v movedV).mp (header_reach_ancestor old headers links history)))
  cases history with
  | refl => exact False.elim (lost (ancestor_refl new h))
  | @tail p _ before link =>
    rcases affectedChain_covers_or_stops old new headers strict v h p before with visited | ⟨stop, valid, first, second, _⟩
    · apply (affectedSet_mem old new headers strict types vertices moved registered h).mpr
      refine ⟨v, included, Or.inr ?_⟩
      rwa [link]
    · have stopLost : ¬ new.Anc h stop := fun ancestor => lost (ancestor_trans ancestor valid)
      exact lost_header_affected old new headers strict links types vertices moved registered region parents h stop first stopLost
termination_by old.pre (some v)
decreasing_by
  have bound := header_reach_pre old headers (fun p v edge => strict v p edge) second
  have smaller := strict v p link
  omega

/-- R1's actual captured back-edge chain supplies the coverage premise. -/
theorem maintained_lost_back_affected (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (new : Jungle V) (moved : List V)
    (region : SubtreeRegion I.jungle new (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → I.jungle.parent v = new.parent v) (z h : V)
    (edge : I.edge z h = true) (back : staticBack I z h = true) (lost : ¬ new.Anc h z) :
    h ∈ affectedSet I.jungle new state.headers (maintained_strict_headers I registered unique state forest)
      state.types I.vertices moved := by
  have links := (forest_exact_dominance_nested I registered unique state forest).ancestry
  obtain ⟨result, success, headers, _⟩ := forest
  have processed : h ∈ (reversePreorder I).reverse :=
    List.mem_reverse.mpr ((reversePreorder_registered I h).mpr (registered h))
  have history := collapse_back_members I registered unique success h processed z edge back
  rw [← headers] at history
  exact lost_header_affected I.jungle new state.headers _ links state.types I.vertices moved registered region parents h z history lost

end LNF.Reducible