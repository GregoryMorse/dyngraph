module
public import TerminalNestedRegions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def entryReturnRelation (E : V → V → Prop) (e : V) (exits : V → Prop) :
    Option V → Option V → Prop := hubRelation E (fun v => v = e) exits

theorem entry_return_loopless {E : V → V → Prop} (loopless : Loopless E)
    (e : V) (exits : V → Prop) : Loopless (entryReturnRelation E e exits) := by
  intro v edge
  cases v with
  | none => exact edge
  | some v => exact loopless v edge

theorem entry_return_strong {E : V → V → Prop} (strong : Strong E)
    (e : V) {exits : V → Prop} (nonempty : ∃ v, exits v) :
    Strong (entryReturnRelation E e exits) := by
  obtain ⟨u, exitU⟩ := nonempty
  have enter : ∀ v, Reach (entryReturnRelation E e exits) none v := by
    intro v
    cases v with
    | none => exact .refl
    | some v =>
        exact reach_trans (reach_edge (show entryReturnRelation E e exits none (some e) from rfl))
          (reach_map some (fun _ _ edge => edge) (strong e v))
  have exit : ∀ v, Reach (entryReturnRelation E e exits) v none := by
    intro v
    cases v with
    | none => exact .refl
    | some v => exact .tail (reach_map some (fun _ _ edge => edge) (strong v u)) exitU
  exact fun p q => reach_trans (exit p) (enter q)

theorem terminal_return_old_nonroot_two (vertices : FiniteListing V) {E : V → V → Prop}
    {e b : V} (terminal : TwoRootTerminal E e b) (exits : V → Prop)
    {v : V} (notRoot : v ≠ b) : AtLeastTwoPredecessors (entryReturnRelation E e exits) (some v) := by
  classical
  by_cases atEntry : v = e
  · obtain ⟨p, edge, _⟩ := (two_root_terminal_mark_predecessors vertices terminal).1
    exact ⟨none, some p, atEntry, atEntry.symm ▸ edge, by simp⟩
  · obtain ⟨p, q, pEdge, qEdge, different⟩ := terminal.ordinary v atEntry notRoot
    exact ⟨some p, some q, pEdge, qEdge, fun eq => different (Option.some.inj eq)⟩

/-- The only initially eligible nonroot vertex in the return
augmentation is the fresh return vertex. Its predecessor is therefore
unique; multiple exit sources are ruled out without an induction hypothesis. -/
theorem terminal_return_exit_unique (vertices : FiniteListing V) {E : V → V → Prop}
    {e b : V} {exits : V → Prop} (terminal : TwoRootTerminal E e b)
    (nonempty : ∃ v, exits v) (valid : HUreducible (entryReturnRelation E e exits) (some b)) :
    ∃ u, exits u ∧ ∀ v, exits v → v = u := by
  obtain ⟨p, v, notRoot, unique⟩ := finite_hu_eligible (optionVertexListing vertices).elements
    (optionVertexListing vertices).complete (entry_return_strong terminal.strong e nonempty (some b))
    valid ⟨none, by simp⟩
  have atReturn : v = none := by
    cases v with
    | none => rfl
    | some v =>
        have notB : v ≠ b := fun eq => notRoot (congrArg some eq)
        exact False.elim (exactly_one_not_two_predecessors
          (unique_predecessor_exactly_one (entry_return_loopless terminal.loopless e exits) unique)
          (terminal_return_old_nonroot_two vertices terminal exits notB))
  subst v
  cases p with
  | none => exact False.elim unique.1
  | some p =>
      refine ⟨p, unique.1, ?_⟩
      intro v edge
      rcases unique.2.2 (some v) edge with atP | atReturn
      · exact Option.some.inj atP
      · cases atReturn

theorem entry_return_unique_predecessor {E : V → V → Prop} {e u : V} {exits : V → Prop}
    (exitU : exits u) (only : ∀ v, exits v → v = u) :
    UniquePredecessor (entryReturnRelation E e exits) (some u) none := by
  refine ⟨exitU, by simp, ?_⟩
  intro v edge
  cases v with
  | none => exact False.elim edge
  | some v => exact Or.inl (congrArg some (only v edge))

/-- A legal contraction of the unique return vertex contains the old
graph with the edge from the exit to the entry inserted. Injective
restriction transfers HU validity to that actual old-label relation. -/
theorem terminal_return_inserted_entry_hu {E : V → V → Prop} {e b u : V} {exits : V → Prop}
    (strong : Strong E) (exitU : exits u) (only : ∀ v, exits v → v = u)
    (valid : HUreducible (entryReturnRelation E e exits) (some b)) :
    HUreducible (insertEdge E u e) b := by
  let predecessor := entry_return_unique_predecessor (E := E) (e := e) exitU only
  let lift : V → Survivors (none : Option V) := fun v => ⟨some v, by simp⟩
  have mapped : ∀ v, mergeMap (some u) none predecessor.2.1 (some v) = lift v :=
    fun v => mergeMap_survivor _ _ _ (lift v)
  have removed : mergeMap (some u) none predecessor.2.1 none = lift u :=
    mergeMap_removed _ _ _
  have contracted := hu_contract_forward predecessor (lift b)
    (entry_return_strong strong e ⟨u, exitU⟩ (some b) none) valid
  apply hu_injective_pullback lift (fun _ _ eq => Option.some.inj (congrArg Subtype.val eq)) _ contracted
  intro p q edge
  rcases edge with old | new
  · exact ⟨some p, some q, old, mapped p, mapped q⟩
  · obtain ⟨atU, atE⟩ := new
    subst p
    subst q
    exact ⟨none, some e, rfl, removed, mapped e⟩

theorem terminal_inserted_entry_allowed (vertices : FiniteListing V) {E : V → V → Prop}
    {e b u : V} (terminal : TwoRootTerminal E e b)
    (valid : HUreducible (insertEdge E u e) b) : u = e ∨ E u e := by
  classical
  by_cases same : u = e
  · exact Or.inl same
  · by_cases oldEdge : E u e
    · exact Or.inr oldEdge
    · have loopless : Loopless (insertEdge E u e) := by
        intro v edge
        rcases edge with old | new
        · exact terminal.loopless v old
        · exact same (new.1.symm.trans new.2)
      have two : ∀ v, v ≠ b → AtLeastTwoPredecessors (insertEdge E u e) v := by
        intro v notB
        by_cases atEntry : v = e
        · obtain ⟨p, pEdge, _⟩ := (two_root_terminal_mark_predecessors vertices terminal).1
          refine ⟨p, u, Or.inl (atEntry.symm ▸ pEdge), Or.inr ⟨rfl, atEntry⟩, ?_⟩
          intro equal
          exact oldEdge (equal ▸ pEdge)
        · obtain ⟨p, q, pEdge, qEdge, different⟩ := terminal.ordinary v atEntry notB
          exact ⟨p, q, Or.inl pEdge, Or.inl qEdge, different⟩
      have flow : Flow (insertEdge E u e) b :=
        fun v => reach_mono (fun _ _ edge => Or.inl edge) (terminal.strong b v)
      obtain ⟨_, v, notRoot, unique⟩ := finite_hu_eligible vertices.elements vertices.complete flow valid
        ⟨e, terminal.distinct⟩
      exact False.elim (exactly_one_not_two_predecessors
        (unique_predecessor_exactly_one loopless unique) (two v notRoot))

/-- Precisely the two exit positions allowed by the terminal lemma:
the entry itself or its unique old predecessor. -/
theorem terminal_return_exit_positions (vertices : FiniteListing V) {E : V → V → Prop}
    {e b : V} {exits : V → Prop} (terminal : TwoRootTerminal E e b)
    (nonempty : ∃ v, exits v) (valid : HUreducible (entryReturnRelation E e exits) (some b)) :
    ∃ p u, E p e ∧ (∀ v, E v e → v = p) ∧ exits u ∧
      (∀ v, exits v → v = u) ∧ (u = e ∨ u = p) := by
  obtain ⟨p, edge, predecessor⟩ := (two_root_terminal_mark_predecessors vertices terminal).1
  obtain ⟨u, exitU, only⟩ := terminal_return_exit_unique vertices terminal nonempty valid
  have allowed := terminal_inserted_entry_allowed vertices terminal
    (terminal_return_inserted_entry_hu terminal.strong exitU only valid)
  exact ⟨p, u, edge, predecessor, exitU, only,
    allowed.elim Or.inl (fun old => Or.inr (predecessor u old))⟩

end ReducibleFlow.Formal

