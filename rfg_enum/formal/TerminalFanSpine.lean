module
public import HubTerminalOrder
public import HamiltonianOrderGraph

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem walk_word_relation {E : V → V → Prop} {a z : V} {xs : List V}
    (walk : Walk E a xs z) : Walk (wordRelation xs z) a xs z := by
  induction walk with
  | nil => exact .nil
  | @cons a d z rest _ walk ih =>
      exact .cons (Or.inl ⟨rfl, walk_start_headD walk⟩)
        (walk_mono (fun _ _ edge => Or.inr edge) ih)

/-- A spanning walk with unique old in-neighbours determines every old
edge, not only the edges selected for that walk. -/
theorem spanning_unary_source_word_relation {E : V → V → Prop} {b z : V} {xs : List V}
    (source : Source E b) (walk : Walk E b xs z) (covers : ∀ v, v ∈ xs ++ [z])
    (unary : ∀ v p q, E p v → E q v → p = q) : E = wordRelation xs z := by
  funext p q
  apply propext
  constructor
  · intro edge
    rcases walk_incoming_edge (walk_word_relation walk) (covers q) with atRoot | incoming
    · exact False.elim (source p (atRoot ▸ edge))
    · obtain ⟨prior, _, wordEdge⟩ := incoming
      have oldEdge := word_relation_of_walk walk prior q wordEdge
      exact unary q p prior edge oldEdge ▸ wordEdge
  · exact word_relation_of_walk walk p q

theorem hub_terminal_all_shoot (vertices : FiniteListing V) {E : V → V → Prop}
    {shoot drain : V → Prop} {b : V} (acyclic : Acyclic E)
    (terminal : TwoRootTerminal (hubRelation E shoot drain) none (some b)) : ∀ v, shoot v := by
  classical
  obtain ⟨_, _, shootB⟩ := hub_terminal_old_flow vertices acyclic terminal
  obtain ⟨_, _, _, _, _, _, _, _, unary, _⟩ := hub_terminal_spine vertices acyclic terminal
  intro v
  by_cases atB : v = b
  · exact atB ▸ shootB
  · apply Classical.byContradiction
    intro notShoot
    obtain ⟨p, q, pEdge, qEdge, different⟩ :=
      terminal.ordinary (some v) (by simp) (fun eq => atB (Option.some.inj eq))
    cases p with
    | none => exact notShoot pEdge
    | some p =>
        cases q with
        | none => exact notShoot qEdge
        | some q => exact different (congrArg some (unary v p q pEdge qEdge))

def fanRelation (xs : List V) (z : V) : Option V → Option V → Prop :=
  hubRelation (wordRelation xs z) (fun _ => True) (fun v => v = z)

/-- The entire flat terminal graph is the fan on its spanning order.
There are no unaccounted old chords, missing hub shots or extra drains. -/
theorem hub_terminal_fan_relation (vertices : FiniteListing V) {E : V → V → Prop}
    {shoot drain : V → Prop} {b : V} (acyclic : Acyclic E)
    (terminal : TwoRootTerminal (hubRelation E shoot drain) none (some b)) :
    ∃ z xs, Path E b xs z ∧ (xs ++ [z]).Perm vertices.elements ∧
      hubRelation E shoot drain = fanRelation xs z := by
  obtain ⟨z, source, _, _, drainsZ, onlyDrain, _, _, unary, xs, path, covers⟩ :=
    hub_terminal_spine vertices acyclic terminal
  have oldRelation := spanning_unary_source_word_relation source (path_to_walk path) covers unary
  have allShoot := hub_terminal_all_shoot vertices acyclic terminal
  have order := (List.perm_ext_iff_of_nodup (path_vertices_nodup path) vertices.nodup).mpr
    (fun v => ⟨fun _ => vertices.complete v, fun _ => covers v⟩)
  refine ⟨z, xs, path, order, ?_⟩
  funext p q
  cases p with
  | none =>
      cases q with
      | none => rfl
      | some q => exact propext ⟨fun _ => True.intro, fun _ => allShoot q⟩
  | some p =>
      cases q with
      | none => exact propext ⟨onlyDrain p, fun eq => eq ▸ drainsZ⟩
      | some q => exact congrFun (congrFun oldRelation p) q

def ExactlyTwoPredecessors (E : V → V → Prop) (v : V) : Prop :=
  ∃ p q, E p v ∧ E q v ∧ p ≠ q ∧ ∀ r, E r v → r = p ∨ r = q

theorem exactly_two_predecessor_count (vertices : FiniteListing V) {E : V → V → Prop}
    {v : V} (two : ExactlyTwoPredecessors E v) :
    finiteCardinality ⟨incomingVertexListing vertices E v⟩ = 2 := by
  classical
  obtain ⟨p, q, pEdge, qEdge, different, only⟩ := two
  let encode := fun r : {r : V // E r v} => decide (r.val = q)
  let decode := fun tag : Bool => if tag then (⟨q, qEdge⟩ : {r : V // E r v}) else ⟨p, pEdge⟩
  have left : ∀ r, decode (encode r) = r := by
    intro r
    rcases only r.val r.property with atP | atQ
    · apply Subtype.ext
      simp [decode, encode, atP, different]
    · apply Subtype.ext
      simp [decode, encode, atQ]
  have right : ∀ tag, encode (decode tag) = tag := by
    intro tag
    cases tag <;> simp [decode, encode, different]
  exact (cardinality_bijection _ ⟨boolListing⟩ encode decode left right).trans
    (cardinality_from_listing _ boolListing)

theorem hub_terminal_ordinary_predecessors (vertices : FiniteListing V) {E : V → V → Prop}
    {shoot drain : V → Prop} {b v : V} (acyclic : Acyclic E)
    (terminal : TwoRootTerminal (hubRelation E shoot drain) none (some b)) (ordinary : v ≠ b) :
    ExactlyTwoPredecessors (hubRelation E shoot drain) (some v) := by
  obtain ⟨_, _, flow, _, _, _, _, _, unary, _⟩ := hub_terminal_spine vertices acyclic terminal
  obtain ⟨xs, walk⟩ := reach_has_walk (flow v)
  rcases walk_incoming_edge (x := v) walk (by simp) with atB | incoming
  · exact False.elim (ordinary atB)
  · obtain ⟨p, _, edge⟩ := incoming
    refine ⟨none, some p, hub_terminal_all_shoot vertices acyclic terminal v, edge, by simp, ?_⟩
    intro r incoming
    cases r with
    | none => exact Or.inl rfl
    | some q => exact Or.inr (congrArg some (unary v q p incoming edge))

theorem hub_terminal_ordinary_indegree (vertices : FiniteListing V) {E : V → V → Prop}
    {shoot drain : V → Prop} {b v : V} (acyclic : Acyclic E)
    (terminal : TwoRootTerminal (hubRelation E shoot drain) none (some b)) (ordinary : v ≠ b) :
    finiteCardinality ⟨incomingVertexListing (optionVertexListing vertices)
      (hubRelation E shoot drain) (some v)⟩ = 2 :=
  exactly_two_predecessor_count (optionVertexListing vertices)
    (hub_terminal_ordinary_predecessors vertices acyclic terminal ordinary)

end ReducibleFlow.Formal

