module
public import FlatGrammarBijection

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Attach a genuinely fresh return vertex (`none`) at `u`, with its
sole outgoing edge to the old root `h`. -/
def attachReturn (E : V → V → Prop) (u h : V) : Option V → Option V → Prop
  | some a, some b => E a b
  | some a, none => a = u
  | none, some b => b = h
  | none, none => False

theorem attach_old_reach {E : V → V → Prop} {u h a b : V} (path : Reach E a b) :
    Reach (attachReturn E u h) (some a) (some b) :=
  reach_map some (fun _ _ edge => edge) path

theorem attach_return_strong {E : V → V → Prop} {u h : V} (strong : Strong E) :
    Strong (attachReturn E u h) := by
  intro a b
  cases a with
  | none =>
    cases b with
    | none => exact .refl
    | some b =>
        exact reach_trans (reach_edge (show attachReturn E u h none (some h) from rfl))
          (attach_old_reach (strong h b))
  | some a =>
    cases b with
    | none => exact .tail (attach_old_reach (strong a u)) rfl
    | some b => exact attach_old_reach (strong a b)

theorem attach_old_deleted_reach {E : V → V → Prop} {u h x a b : V}
    (path : Reach (deleteVertex E x) a b) :
    Reach (deleteVertex (attachReturn E u h) (some x)) (some a) (some b) :=
  reach_map some (fun _ _ edge => ⟨fun same => edge.1 (Option.some.inj same),
    fun same => edge.2.1 (Option.some.inj same), edge.2.2⟩) path

/-- Starting at the old root, the new return edge can only reset a walk
to that same root. It cannot create a new old-root reachability witness,
even after any old vertex is deleted. -/
theorem attach_root_deleted_projection {E : V → V → Prop} {u h x v : V}
    (path : Reach (deleteVertex (attachReturn E u h) (some x)) (some h) (some v)) :
    Reach (deleteVertex E x) h v := by
  have helper : ∀ z, Reach (deleteVertex (attachReturn E u h) (some x)) (some h) z →
      ∀ w, z = some w → Reach (deleteVertex E x) h w := by
    intro z walk
    induction walk with
    | refl =>
      intro w same
      cases Option.some.inj same
      exact .refl
    | @tail a b _ edge ih =>
      intro w same
      cases b with
      | none => cases same
      | some b =>
        have bw := Option.some.inj same
        subst w
        cases a with
        | none =>
          have bh : b = h := edge.2.2
          subst b
          exact .refl
        | some a =>
          exact .tail (ih a rfl) ⟨fun eq => edge.1 (congrArg some eq),
            fun eq => edge.2.1 (congrArg some eq), edge.2.2⟩
  exact helper (some v) path v rfl

theorem attach_old_dominates_iff {E : V → V → Prop} {u h x v : V} :
    Dominates (attachReturn E u h) (some h) (some x) (some v) ↔ Dominates E h x v := by
  constructor
  · intro dom
    rcases dom with root | self | absent
    · exact Or.inl (Option.some.inj root)
    · exact Or.inr (Or.inl (Option.some.inj self))
    · exact Or.inr (Or.inr (fun path => absent (attach_old_deleted_reach path)))
  · intro dom
    rcases dom with root | self | absent
    · exact Or.inl (congrArg some root)
    · exact Or.inr (Or.inl (congrArg some self))
    · exact Or.inr (Or.inr (fun path => absent (attach_root_deleted_projection path)))

theorem attach_new_dominates_iff {E : V → V → Prop} {u h x : V} :
    Dominates (attachReturn E u h) (some h) (some x) none ↔ Dominates E h x u := by
  constructor
  · intro dom
    by_cases same : x = u
    · subst x
      exact dominates_self E h u
    · have oldDom := dominates_of_avoiding_suffix dom (by intro eq; cases eq)
        (reach_edge (show deleteVertex (attachReturn E u h) (some x) (some u) none from
          ⟨fun eq => same (Option.some.inj eq).symm, (by intro eq; cases eq), rfl⟩))
      exact attach_old_dominates_iff.mp oldDom
  · intro dom
    have predecessor : UniquePredecessor (attachReturn E u h) (some u) none := by
      refine ⟨rfl, (by intro eq; cases eq), ?_⟩
      intro a edge
      cases a with
      | none => exact False.elim edge
      | some a => exact Or.inl (congrArg some edge)
    exact dominates_trans (attach_old_dominates_iff.mpr dom)
      (unique_predecessor_dominates predecessor (by intro eq; cases eq))

theorem attach_fresh_not_old_dominator {E : V → V → Prop} {u h v : V}
    (flow : Flow E h) : ¬ Dominates (attachReturn E u h) (some h) none (some v) := by
  intro dom
  rcases dom with root | self | absent
  · cases root
  · cases self
  · apply absent
    exact reach_map some (fun _ _ edge => ⟨(by intro eq; cases eq), (by intro eq; cases eq), edge⟩) (flow v)

theorem attach_deleted_root_old_projection {E : V → V → Prop} {u h a b : V}
    (path : Reach (deleteVertex (attachReturn E u h) (some h)) (some a) (some b)) :
    Reach (deleteVertex E h) a b := by
  have helper : ∀ z, Reach (deleteVertex (attachReturn E u h) (some h)) (some a) z →
      ∀ w, z = some w → Reach (deleteVertex E h) a w := by
    intro z walk
    induction walk with
    | refl =>
      intro w same
      cases Option.some.inj same
      exact .refl
    | @tail p q _ edge ih =>
      intro w same
      cases q with
      | none => cases same
      | some q =>
        have qw := Option.some.inj same
        subst w
        cases p with
        | none => exact False.elim (edge.2.1 (congrArg some edge.2.2))
        | some p => exact .tail (ih p rfl) ⟨fun eq => edge.1 (congrArg some eq),
            fun eq => edge.2.1 (congrArg some eq), edge.2.2⟩
  exact helper (some b) path b rfl

theorem attach_return_flat {E : V → V → Prop} {u h : V}
    (flat : Acyclic (deleteVertex E h)) :
    Acyclic (deleteVertex (attachReturn E u h) (some h)) := by
  intro a b edge back
  cases a with
  | none =>
    cases b with
    | none => exact False.elim edge.2.2
    | some b => exact edge.2.1 (congrArg some edge.2.2)
  | some a =>
    cases b with
    | none =>
      have noIncoming : ∀ v, ¬ (fun p q => deleteVertex (attachReturn E u h) (some h) q p) v none := by
        intro v e
        cases v with
        | none => exact False.elim e.2.2
        | some v => exact e.2.1 (congrArg some e.2.2)
      have impossible := reach_to_vertex_without_incoming noIncoming (reach_reverse back)
      cases impossible
    | some b =>
      exact flat a b ⟨fun eq => edge.1 (congrArg some eq),
        fun eq => edge.2.1 (congrArg some eq), edge.2.2⟩ (attach_deleted_root_old_projection back)

def attachReturnVertices (vertices : List V) : List (Option V) := none :: vertices.map some

theorem attach_return_vertices_complete (vertices : List V) (complete : ∀ v, v ∈ vertices) :
    ∀ v, v ∈ attachReturnVertices vertices := by
  intro v
  cases v with
  | none => exact List.mem_cons_self
  | some v => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, complete v, rfl⟩)

end ReducibleFlow.Formal

