module
public import CoverageLift

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Header-starting paths in the return augmentation carry exactly the
standalone block's domination relation on old vertices. -/
theorem return_header_dominates_lift {E : V → V → Prop} {S : V → Prop}
    {b d w : {v // S v}} (dom : Dominates (inside E S) b.val d.val w.val) :
    Dominates (returnRelation E S b) (some b) (some d) (some w) := by
  apply dominates_iff_paths.mpr
  intro xs path
  obtain ⟨ys, original, cover, trace⟩ := return_path_no_return_expansion path
    (return_path_from_header_no_return path)
  have confined : Path (inside E S) b.val ys w.val :=
    walk_nodup_is_path (walk_inside_of_vertices (path_to_walk original) cover)
      (path_vertices_nodup original)
  have member := dominates_iff_paths.mp dom ys confined
  rw [trace] at member
  exact mem_return_trace.mp member

/-- A fresh sink cannot occur internally on a path between old vertices. -/
theorem option_sink_reach_iff {E : V → V → Prop}
    {F : Option V → Option V → Prop}
    (sink : ∀ q, ¬ F none q) (oldEdges : ∀ a b, F (some a) (some b) ↔ E a b)
    (a b : V) : Reach F (some a) (some b) ↔ Reach E a b := by
  constructor
  · intro path
    have lift : ∀ q, Reach F (some a) q → ∀ w, q = some w → Reach E a w := by
      intro q reachable
      induction reachable with
      | refl =>
          intro w same
          exact Option.some.inj same ▸ Reach.refl
      | @tail p q _ edge ih =>
          intro w same
          subst q
          cases p with
          | none => exact False.elim (sink (some w) edge)
          | some v => exact .tail (ih v rfl) ((oldEdges v w).mp edge)
    exact lift (some b) path b rfl
  · exact reach_map some (fun a b edge => (oldEdges a b).mpr edge)

theorem option_sink_reach_from_none {F : Option V → Option V → Prop}
    (sink : ∀ q, ¬ F none q) {q : Option V} (path : Reach F none q) : q = none := by
  induction path with
  | refl => rfl
  | @tail p q _ edge ih => exact False.elim (sink q (ih ▸ edge))

/-- Retain the old forward edges and all exit edges; the fresh vertex is
a sink in this forward relation. Its sole return edge is a root back edge. -/
def returnForward (E F : V → V → Prop) (S : V → Prop) :
    Option {v // S v} → Option {v // S v} → Prop
  | some a, some b => F a.val b.val
  | some a, none => ∃ w, ¬ S w ∧ E a.val w
  | none, _ => False

theorem return_header_hu {E : V → V → Prop} {S : V → Prop} {b : {v // S v}}
    (valid : HUreducible (inside E S) b.val) :
    HUreducible (returnRelation E S b) (some b) := by
  obtain ⟨F, included, acyclic, back⟩ := valid
  refine ⟨returnForward E F S, ?_, ?_, ?_⟩
  · intro a d edge
    cases a with
    | none => exact False.elim edge
    | some a =>
        cases d with
        | none => exact edge
        | some d => exact (included a.val d.val edge).2.2
  · intro a d edge path
    cases a with
    | none => exact False.elim edge
    | some a =>
        cases d with
        | none =>
            have impossible := option_sink_reach_from_none
              (F := returnForward E F S) (fun _ => id) path
            cases impossible
        | some d =>
            have oldPath := (option_sink_reach_iff
              (F := returnForward E F S)
              (E := fun u v : {v // S v} => F u.val v.val)
              (fun _ => id) (fun _ _ => Iff.rfl) d a).mp path
            exact acyclic a.val d.val edge
              (reach_map Subtype.val (fun _ _ e => e) oldPath)
  · intro a d edge omitted
    cases a with
    | none =>
        cases d with
        | none => exact False.elim edge
        | some d =>
            have same : d = b := edge
            subst d
            exact dominates_root _ (some b) none
    | some a =>
        cases d with
        | none => exact False.elim (omitted edge)
        | some d =>
            exact return_header_dominates_lift
              (back a.val d.val ⟨a.property, d.property, edge⟩ omitted)

theorem return_base_reducible {E : V → V → Prop} {S : V → Prop}
    {b : {v // S v}} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E)
    (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d)
    (outsideRoot : ¬ S h) (original : T1T2Collapse E h) :
    T1T2Collapse (returnRelation E S b) (some b) ∧
      T1T2Collapse (returnRelation E S b) none := by
  have headerValid := return_header_hu
    (hu_region_restriction (collapse_hu original) entry outsideRoot (strong h b.val))
  have successor : ∀ q, returnRelation E S b none q → q = some b := by
    intro q edge
    cases q with
    | none => exact False.elim edge
    | some q => exact congrArg some edge
  exact ⟨(finite_collapse_iff_hu (returnVertices S vertices)
      (return_vertices_complete S vertices complete)
      (return_flow (b := b) (x := b) strong blockStrong outsideRoot)).mpr headerValid,
    (finite_collapse_iff_hu (returnVertices S vertices)
      (return_vertices_complete S vertices complete)
      (return_flow_from_return blockStrong)).mpr (hu_root_successor successor headerValid)⟩

theorem return_deleted_header_sink {E : V → V → Prop} {S : V → Prop}
    (b : {v // S v}) : ∀ q,
    ¬ deleteVertex (returnRelation E S b) (some b) none q := by
  intro q edge
  cases q with
  | none => exact edge.2.2
  | some q => exact edge.2.1 (congrArg some edge.2.2)

theorem return_deleted_header_reach_iff {E : V → V → Prop} {S : V → Prop}
    (b a d : {v // S v}) :
    Reach (deleteVertex (returnRelation E S b) (some b)) (some a) (some d) ↔
      Reach (deleteVertex (inducedRelation E S) b) a d := by
  apply option_sink_reach_iff (return_deleted_header_sink b)
  intro u v
  constructor
  · rintro ⟨first, second, edge⟩
    exact ⟨fun eq => first (congrArg some eq), fun eq => second (congrArg some eq), edge⟩
  · rintro ⟨first, second, edge⟩
    exact ⟨fun eq => first (Option.some.inj eq), fun eq => second (Option.some.inj eq), edge⟩

theorem return_deleted_header_fresh_scc {E : V → V → Prop} {S : V → Prop}
    (b : {v // S v}) (q : Option {v // S v}) :
    DeletedSCC (returnRelation E S b) (some b) none q ↔ q = none := by
  constructor
  · intro member
    exact option_sink_reach_from_none (return_deleted_header_sink b) member.2.1
  · intro same
    subst q
    exact ⟨by simp, sameSCC_refl _ none⟩

/-- Every other root-deleted SCC is precisely an old standalone SCC,
on the actual subtype of block vertices. This also covers excluded roots. -/
theorem return_deleted_header_old_scc {E : V → V → Prop} {S : V → Prop}
    (b t : {v // S v}) (q : Option {v // S v}) :
    DeletedSCC (returnRelation E S b) (some b) (some t) q ↔
      ∃ a : {v // S v}, q = some a ∧ DeletedSCC (inducedRelation E S) b t a := by
  cases q with
  | none =>
      constructor
      · intro member
        have impossible := option_sink_reach_from_none (return_deleted_header_sink b) member.2.2
        cases impossible
      · rintro ⟨a, impossible, _⟩
        cases impossible
  | some a =>
      constructor
      · intro member
        exact ⟨a, rfl, fun eq => member.1 (congrArg some eq),
          (return_deleted_header_reach_iff b t a).mp member.2.1,
          (return_deleted_header_reach_iff b a t).mp member.2.2⟩
      · rintro ⟨d, same, member⟩
        have equal : a = d := Option.some.inj same
        subst d
        exact ⟨fun eq => member.1 (Option.some.inj eq),
          (return_deleted_header_reach_iff b t a).mpr member.2.1,
          (return_deleted_header_reach_iff b a t).mpr member.2.2⟩

/-- The manuscript's base corollary for genuine top-level SCCs. -/
theorem top_block_return_base {E : V → V → Prop} {h t : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (original : T1T2Collapse E h) (different : t ≠ h) :
    ∃ b : {v // DeletedSCC E h t v},
      (∀ a d, ¬ DeletedSCC E h t a → DeletedSCC E h t d → E a d → d = b.val) ∧
      T1T2Collapse (returnRelation E (DeletedSCC E h t) b) (some b) ∧
      T1T2Collapse (returnRelation E (DeletedSCC E h t) b) none ∧
      (∀ q, DeletedSCC (returnRelation E (DeletedSCC E h t) b) (some b) none q ↔ q = none) ∧
      (∀ a q, DeletedSCC (returnRelation E (DeletedSCC E h t) b) (some b) (some a) q ↔
        ∃ d, q = some d ∧ DeletedSCC (inducedRelation E (DeletedSCC E h t)) b a d) := by
  obtain ⟨k, member, _, entry, _⟩ := reducible_scc_header vertices complete
    (strong h) original different
  let b : {v // DeletedSCC E h t v} := ⟨k, member⟩
  have valid := return_base_reducible (S := DeletedSCC E h t) (b := b) (h := h)
    vertices complete entry strong
    (fun _ _ ha hd => deleted_scc_strong ha hd) (fun inside => inside.1 rfl) original
  exact ⟨b, entry, valid.1, valid.2, return_deleted_header_fresh_scc b,
    return_deleted_header_old_scc b⟩

end ReducibleFlow.Formal

