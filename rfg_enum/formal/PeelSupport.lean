module
public import BlockQuotient
public import SCCQuotient

@[expose] public section

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

def imageSet (f : V → Q) (S : V → Prop) (q : Q) : Prop :=
  ∃ a, S a ∧ f a = q

theorem strong_image {E : V → V → Prop} {F : Q → Q → Prop} {S : V → Prop}
    (f : V → Q) (projection : ∀ a b, E a b → f a = f b ∨ F (f a) (f b))
    (strong : ∀ a b, S a → S b → Reach (inside E S) a b) :
    ∀ a b, imageSet f S a → imageSet f S b →
      Reach (inside F (imageSet f S)) a b := by
  intro a b ⟨x, hx, fx⟩ ⟨y, hy, fy⟩
  have path := strong x y hx hy
  have mapped : Reach (inside F (imageSet f S)) (f x) (f y) := by
    apply reach_map_skipping f ?_ path
    intro p q edge
    rcases projection p q edge.2.2 with same | crossed
    · exact Or.inl same
    · exact Or.inr ⟨⟨p, edge.1, rfl⟩, ⟨q, edge.2.1, rfl⟩, crossed⟩
  simpa only [fx, fy] using mapped

theorem return_reach_lift_inside {E : V → V → Prop} {S : V → Prop}
    {C : Option {w // S w} → Prop} {b a w : {q // S q}}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = b.val)
    (strong : Strong E)
    (path : Reach (inside (returnRelation E S b) C) (some a) (some w)) :
    Reach (inside E (fun v => C (returnVertex S v))) a.val w.val := by
  classical
  have lift : ∀ q, Reach (inside (returnRelation E S b) C) (some a) q →
      ∃ v, returnVertex S v = q ∧
        Reach (inside E (fun v => C (returnVertex S v))) a.val v := by
    intro q reachable
    induction reachable with
    | refl => exact ⟨a.val, return_vertex_some S a, .refl⟩
    | @tail p q _ edge ih =>
        obtain ⟨v, image, initialReach⟩ := ih
        cases p with
        | none =>
            cases q with
            | none => exact False.elim edge.2.2
            | some target =>
                have same : target = b := edge.2.2
                subst target
                have outside := return_vertex_eq_none.mp image
                obtain ⟨xs, returning, clean⟩ :=
                  exit_return_segment entry outside (strong v b.val)
                have cover : ∀ z, z ∈ xs ++ [b.val] → C (returnVertex S z) := by
                  intro z member
                  rcases (show z ∈ xs ∨ z = b.val by simpa using member) with member | eq
                  · simpa only [return_vertex_eq_none.mpr (clean z member)] using edge.1
                  · subst z
                    simpa only [return_vertex_some] using edge.2.1
                have segment := walk_to_reach
                  (walk_inside_of_vertices (path_to_walk returning) cover)
                exact ⟨b.val, return_vertex_some S b, reach_trans initialReach segment⟩
        | some source =>
            have same : v = source.val := return_vertex_eq_some.mp image
            subst v
            cases q with
            | none =>
                obtain ⟨target, outside, original⟩ := edge.2.2
                have targetImage := return_vertex_eq_none.mpr outside
                exact ⟨target, targetImage, .tail initialReach
                  ⟨by simpa only [return_vertex_some] using edge.1,
                    by simpa only [targetImage] using edge.2.1, original⟩⟩
            | some target =>
                exact ⟨target.val, return_vertex_some S target, .tail initialReach
                  ⟨by simpa only [return_vertex_some] using edge.1,
                    by simpa only [return_vertex_some] using edge.2.1, edge.2.2⟩⟩
  obtain ⟨v, image, lifted⟩ := lift (some w) path
  simpa only [return_vertex_eq_some.mp image] using lifted

/-- Lifting a path ending at the fresh return vertex retains a witness
for the actual exit edge at its end. -/
theorem return_deleted_exit_lift {E : V → V → Prop} {S : V → Prop}
    {b x d : {q // S q}}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = b.val)
    (strong : Strong E)
    (path : Reach (deleteVertex (returnRelation E S b) (some d)) (some x) none) :
    ∃ u v, S u ∧ ¬ S v ∧ E u v ∧ Reach (deleteVertex E d.val) x.val v := by
  have lift : ∀ q, Reach (deleteVertex (returnRelation E S b) (some d)) (some x) q →
      ∃ v, returnVertex S v = q ∧ Reach (deleteVertex E d.val) x.val v ∧
        (q = none → ∃ u, S u ∧ E u v) := by
    intro q reachable
    induction reachable with
    | refl => exact ⟨x.val, return_vertex_some S x, .refl, fun eq => by cases eq⟩
    | @tail p q _ edge ih =>
        obtain ⟨v, image, initialReach, _⟩ := ih
        cases p with
        | none =>
            cases q with
            | none => exact False.elim edge.2.2
            | some target =>
                have same : target = b := edge.2.2
                subst target
                have outside := return_vertex_eq_none.mp image
                have different : b ≠ d := fun eq => edge.2.1 (congrArg some eq)
                exact ⟨b.val, return_vertex_some S b,
                  reach_trans initialReach (return_segment_avoids entry strong d outside different),
                  fun eq => by cases eq⟩
        | some source =>
            have same : v = source.val := return_vertex_eq_some.mp image
            subst v
            have sourceNe : source.val ≠ d.val :=
              fun eq => edge.1 (congrArg some (Subtype.ext eq))
            cases q with
            | none =>
                obtain ⟨target, outside, original⟩ := edge.2.2
                have targetNe : target ≠ d.val := fun eq => outside (eq ▸ d.property)
                exact ⟨target, return_vertex_eq_none.mpr outside,
                  .tail initialReach ⟨sourceNe, targetNe, original⟩,
                  fun _ => ⟨source.val, source.property, original⟩⟩
            | some target =>
                have targetNe : target.val ≠ d.val :=
                  fun eq => edge.2.1 (congrArg some (Subtype.ext eq))
                exact ⟨target.val, return_vertex_some S target,
                  .tail initialReach ⟨sourceNe, targetNe, edge.2.2⟩,
                  fun eq => by cases eq⟩
  obtain ⟨v, image, reachable, exitEdge⟩ := lift none path
  obtain ⟨u, hu, edge⟩ := exitEdge rfl
  exact ⟨u, v, hu, return_vertex_eq_none.mp image, edge, reachable⟩

theorem return_external_dominates_lift {E : V → V → Prop} {S : V → Prop}
    {b x d : {q // S q}} {w : V}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = b.val) (outside : ¬ S w)
    (dom : Dominates (returnRelation E S b) (some x) (some d) none) :
    Dominates E x.val d.val w := by
  rcases dom with same | same | noPath
  · exact Or.inl (congrArg Subtype.val (Option.some.inj same))
  · cases same
  · right
    right
    intro path
    have mapped := reach_map_skipping (returnVertex S)
      (fun _ _ edge => return_deleted_projection entry d edge) path
    simp only [return_vertex_some, return_vertex_eq_none.mpr outside] at mapped
    exact noPath mapped

theorem walk_outgoing_edge {E : V → V → Prop} {a b w : V} {xs : List V}
    (walk : Walk E a xs b) (member : w ∈ xs) :
    ∃ q, q ∈ xs ++ [b] ∧ E w q := by
  induction walk with
  | nil => simp at member
  | @cons a d b xs edge tail ih =>
      rcases List.mem_cons.mp member with eq | member
      · subst w
        exact ⟨d, List.mem_cons.mpr (Or.inr (walk_start_mem tail)), edge⟩
      · obtain ⟨q, mem, edge⟩ := ih member
        exact ⟨q, List.mem_cons.mpr (Or.inr mem), edge⟩

theorem closed_walk_outgoing_edge {E : V → V → Prop} {a w : V} {xs : List V}
    (walk : Walk E a xs a) (nonempty : xs ≠ []) (member : w ∈ xs) :
    ∃ q, q ∈ xs ∧ E w q := by
  obtain ⟨q, mem, edge⟩ := walk_outgoing_edge walk member
  rcases (show q ∈ xs ∨ q = a by simpa using mem) with mem | eq
  · exact ⟨q, mem, edge⟩
  · exact ⟨q, eq ▸ walk_start_mem_of_nonempty walk nonempty, edge⟩

theorem cycle_some_member {E : V → V → Prop} {S : V → Prop} {b : {q // S q}}
    {a : Option {q // S q}} {xs : List (Option {q // S q})}
    (cycle : SimpleCycle (returnRelation E S b) a xs) :
    ∃ v, some v ∈ xs := by
  have startMem := walk_start_mem_of_nonempty cycle.walk cycle.nonempty
  cases a with
  | some a => exact ⟨a, startMem⟩
  | none =>
      obtain ⟨q, member, edge⟩ := closed_walk_outgoing_edge cycle.walk cycle.nonempty startMem
      cases q with
      | none => exact False.elim edge
      | some q => exact ⟨q, member⟩

theorem return_pure_reach {E : V → V → Prop} {S : V → Prop}
    {b a w : {q // S q}} (path : Reach (inside E S) a.val w.val) :
    Reach (deleteVertex (returnRelation E S b) none) (some a) (some w) := by
  classical
  have projected := reach_map_skipping (returnVertex S)
    (F := deleteVertex (returnRelation E S b) none)
    (fun u v (edge : inside E S u v) => Or.inr
      (show deleteVertex (returnRelation E S b) none (returnVertex S u) (returnVertex S v) from by
        simp only [returnVertex, dif_pos edge.1, dif_pos edge.2.1]
        exact ⟨by simp, by simp, edge.2.2⟩)) path
  simpa only [return_vertex_some] using projected

theorem dominator_on_inside_path {E : V → V → Prop} {S : V → Prop}
    {x d w : V} (member : S w) (path : Reach (inside E S) x w)
    (dom : Dominates E x d w) : S d := by
  obtain ⟨xs, simple⟩ := reach_has_path path
  have ambient := path_mono (fun _ _ edge => edge.2.2) simple
  have inPath := dominates_iff_paths.mp dom xs ambient
  rcases (show d ∈ xs ∨ d = w by simpa using inPath) with mem | same
  · exact walk_sources_inside (path_to_walk simple) d mem
  · exact same ▸ member

noncomputable def returnVertices (S : V → Prop) (vertices : List V) :
    List (Option {w // S w}) := none :: (subtypeVertices S vertices).map some

theorem return_vertices_complete (S : V → Prop) (vertices : List V)
    (complete : ∀ v, v ∈ vertices) : ∀ q, q ∈ returnVertices S vertices := by
  intro q
  cases q with
  | none => exact List.mem_cons_self
  | some a =>
      exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr
        ⟨a, subtypeVertices_complete vertices (fun v _ => complete v) a, rfl⟩))

/-- The first part of an exterior return reaches the old root without
touching any block vertex, including the header. -/
theorem exit_reaches_root_avoiding {E : V → V → Prop} {S : V → Prop}
    {b : {q // S q}} {h u v : V}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E) (outsideRoot : ¬ S h)
    (escape : ∀ u v, S u → ¬ S v → E u v → ∀ xs, Path E v xs b.val → h ∈ xs ++ [b.val])
    (member : S u) (outside : ¬ S v) (edge : E u v) (d : {q // S q}) :
    Reach (deleteVertex E d.val) v h := by
  obtain ⟨xs, path, clean⟩ := exit_return_segment entry outside (strong v b.val)
  obtain ⟨ps, qs, prePath, _, split, _⟩ := path_split path
    (escape u v member outside edge xs path)
  have absent : d.val ∉ ps ++ [h] := by
    intro mem
    rcases (show d.val ∈ ps ∨ d.val = h by simpa using mem) with mem | eq
    · have full : d.val ∈ xs := by rw [split]; exact List.mem_append_left qs mem
      exact clean d.val full d.property
    · exact outsideRoot (eq ▸ d.property)
  exact walk_to_reach (walk_avoiding_vertex (path_to_walk prePath) absent)

theorem return_root_dominates_exit {E : V → V → Prop} {S : V → Prop}
    {b x d : {q // S q}} {h : V}
    (entry : ∀ a v, ¬ S a → S v → E a v → v = b.val)
    (strong : Strong E) (outsideRoot : ¬ S h)
    (escape : ∀ u v, S u → ¬ S v → E u v → ∀ xs, Path E v xs b.val → h ∈ xs ++ [b.val])
    (dom : Dominates E x.val d.val h) :
    Dominates (returnRelation E S b) (some x) (some d) none := by
  rcases dom with eq | eq | noPath
  · exact Or.inl (congrArg some (Subtype.ext eq))
  · exact False.elim (outsideRoot (eq ▸ d.property))
  · right
    right
    intro path
    obtain ⟨u, v, hu, hv, edge, lifted⟩ := return_deleted_exit_lift entry strong path
    exact noPath (reach_trans lifted
      (exit_reaches_root_avoiding entry strong outsideRoot escape hu hv edge d))

theorem return_flow {E : V → V → Prop} {S : V → Prop} {b x : {q // S q}} {h : V}
    (strong : Strong E)
    (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d)
    (outsideRoot : ¬ S h) : Flow (returnRelation E S b) (some x) := by
  classical
  intro q
  cases q with
  | some w =>
      exact reach_mono (fun _ _ edge => edge.2.2)
        (return_pure_reach (b := b) (a := x) (w := w)
          (blockStrong x.val w.val x.property w.property))
  | none =>
      obtain ⟨u, v, hu, hv, edge, _⟩ := first_entry (S := fun w => ¬ S w)
        (strong x.val h) (fun outside => outside x.property) outsideRoot
      have member : S u := Classical.byContradiction hu
      let us : {q // S q} := ⟨u, member⟩
      have prefixReach : Reach (returnRelation E S b) (some x) (some us) :=
        reach_mono (fun _ _ edge => edge.2.2)
          (return_pure_reach (b := b) (a := x) (w := us)
            (blockStrong x.val u x.property member))
      exact .tail prefixReach (show returnRelation E S b (some us) none from ⟨v, hv, edge⟩)

end ReducibleFlow.Formal

