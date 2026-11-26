module
public import Detour

@[expose] public section

/-! The fresh return vertex is `none`; every other vertex is an actual
member of the common-entry block. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u}

def returnRelation (E : V → V → Prop) (S : V → Prop) (b : {w // S w}) :
    Option {w // S w} → Option {w // S w} → Prop
  | some a, some d => E a.val d.val
  | some a, none => ∃ w, ¬ S w ∧ E a.val w
  | none, some d => d = b
  | none, none => False

noncomputable def returnVertex (S : V → Prop) (a : V) : Option {w // S w} := by
  classical
  exact if h : S a then some ⟨a, h⟩ else none

theorem return_vertex_some (S : V → Prop) (a : {w // S w}) :
    returnVertex S a.val = some a := by
  classical
  simp [returnVertex, a.property]

theorem return_vertex_eq_some {S : V → Prop} {a : V} {d : {w // S w}} :
    returnVertex S a = some d ↔ a = d.val := by
  classical
  by_cases member : S a
  · simp only [returnVertex, dif_pos member, Option.some.injEq]
    exact ⟨congrArg Subtype.val, fun eq => Subtype.ext eq⟩
  · have different : a ≠ d.val := fun eq => member (eq ▸ d.property)
    simp [returnVertex, member, different]

theorem return_vertex_eq_none {S : V → Prop} {a : V} :
    returnVertex S a = none ↔ ¬ S a := by
  classical
  by_cases member : S a <;> simp [returnVertex, member]

theorem reach_map_skipping {A : Type u} {B : Type v}
    {E : A → A → Prop} {F : B → B → Prop} (f : A → B)
    (step : ∀ a b, E a b → f a = f b ∨ F (f a) (f b))
    {a b : A} (reachable : Reach E a b) : Reach F (f a) (f b) := by
  induction reachable with
  | refl => exact .refl
  | @tail p q _ edge ih =>
      rcases step p q edge with eq | newEdge
      · simpa only [eq] using ih
      · exact .tail ih newEdge

theorem return_edge_projection {E : V → V → Prop} {S : V → Prop}
    {b : {w // S w}}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    {a d : V} (edge : E a d) :
    returnVertex S a = returnVertex S d ∨
      returnRelation E S b (returnVertex S a) (returnVertex S d) := by
  classical
  by_cases ha : S a <;> by_cases hd : S d
  · right
    simpa [returnVertex, ha, hd, returnRelation] using edge
  · right
    simpa [returnVertex, ha, hd, returnRelation] using Exists.intro d ⟨hd, edge⟩
  · right
    have eq : (⟨d, hd⟩ : {w // S w}) = b :=
      Subtype.ext (entry a d ha hd edge)
    simpa [returnVertex, ha, hd, returnRelation] using eq
  · left
    simp [returnVertex, ha, hd]

theorem return_deleted_projection {E : V → V → Prop} {S : V → Prop}
    {b : {w // S w}}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (d : {w // S w}) {a w : V} (edge : deleteVertex E d.val a w) :
    returnVertex S a = returnVertex S w ∨
      deleteVertex (returnRelation E S b) (some d)
        (returnVertex S a) (returnVertex S w) := by
  rcases return_edge_projection entry edge.2.2 with eq | projected
  · exact Or.inl eq
  · exact Or.inr ⟨fun eq => edge.1 (return_vertex_eq_some.mp eq),
      fun eq => edge.2.1 (return_vertex_eq_some.mp eq), projected⟩

theorem return_deleted_reach_projection {E : V → V → Prop} {S : V → Prop}
    {b : {w // S w}}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (d a w : {q // S q}) (reachable : Reach (deleteVertex E d.val) a.val w.val) :
    Reach (deleteVertex (returnRelation E S b) (some d)) (some a) (some w) := by
  simpa only [return_vertex_some] using
    reach_map_skipping (returnVertex S)
      (fun _ _ edge => return_deleted_projection entry d edge) reachable

theorem return_segment_avoids {E : V → V → Prop} {S : V → Prop}
    {b : {w // S w}}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E) (d : {w // S w}) {a : V}
    (outside : ¬ S a) (different : b ≠ d) :
    Reach (deleteVertex E d.val) a b.val := by
  obtain ⟨xs, path, clean⟩ := exit_return_segment entry outside (strong a b.val)
  have absent : d.val ∉ xs ++ [b.val] := by
    intro mem
    rcases (show d.val ∈ xs ∨ d.val = b.val by simpa using mem) with mem | eq
    · exact clean d.val mem d.property
    · exact different (Subtype.ext eq.symm)
  exact walk_to_reach (walk_avoiding_vertex (path_to_walk path) absent)

theorem return_deleted_reach_lift {E : V → V → Prop} {S : V → Prop}
    {b : {w // S w}}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E) (d a w : {q // S q})
    (reachable : Reach (deleteVertex (returnRelation E S b) (some d))
      (some a) (some w)) : Reach (deleteVertex E d.val) a.val w.val := by
  have lift : ∀ q, Reach (deleteVertex (returnRelation E S b) (some d))
      (some a) q → ∃ v, returnVertex S v = q ∧
      Reach (deleteVertex E d.val) a.val v := by
    intro q path
    induction path with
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
                have different : b ≠ d := fun eq => edge.2.1 (congrArg some eq)
                exact ⟨b.val, return_vertex_some S b,
                  reach_trans initialReach (return_segment_avoids entry strong d outside different)⟩
        | some source =>
            have same : v = source.val := return_vertex_eq_some.mp image
            subst v
            have sourceNe : source.val ≠ d.val :=
              fun eq => edge.1 (congrArg some (Subtype.ext eq))
            cases q with
            | none =>
                obtain ⟨target, outside, original⟩ := edge.2.2
                have targetNe : target ≠ d.val :=
                  fun eq => outside (eq ▸ d.property)
                exact ⟨target, return_vertex_eq_none.mpr outside,
                  .tail initialReach ⟨sourceNe, targetNe, original⟩⟩
            | some target =>
                have targetNe : target.val ≠ d.val :=
                  fun eq => edge.2.1 (congrArg some (Subtype.ext eq))
                exact ⟨target.val, return_vertex_some S target,
                  .tail initialReach ⟨sourceNe, targetNe, edge.2.2⟩⟩
  obtain ⟨v, image, path⟩ := lift (some w) reachable
  simpa only [return_vertex_eq_some.mp image] using path

theorem return_deleted_reach_iff {E : V → V → Prop} {S : V → Prop}
    {b : {w // S w}}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E) (d a w : {q // S q}) :
    Reach (deleteVertex E d.val) a.val w.val ↔
      Reach (deleteVertex (returnRelation E S b) (some d)) (some a) (some w) :=
  ⟨return_deleted_reach_projection entry d a w,
    return_deleted_reach_lift entry strong d a w⟩

/-- Exact domination transfer, including both endpoint cases. -/
theorem return_dominates_iff {E : V → V → Prop} {S : V → Prop}
    {b : {w // S w}}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E) (x d w : {q // S q}) :
    Dominates E x.val d.val w.val ↔
      Dominates (returnRelation E S b) (some x) (some d) (some w) := by
  have rootEq : d.val = x.val ↔ (some d : Option {q // S q}) = some x :=
    ⟨fun eq => congrArg some (Subtype.ext eq), fun eq =>
      congrArg Subtype.val (Option.some.inj eq)⟩
  have targetEq : d.val = w.val ↔ (some d : Option {q // S q}) = some w :=
    ⟨fun eq => congrArg some (Subtype.ext eq), fun eq =>
      congrArg Subtype.val (Option.some.inj eq)⟩
  exact or_congr rootEq (or_congr targetEq (not_congr
    (return_deleted_reach_iff entry strong d x w)))

theorem return_path_contains_iff {E : V → V → Prop} {S : V → Prop}
    {b : {w // S w}}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E) (x d w : {q // S q}) :
    (∀ xs, Path E x.val xs w.val → d.val ∈ xs ++ [w.val]) ↔
      (∀ xs, Path (returnRelation E S b) (some x) xs (some w) →
        some d ∈ xs ++ [some w]) :=
  dominates_iff_paths.symm.trans ((return_dominates_iff entry strong x d w).trans
    dominates_iff_paths)

noncomputable def blockTrace (S : V → Prop) (xs : List V) : List V := by
  classical
  exact xs.filter (fun a => decide (S a))

def returnTrace {S : V → Prop} (xs : List (Option {w // S w})) : List V :=
  xs.filterMap (fun q => q.map Subtype.val)

theorem block_trace_cons (S : V → Prop) (a : V) (xs : List V) :
    blockTrace S (a :: xs) =
      (returnVertex S a).toList.map Subtype.val ++ blockTrace S xs := by
  classical
  by_cases member : S a <;> simp [blockTrace, returnVertex, member]

theorem return_trace_cons {S : V → Prop} (a : Option {w // S w})
    (xs : List (Option {w // S w})) :
    returnTrace (a :: xs) = a.toList.map Subtype.val ++ returnTrace xs := by
  cases a <;> simp [returnTrace]

theorem trace_projection_singleton (S : V → Prop) (a : V) :
    returnTrace [returnVertex S a] = blockTrace S [a] := by
  classical
  by_cases member : S a <;> simp [returnTrace, blockTrace, returnVertex, member]

/-- Compression of walks deletes only outside-to-outside steps. -/
theorem return_walk_compression {E : V → V → Prop} {S : V → Prop}
    {b : {w // S w}}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    {a w : V} {xs : List V} (walk : Walk E a xs w) :
    ∃ ys, Walk (returnRelation E S b) (returnVertex S a) ys (returnVertex S w) ∧
      returnTrace (ys ++ [returnVertex S w]) = blockTrace S (xs ++ [w]) := by
  classical
  induction walk with
  | nil => exact ⟨[], .nil, trace_projection_singleton S _⟩
  | @cons a d w xs edge _ ih =>
      obtain ⟨ys, tail, trace⟩ := ih
      by_cases ha : S a <;> by_cases hd : S d
      · have projected : returnRelation E S b (returnVertex S a) (returnVertex S d) := by
          simpa [returnVertex, ha, hd, returnRelation] using edge
        refine ⟨returnVertex S a :: ys, .cons projected tail, ?_⟩
        simp only [List.cons_append, return_trace_cons, block_trace_cons, trace]
      · have projected : returnRelation E S b (returnVertex S a) (returnVertex S d) := by
          simpa [returnVertex, ha, hd, returnRelation] using Exists.intro d ⟨hd, edge⟩
        refine ⟨returnVertex S a :: ys, .cons projected tail, ?_⟩
        simp only [List.cons_append, return_trace_cons, block_trace_cons, trace]
      · have projected : returnRelation E S b (returnVertex S a) (returnVertex S d) := by
          have eq : (⟨d, hd⟩ : {w // S w}) = b := Subtype.ext (entry a d ha hd edge)
          simpa [returnVertex, ha, hd, returnRelation] using eq
        refine ⟨returnVertex S a :: ys, .cons projected tail, ?_⟩
        simp only [List.cons_append, return_trace_cons, block_trace_cons, trace]
      · have same : returnVertex S a = returnVertex S d := by simp [returnVertex, ha, hd]
        refine ⟨ys, same ▸ tail, ?_⟩
        simpa [blockTrace, ha] using trace

theorem mem_return_trace {S : V → Prop} {a : {w // S w}}
    {xs : List (Option {w // S w})} :
    a.val ∈ returnTrace xs ↔ some a ∈ xs := by
  simp only [returnTrace, List.mem_filterMap]
  constructor
  · rintro ⟨q, member, eq⟩
    cases q with
    | none => simp at eq
    | some d =>
        have same : d = a := Subtype.ext (Option.some.inj eq)
        simpa only [same] using member
  · intro member
    exact ⟨some a, member, rfl⟩

theorem return_path_from_header_no_return {E : V → V → Prop} {S : V → Prop}
    {b w : {q // S q}} {xs : List (Option {q // S q})}
    (path : Path (returnRelation E S b) (some b) xs (some w)) :
    none ∉ xs ++ [some w] := by
  have entry : ∀ a d, ¬ (a ≠ none) → d ≠ none → returnRelation E S b a d →
      d = some b := by
    intro a d outside _ edge
    have same : a = none := Classical.byContradiction outside
    subst a
    cases d with
    | none => exact False.elim edge
    | some d => exact congrArg some edge
  have confined := path_inside_common_entry entry path (by simp)
  intro member
  rcases (show none ∈ xs ∨ none = some w by simpa using member) with member | impossible
  · exact walk_sources_inside (path_to_walk confined) none member rfl
  · cases impossible

/-- A return walk with no repeated block vertex is automatically a simple
path: a second visit to the return vertex would repeat the header. -/
theorem return_walk_nodup_trace {E : V → V → Prop} {S : V → Prop}
    {b w : {q // S q}} {a : Option {q // S q}} {xs : List (Option {q // S q})}
    (walk : Walk (returnRelation E S b) a xs (some w))
    (nd : (returnTrace (xs ++ [some w])).Nodup) :
    Path (returnRelation E S b) a xs (some w) := by
  generalize endEq : some w = q at walk nd ⊢
  induction walk with
  | nil => exact .nil
  | @cons a d c xs edge _ ih =>
      cases a with
      | some a =>
          have split : a.val ∉ returnTrace (xs ++ [c]) ∧
              (returnTrace (xs ++ [c])).Nodup := by
            change (a.val :: returnTrace (xs ++ [c])).Nodup at nd
            exact List.nodup_cons.mp nd
          have fresh : some a ∉ xs ++ [c] :=
            fun member => split.1 (mem_return_trace.mpr member)
          exact .cons edge (ih endEq split.2) fresh
      | none =>
          cases d with
          | none => exact False.elim edge
          | some d =>
              have same : d = b := edge
              subst d
              have tailNd : (returnTrace (xs ++ [c])).Nodup := by
                simpa [returnTrace] using nd
              have tail := ih endEq tailNd
              have tailSome : Path (returnRelation E S b) (some b) xs (some w) := by
                simpa only [← endEq] using tail
              have fresh : none ∉ xs ++ [c] := by
                simpa only [← endEq] using return_path_from_header_no_return tailSome
              exact .cons (show returnRelation E S b none (some b) from rfl) tail fresh

/-- The forward path transport preserves the complete ordered sequence
of block vertices, endpoints included. -/
theorem return_path_compression {E : V → V → Prop} {S : V → Prop}
    {b a w : {q // S q}}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = b.val)
    {xs : List V} (path : Path E a.val xs w.val) :
    ∃ ys, Path (returnRelation E S b) (some a) ys (some w) ∧
      returnTrace (ys ++ [some w]) = blockTrace S (xs ++ [w.val]) := by
  obtain ⟨ys, walk, trace⟩ := return_walk_compression entry (path_to_walk path)
  simp only [return_vertex_some] at walk trace
  have nd : (returnTrace (ys ++ [some w])).Nodup := by
    rw [trace]
    exact (path_vertices_nodup path).filter _
  exact ⟨ys, return_walk_nodup_trace walk nd, trace⟩

theorem block_trace_mem {S : V → Prop} {xs : List V} {a : V} (member : S a) :
    a ∈ blockTrace S xs ↔ a ∈ xs := by
  classical
  simp [blockTrace, member]

theorem block_trace_append (S : V → Prop) (xs ys : List V) :
    blockTrace S (xs ++ ys) = blockTrace S xs ++ blockTrace S ys := by
  classical
  exact List.filter_append xs ys

/-- With no return vertex, the path is simply the induced block path. -/
theorem return_path_no_return_expansion {E : V → V → Prop} {S : V → Prop}
    {b a w : {q // S q}} {xs : List (Option {q // S q})}
    (path : Path (returnRelation E S b) (some a) xs (some w))
    (absent : none ∉ xs ++ [some w]) :
    ∃ zs, Path E a.val zs w.val ∧ (∀ v, v ∈ zs ++ [w.val] → S v) ∧
      zs ++ [w.val] = returnTrace (xs ++ [some w]) := by
  induction xs generalizing a with
  | nil =>
      cases path
      exact ⟨[], .nil, fun v mem => (show v = w.val by simpa using mem) ▸ w.property, rfl⟩
  | cons z xs ih =>
      cases path with
      | @cons _ d _ _ edge tail fresh =>
          cases d with
          | none =>
              exact False.elim (absent
                (List.mem_cons.mpr (Or.inr (path_start_mem tail))))
          | some d =>
              have tailAbsent : none ∉ xs ++ [some w] :=
                fun mem => absent (List.mem_cons.mpr (Or.inr mem))
              obtain ⟨zs, expanded, cover, trace⟩ := ih tail tailAbsent
              have newFresh : a.val ∉ zs ++ [w.val] := by
                intro mem
                rw [trace] at mem
                exact fresh (mem_return_trace.mp mem)
              refine ⟨a.val :: zs, .cons edge expanded newFresh, ?_, ?_⟩
              · intro v mem
                rcases (show v = a.val ∨ v ∈ zs ++ [w.val] by simpa using mem) with eq | mem
                · exact eq ▸ a.property
                · exact cover v mem
              · simp only [List.cons_append, return_trace_cons]
                simpa only [Option.toList_some, List.map_cons, List.map_nil,
                  List.cons_append, List.nil_append] using congrArg (List.cons a.val) trace

theorem path_append_disjoint {E : V → V → Prop} {a b w : V} {ps qs : List V}
    (first : Path E a ps b) (second : Path E b qs w)
    (disjoint : ∀ v, v ∈ ps → v ∉ qs ++ [w]) :
    Path E a (ps ++ qs) w := by
  have nd : (ps ++ (qs ++ [w])).Nodup := List.nodup_append.mpr
    ⟨(List.nodup_append.mp (path_vertices_nodup first)).1,
      path_vertices_nodup second, fun v hv z hz eq => disjoint v hv (eq ▸ hz)⟩
  exact walk_nodup_is_path (walk_append (path_to_walk first) (path_to_walk second))
    (by simpa only [List.append_assoc] using nd)

/-- Reverse path transport.  The single return excursion is replaced by
a simple exterior segment, and no block vertex is added or removed. -/
theorem return_path_expansion {E : V → V → Prop} {S : V → Prop}
    {b a w : {q // S q}}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = b.val)
    (strong : Strong E) {xs : List (Option {q // S q})}
    (path : Path (returnRelation E S b) (some a) xs (some w)) :
    ∃ zs, Path E a.val zs w.val ∧
      blockTrace S (zs ++ [w.val]) = returnTrace (xs ++ [some w]) := by
  classical
  induction xs generalizing a with
  | nil =>
      cases path
      exact ⟨[], .nil, by simp [blockTrace, returnTrace, w.property]⟩
  | cons z xs ih =>
      cases path with
      | @cons _ d _ _ edge tail fresh =>
          cases d with
          | some d =>
              obtain ⟨zs, expanded, trace⟩ := ih tail
              have newFresh : a.val ∉ zs ++ [w.val] := by
                intro mem
                have inTrace := (block_trace_mem a.property).mpr mem
                rw [trace] at inTrace
                exact fresh (mem_return_trace.mp inTrace)
              refine ⟨a.val :: zs, .cons edge expanded newFresh, ?_⟩
              simp only [List.cons_append, block_trace_cons, return_trace_cons,
                return_vertex_some, trace]
          | none =>
              obtain ⟨v, outside, exitEdge⟩ := edge
              cases tail with
              | @cons _ d _ ts back suffix _ =>
                  cases d with
                  | none => exact False.elim back
                  | some d =>
                      have same : d = b := back
                      subst d
                      have sourceNe : a ≠ b := by
                        intro eq
                        subst a
                        exact fresh (List.mem_cons.mpr (Or.inr (path_start_mem suffix)))
                      have valueNe : a.val ≠ b.val := fun eq => sourceNe (Subtype.ext eq)
                      obtain ⟨ps, detour, clean⟩ := exit_detour_path entry a.property outside
                        exitEdge (strong v b.val) valueNe
                      obtain ⟨qs, pure, cover, pureTrace⟩ := return_path_no_return_expansion
                        suffix (return_path_from_header_no_return suffix)
                      have sourceAbsent : a.val ∉ qs ++ [w.val] := by
                        intro mem
                        rw [pureTrace] at mem
                        exact fresh (List.mem_cons.mpr (Or.inr (mem_return_trace.mp mem)))
                      have disjoint : ∀ z, z ∈ a.val :: ps → z ∉ qs ++ [w.val] := by
                        intro z member
                        rcases List.mem_cons.mp member with eq | member
                        · exact eq ▸ sourceAbsent
                        · intro other
                          exact clean z member (cover z other)
                      refine ⟨(a.val :: ps) ++ qs, path_append_disjoint detour pure disjoint, ?_⟩
                      have outsideTrace : blockTrace S ps = [] := by
                        apply List.eq_nil_iff_forall_not_mem.mpr
                        intro z mem
                        have both := List.mem_filter.mp mem
                        exact clean z both.1 (of_decide_eq_true both.2)
                      have pureBlock : blockTrace S (qs ++ [w.val]) = qs ++ [w.val] := by
                        apply List.filter_eq_self.mpr
                        intro z mem
                        exact decide_eq_true (cover z mem)
                      simp only [List.append_assoc, List.cons_append, block_trace_cons,
                        block_trace_append, return_trace_cons, return_vertex_some,
                        Option.toList_some, Option.toList_none, List.map_nil, List.map_cons,
                        List.nil_append, List.cons_append, outsideTrace, pureBlock]
                      exact congrArg (List.cons a.val) pureTrace

end ReducibleFlow.Formal

