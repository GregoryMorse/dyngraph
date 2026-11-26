module
public import Graph

@[expose] public section

/-! Explicit walks and simple paths.  The vertex list omits the final
vertex; `xs ++ [b]` is the complete list of vertices of an `a`-to-`b` path.
This convention handles length-zero paths and does not confuse deletion
of a vertex with deletion of its incident edges. -/

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

inductive Walk (E : V → V → Prop) : V → List V → V → Prop where
  | nil {a} : Walk E a [] a
  | cons {a b c xs} : E a b → Walk E b xs c → Walk E a (a :: xs) c

inductive Path (E : V → V → Prop) : V → List V → V → Prop where
  | nil {a} : Path E a [] a
  | cons {a b c xs} : E a b → Path E b xs c →
      a ∉ xs ++ [c] → Path E a (a :: xs) c

theorem walk_to_reach {E : V → V → Prop} {a b : V} {xs : List V}
    (h : Walk E a xs b) : Reach E a b := by
  induction h with
  | nil => exact .refl
  | cons edge _ ih => exact reach_trans (reach_edge edge) ih

theorem walk_mono {E F : V → V → Prop} {a b : V} {xs : List V}
    (incl : ∀ u v, E u v → F u v) (h : Walk E a xs b) : Walk F a xs b := by
  induction h with
  | nil => exact .nil
  | cons edge _ ih => exact .cons (incl _ _ edge) ih

theorem walk_append {E : V → V → Prop} {a b c : V} {xs ys : List V}
    (h : Walk E a xs b) (k : Walk E b ys c) : Walk E a (xs ++ ys) c := by
  induction h with
  | nil => exact k
  | cons edge _ ih => exact .cons edge (ih k)

theorem reach_has_walk {E : V → V → Prop} {a b : V} (h : Reach E a b) :
    ∃ xs, Walk E a xs b := by
  induction h with
  | refl => exact ⟨[], .nil⟩
  | @tail p q _ edge ih =>
      obtain ⟨xs, path⟩ := ih
      exact ⟨xs ++ [p], walk_append path (.cons edge .nil)⟩

theorem path_to_walk {E : V → V → Prop} {a b : V} {xs : List V}
    (h : Path E a xs b) : Walk E a xs b := by
  induction h with
  | nil => exact .nil
  | cons edge _ _ ih => exact .cons edge ih

theorem path_vertices_nodup {E : V → V → Prop} {a b : V} {xs : List V}
    (h : Path E a xs b) : (xs ++ [b]).Nodup := by
  induction h with
  | nil => simp
  | cons _ _ fresh ih => exact List.nodup_cons.mpr ⟨fresh, ih⟩

theorem path_start_mem {E : V → V → Prop} {a b : V} {xs : List V}
    (h : Path E a xs b) : a ∈ xs ++ [b] := by
  cases h with
  | nil => simp
  | cons => simp

/-- A visited vertex starts a simple suffix, whose vertices remain a
subset of those of the original path. -/
theorem path_suffix {E : V → V → Prop} {a b x : V} {xs : List V}
    (h : Path E a xs b) (hx : x ∈ xs ++ [b]) :
    ∃ ys, Path E x ys b ∧ ∀ v, v ∈ ys ++ [b] → v ∈ xs ++ [b] := by
  induction h with
  | @nil a =>
      have eq : x = a := by simpa using hx
      subst x
      exact ⟨[], .nil, fun _ hv => hv⟩
  | @cons a d b xs edge tail fresh ih =>
      have mem : x = a ∨ x ∈ xs ++ [b] := by simpa using hx
      rcases mem with eq | mem
      · subst x
        exact ⟨a :: xs, .cons edge tail fresh, fun _ hv => hv⟩
      · obtain ⟨ys, suffix, subset⟩ := ih mem
        refine ⟨ys, suffix, ?_⟩
        intro v hv
        exact List.mem_cons.mpr (Or.inr (subset v hv))

/-- Erasing closed excursions produces a simple path without adding any
vertices.  This proof needs no finite-graph hypothesis. -/
theorem walk_has_path {E : V → V → Prop} {a b : V} {xs : List V}
    (h : Walk E a xs b) :
    ∃ ys, Path E a ys b ∧ ∀ v, v ∈ ys ++ [b] → v ∈ xs ++ [b] := by
  classical
  induction h with
  | nil => exact ⟨[], .nil, fun _ hv => hv⟩
  | @cons a d b xs edge tail ih =>
      obtain ⟨ys, path, subset⟩ := ih
      by_cases ha : a ∈ ys ++ [b]
      · obtain ⟨zs, suffix, sub⟩ := path_suffix path ha
        refine ⟨zs, suffix, ?_⟩
        intro v hv
        exact List.mem_cons.mpr (Or.inr (subset v (sub v hv)))
      · refine ⟨a :: ys, .cons edge path ha, ?_⟩
        intro v hv
        have mem : v = a ∨ v ∈ ys ++ [b] := by simpa using hv
        rcases mem with eq | mem
        · exact List.mem_cons.mpr (Or.inl eq)
        · exact List.mem_cons.mpr (Or.inr (subset v mem))

theorem reach_has_path {E : V → V → Prop} {a b : V} (h : Reach E a b) :
    ∃ xs, Path E a xs b := by
  obtain ⟨ys, walk⟩ := reach_has_walk h
  obtain ⟨xs, path, _⟩ := walk_has_path walk
  exact ⟨xs, path⟩

theorem walk_avoiding_vertex {E : V → V → Prop} {a b x : V} {xs : List V}
    (h : Walk E a xs b) (hx : x ∉ xs ++ [b]) :
    Walk (deleteVertex E x) a xs b := by
  induction h with
  | nil => exact .nil
  | @cons a d b xs edge tail ih =>
      have ha : a ≠ x := by
        intro eq
        subst x
        exact hx (by simp)
      have ht : x ∉ xs ++ [b] := by
        intro mem
        exact hx (List.mem_cons.mpr (Or.inr mem))
      have hd : d ≠ x := by
        intro eq
        subst x
        cases tail with
        | nil => exact ht (by simp)
        | cons => exact ht (by simp)
      exact .cons ⟨ha, hd, edge⟩ (ih ht)

theorem path_mono {E F : V → V → Prop} {a b : V} {xs : List V}
    (incl : ∀ u v, E u v → F u v) (h : Path E a xs b) : Path F a xs b := by
  induction h with
  | nil => exact .nil
  | cons edge _ fresh ih => exact .cons (incl _ _ edge) ih fresh

theorem path_deleted_avoids {E : V → V → Prop} {a b x : V} {xs : List V}
    (h : Path (deleteVertex E x) a xs b) (ha : a ≠ x) : x ∉ xs ++ [b] := by
  induction h with
  | nil => simpa using Ne.symm ha
  | cons edge _ _ ih =>
      have ht := ih edge.2.1
      simpa only [List.cons_append, List.mem_cons, not_or] using
        And.intro (Ne.symm edge.1) ht

/-- Split a simple path at a visited vertex.  The prefix and suffix have
the same vertex order as the original; the split vertex belongs only to
the suffix's vertex list because endpoint lists omit their final vertex. -/
theorem path_split {E : V → V → Prop} {a b x : V} {xs : List V}
    (h : Path E a xs b) (hx : x ∈ xs ++ [b]) :
    ∃ ps qs, Path E a ps x ∧ Path E x qs b ∧ xs = ps ++ qs ∧
      ∀ v, v ∈ ps ++ [x] → v ∈ xs ++ [b] := by
  induction h with
  | @nil a =>
      have eq : x = a := by simpa using hx
      subst x
      exact ⟨[], [], .nil, .nil, rfl, fun _ hv => hv⟩
  | @cons a d b xs edge tail fresh ih =>
      have mem : x = a ∨ x ∈ xs ++ [b] := by simpa using hx
      rcases mem with eq | mem
      · subst x
        refine ⟨[], a :: xs, .nil, .cons edge tail fresh, rfl, ?_⟩
        intro v hv
        have eq : v = a := by simpa using hv
        subst v
        simp
      · obtain ⟨ps, qs, prePath, suffix, eq, sub⟩ := ih mem
        have newFresh : a ∉ ps ++ [x] := fun hv => fresh (sub a hv)
        refine ⟨a :: ps, qs, .cons edge prePath newFresh, suffix,
          by simp [eq], ?_⟩
        intro v hv
        have mem : v = a ∨ v ∈ ps ++ [x] := by simpa using hv
        rcases mem with eq | mem
        · exact List.mem_cons.mpr (Or.inl eq)
        · exact List.mem_cons.mpr (Or.inr (sub v mem))

theorem path_split_disjoint {E : V → V → Prop} {a b x y : V}
    {xs ps qs : List V} (h : Path E a xs b) (eq : xs = ps ++ qs)
    (hxy : x ≠ y) (hx : x ∈ ps ++ [y]) : x ∉ qs ++ [b] := by
  have hp : x ∈ ps := by
    have mem : x ∈ ps ∨ x = y := by simpa using hx
    exact mem.resolve_right hxy
  have nd : (ps ++ (qs ++ [b])).Nodup := by
    simpa [eq, List.append_assoc] using path_vertices_nodup h
  intro mem
  exact (List.nodup_append.mp nd).2.2 x hp x mem rfl

theorem walk_nodup_is_path {E : V → V → Prop} {a b : V} {xs : List V}
    (h : Walk E a xs b) (nd : (xs ++ [b]).Nodup) : Path E a xs b := by
  induction h with
  | nil => exact .nil
  | cons edge _ ih =>
      have split := List.nodup_cons.mp nd
      exact .cons edge (ih split.2) split.1

/-- Locate an omitted edge and retain the exact walks before and after it.
This is a structural witness, not an enumerated-cycle certificate. -/
theorem walk_all_or_missing {E F : V → V → Prop} {a b : V} {xs : List V}
    (h : Walk E a xs b) :
    Walk F a xs b ∨ ∃ ps qs u v, xs = ps ++ u :: qs ∧
      Walk E a ps u ∧ E u v ∧ ¬ F u v ∧ Walk E v qs b := by
  classical
  induction h with
  | nil => exact Or.inl .nil
  | @cons a d b xs edge tail ih =>
      by_cases retained : F a d
      · rcases ih with all | missing
        · exact Or.inl (.cons retained all)
        · obtain ⟨ps, qs, u, v, eq, preWalk, uv, notF, postWalk⟩ := missing
          exact Or.inr ⟨a :: ps, qs, u, v, by simp [eq],
            .cons edge preWalk, uv, notF, postWalk⟩
      · exact Or.inr ⟨[], xs, a, d, rfl, .nil, edge, retained, tail⟩

theorem walk_start_mem {E : V → V → Prop} {a b : V} {xs : List V}
    (h : Walk E a xs b) : a ∈ xs ++ [b] := by
  cases h with
  | nil => simp
  | cons => simp

theorem walk_start_mem_of_nonempty {E : V → V → Prop} {a b : V}
    {xs : List V} (h : Walk E a xs b) (nonempty : xs ≠ []) : a ∈ xs := by
  cases h with
  | nil => exact False.elim (nonempty rfl)
  | cons => simp

theorem walk_last_edge {E : V → V → Prop} {a b : V} {xs : List V}
    (h : Walk E a xs b) (nonempty : xs ≠ []) : ∃ p, p ∈ xs ∧ E p b := by
  induction h with
  | nil => exact False.elim (nonempty rfl)
  | @cons a d b xs edge tail ih =>
      by_cases empty : xs = []
      · subst xs
        cases tail
        exact ⟨a, by simp, edge⟩
      · obtain ⟨p, mem, edge⟩ := ih empty
        exact ⟨p, List.mem_cons.mpr (Or.inr mem), edge⟩

theorem walk_incoming_edge {E : V → V → Prop} {a b x : V} {xs : List V}
    (h : Walk E a xs b) (hx : x ∈ xs ++ [b]) :
    x = a ∨ ∃ p, p ∈ xs ∧ E p x := by
  induction h with
  | nil => exact Or.inl (by simpa using hx)
  | @cons a d b xs edge tail ih =>
      have mem : x = a ∨ x ∈ xs ++ [b] := by simpa using hx
      rcases mem with eq | mem
      · exact Or.inl eq
      · rcases ih mem with eq | incoming
        · subst x
          exact Or.inr ⟨a, by simp, edge⟩
        · obtain ⟨p, hp, ep⟩ := incoming
          exact Or.inr ⟨p, List.mem_cons.mpr (Or.inr hp), ep⟩

theorem closed_walk_incoming_edge {E : V → V → Prop} {a x : V}
    {xs : List V} (h : Walk E a xs a) (nonempty : xs ≠ [])
    (hx : x ∈ xs) : ∃ p, p ∈ xs ∧ E p x := by
  rcases walk_incoming_edge h (List.mem_append_left [a] hx) with eq | edge
  · subst x
    exact walk_last_edge h nonempty
  · exact edge

theorem walk_unsnoc {E : V → V → Prop} {a b : V} {xs : List V}
    (h : Walk E a xs b) (nonempty : xs ≠ []) :
    ∃ ys p, xs = ys ++ [p] ∧ Walk E a ys p ∧ E p b := by
  induction h with
  | nil => exact False.elim (nonempty rfl)
  | @cons a d b xs edge tail ih =>
      by_cases empty : xs = []
      · subst xs
        cases tail
        exact ⟨[], a, rfl, .nil, edge⟩
      · obtain ⟨ys, p, eq, preWalk, last⟩ := ih empty
        exact ⟨a :: ys, p, by simp [eq], .cons edge preWalk, last⟩

theorem path_end_not_mem {E : V → V → Prop} {a b : V} {xs : List V}
    (h : Path E a xs b) : b ∉ xs := by
  intro mem
  exact (List.nodup_append.mp (path_vertices_nodup h)).2.2
    b mem b (by simp) rfl

theorem path_last_avoiding {E : V → V → Prop} {a b : V} {xs : List V}
    (h : Path E a xs b) (hne : a ≠ b) :
    ∃ p, E p b ∧ p ≠ b ∧ Reach (deleteVertex E b) a p := by
  have nonempty : xs ≠ [] := by
    intro empty
    subst xs
    cases h
    exact hne rfl
  obtain ⟨ys, p, eq, preWalk, edge⟩ := walk_unsnoc (path_to_walk h) nonempty
  have absent : b ∉ ys ++ [p] := by
    simpa [eq] using path_end_not_mem h
  have hp : p ≠ b := by
    intro same
    subst p
    exact absent (by simp)
  exact ⟨p, edge, hp, walk_to_reach (walk_avoiding_vertex preWalk absent)⟩

theorem walk_split {E : V → V → Prop} {a b x : V} {xs : List V}
    (h : Walk E a xs b) (hx : x ∈ xs ++ [b]) :
    ∃ ps qs, Walk E a ps x ∧ Walk E x qs b ∧ xs = ps ++ qs := by
  induction h with
  | @nil a =>
      have eq : x = a := by simpa using hx
      subst x
      exact ⟨[], [], .nil, .nil, rfl⟩
  | @cons a d b xs edge tail ih =>
      have mem : x = a ∨ x ∈ xs ++ [b] := by simpa using hx
      rcases mem with eq | mem
      · subst x
        exact ⟨[], a :: xs, .nil, .cons edge tail, rfl⟩
      · obtain ⟨ps, qs, preWalk, postWalk, eq⟩ := ih mem
        exact ⟨a :: ps, qs, .cons edge preWalk, postWalk, by simp [eq]⟩

theorem closed_walk_same_scc {E : V → V → Prop} {a x : V} {xs : List V}
    (h : Walk E a xs a) (hx : x ∈ xs) : SameSCC E a x := by
  obtain ⟨_, _, preWalk, postWalk, _⟩ :=
    walk_split h (List.mem_append_left [a] hx)
  exact ⟨walk_to_reach preWalk, walk_to_reach postWalk⟩

/-- First omitted edge: in contrast to `walk_all_or_missing`, the prefix
is certified to use only retained edges. -/
theorem walk_first_missing {E F : V → V → Prop} {a b : V} {xs : List V}
    (h : Walk E a xs b) :
    Walk F a xs b ∨ ∃ ps qs u v, xs = ps ++ u :: qs ∧
      Walk F a ps u ∧ E u v ∧ ¬ F u v ∧ Walk E v qs b := by
  classical
  induction h with
  | nil => exact Or.inl .nil
  | @cons a d b xs edge tail ih =>
      by_cases retained : F a d
      · rcases ih with all | missing
        · exact Or.inl (.cons retained all)
        · obtain ⟨ps, qs, u, v, eq, preWalk, uv, notF, postWalk⟩ := missing
          exact Or.inr ⟨a :: ps, qs, u, v, by simp [eq],
            .cons retained preWalk, uv, notF, postWalk⟩
      · exact Or.inr ⟨[], xs, a, d, rfl, .nil, edge, retained, tail⟩

end ReducibleFlow.Formal

