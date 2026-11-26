module
public import SEM

@[expose] public section

/-! Dominance restricts exactly to a single-entry region, and a region
of a HU-reducible flow graph is standalone HU-reducible. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem deleted_walk_confined {E : V → V → Prop} {S : V → Prop}
    {k a b : V} {xs : List V}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = k)
    (walk : Walk (deleteVertex E k) a xs b) (hb : S b) :
    S a ∧ Walk (inside (deleteVertex E k) S) a xs b := by
  classical
  induction walk with
  | nil => exact ⟨hb, .nil⟩
  | @cons a d b xs edge tail ih =>
      obtain ⟨hd, confined⟩ := ih hb
      have ha : S a := by
        by_cases ha : S a
        · exact ha
        · exact False.elim (edge.2.1 (entry a d ha hd edge.2.2))
      exact ⟨ha, .cons ⟨ha, hd, edge⟩ confined⟩

theorem path_inside_common_entry {E : V → V → Prop} {S : V → Prop}
    {k b : V} {xs : List V}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = k)
    (path : Path E k xs b) (hb : S b) : Path (inside E S) k xs b := by
  cases path with
  | nil => exact .nil
  | @cons _ d _ xs edge tail fresh =>
      have deleted := walk_avoiding_vertex (path_to_walk tail) fresh
      obtain ⟨hd, confined⟩ := deleted_walk_confined entry deleted hb
      have hk : S k := by
        by_cases hk : S k
        · exact hk
        · have eq := entry k d hk hd edge
          subst d
          exact False.elim (fresh (path_start_mem tail))
      have tailWalk : Walk (inside E S) d xs b :=
        walk_mono (fun _ _ e => ⟨e.1, e.2.1, e.2.2.2.2⟩) confined
      exact .cons ⟨hk, hd, edge⟩
        (walk_nodup_is_path tailWalk (path_vertices_nodup tail)) fresh

/-- Local domination implies ambient domination across a unique entry.
This direction does not need the entry's reachability as an assumption. -/
theorem local_dominates_ambient {E : V → V → Prop} {S : V → Prop}
    {root k u v : V}
    (entry : ∀ a b, ¬ S a → S b → E a b → b = k)
    (outsideRoot : ¬ S root) (hv : S v)
    (localDom : Dominates (inside E S) k u v) : Dominates E root u v := by
  apply dominates_iff_paths.mpr
  intro xs path
  have commonDom := common_entry_dominates entry outsideRoot hv
  obtain ⟨ps, qs, _, suffix, split, _⟩ :=
    path_split path (dominates_iff_paths.mp commonDom xs path)
  have confined := path_inside_common_entry entry suffix hv
  have mem := dominates_iff_paths.mp localDom qs confined
  have full : u ∈ ps ++ (qs ++ [v]) := List.mem_append_right ps mem
  simpa [split, List.append_assoc] using full

/-- Ambient domination implies local domination once a path reaches the
entry from outside.  The first-meeting path avoids every other region
vertex and therefore extends any local counterexample path. -/
theorem ambient_dominates_local {E : V → V → Prop} {S : V → Prop}
    {root k u v : V}
    (entry : ∀ a b, ¬ S a → S b → E a b → b = k)
    (outsideRoot : ¬ S root) (hu : S u) (reachEntry : Reach E root k)
    (ambientDom : Dominates E root u v) : Dominates (inside E S) k u v := by
  classical
  by_cases sameEntry : u = k
  · subst u
    exact dominates_root _ k v
  by_cases sameTarget : u = v
  · exact Or.inr (Or.inl sameTarget)
  right
  right
  intro localCounterexample
  obtain ⟨xs, path, before⟩ := path_to_common_entry entry outsideRoot reachEntry
  have absent : u ∉ xs ++ [k] := by
    intro mem
    have cases : u ∈ xs ∨ u = k := by simpa using mem
    rcases cases with old | eq
    · exact (before u old) hu
    · exact sameEntry eq
  have preReach := walk_to_reach (walk_avoiding_vertex (path_to_walk path) absent)
  have postReach : Reach (deleteVertex E u) k v :=
    reach_mono (fun _ _ e => ⟨e.1, e.2.1, e.2.2.2.2⟩) localCounterexample
  rcases ambientDom with same | same | noPath
  · subst u
    exact outsideRoot hu
  · exact sameTarget same
  · exact noPath (reach_trans preReach postReach)

theorem region_dominates_iff {E : V → V → Prop} {S : V → Prop}
    {root k u v : V}
    (entry : ∀ a b, ¬ S a → S b → E a b → b = k)
    (outsideRoot : ¬ S root) (hu : S u) (hv : S v)
    (reachEntry : Reach E root k) :
    Dominates E root u v ↔ Dominates (inside E S) k u v :=
  ⟨ambient_dominates_local entry outsideRoot hu reachEntry,
    local_dominates_ambient entry outsideRoot hv⟩

theorem walk_sources_inside {E : V → V → Prop} {S : V → Prop}
    {a b : V} {xs : List V} (walk : Walk (inside E S) a xs b) :
    ∀ v, v ∈ xs → S v := by
  induction walk with
  | nil => intro v hv; simp at hv
  | @cons a d b xs edge tail ih =>
      intro v hv
      rcases List.mem_cons.mp hv with eq | mem
      · subst v
        exact edge.1
      · exact ih v mem

/-- The standalone-reducibility payload of the hierarchy theorem, for
an arbitrary finite single-entry region with reachable entry. -/
theorem hu_region_restriction {E : V → V → Prop} {S : V → Prop}
    {root k : V} (hu : HUreducible E root)
    (entry : ∀ a b, ¬ S a → S b → E a b → b = k)
    (outsideRoot : ¬ S root) (reachEntry : Reach E root k) :
    HUreducible (inside E S) k := by
  apply cycle_headers_hu
  intro a xs cycle
  have original : SimpleCycle E a xs :=
    ⟨walk_mono (fun _ _ e => e.2.2) cycle.walk, cycle.nonempty, cycle.nodup⟩
  obtain ⟨d, hd, dom⟩ := hu_has_cycle_headers hu a xs original
  have inS := walk_sources_inside cycle.walk
  exact ⟨d, hd, fun w hw =>
    ambient_dominates_local entry outsideRoot (inS d hd) reachEntry (dom w hw)⟩

end ReducibleFlow.Formal

