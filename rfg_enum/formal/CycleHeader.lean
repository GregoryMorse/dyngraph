module
public import Dominator
public import Reducibility

@[expose] public section

/-! Cycle-header characterization, with explicit finite simple cycles.
The equivalence is proved for the HU partition predicate.  The separate
T1/T2-to-HU bridge remains a distinct obligation. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- A simple directed cycle, with the final repeated vertex omitted. -/
structure SimpleCycle (E : V → V → Prop) (a : V) (xs : List V) : Prop where
  walk : Walk E a xs a
  nonempty : xs ≠ []
  nodup : xs.Nodup

def HasCycleHeaders (E : V → V → Prop) (root : V) : Prop :=
  ∀ a xs, SimpleCycle E a xs →
    ∃ d, d ∈ xs ∧ ∀ w, w ∈ xs → Dominates E root d w

theorem acyclic_no_closed_walk {E : V → V → Prop} {a : V} {xs : List V}
    (acyclic : Acyclic E) (walk : Walk E a xs a) (nonempty : xs ≠ []) :
    False := by
  cases walk with
  | nil => exact nonempty rfl
  | cons edge tail => exact (acyclic _ _ edge) (walk_to_reach tail)

theorem acyclic_iff_no_simple_cycles {E : V → V → Prop} :
    Acyclic E ↔ ∀ a xs, ¬ SimpleCycle E a xs := by
  constructor
  · intro h a xs cycle
    exact acyclic_no_closed_walk h cycle.walk cycle.nonempty
  · intro noCycle u v edge reach
    obtain ⟨xs, path⟩ := reach_has_path reach
    have walk := walk_append (path_to_walk path) (.cons edge .nil)
    have nonempty : xs ++ [u] ≠ [] := by simp
    exact noCycle v (xs ++ [u]) ⟨walk, nonempty, path_vertices_nodup path⟩

/-- A HU back edge provides a header for the whole simple cycle.
Rotating the explicit list permits use of the simple avoiding-suffix
argument at that edge; no ear-decomposition premise is hidden here. -/
theorem hu_has_cycle_headers {E : V → V → Prop} {root : V}
    (hu : HUreducible E root) : HasCycleHeaders E root := by
  obtain ⟨F, _, acyclic, back⟩ := hu
  intro a xs cycle
  rcases walk_all_or_missing (F := F) cycle.walk with all | missing
  · exact False.elim (acyclic_no_closed_walk acyclic all cycle.nonempty)
  · obtain ⟨ps, qs, u, v, eq, preWalk, edge, notF, postWalk⟩ := missing
    have permutation : xs.Perm ((qs ++ ps) ++ [u]) := by
      simpa [eq, List.append_assoc] using
        (List.perm_append_comm (l₁ := ps ++ [u]) (l₂ := qs))
    have rotated : Path E v (qs ++ ps) u :=
      walk_nodup_is_path (walk_append postWalk preWalk)
        (permutation.nodup cycle.nodup)
    have header := back u v edge notF
    have vmem : v ∈ xs :=
      permutation.mem_iff.mpr (path_start_mem rotated)
    refine ⟨v, vmem, ?_⟩
    intro w hw
    exact dominates_path_from_self header rotated (permutation.mem_iff.mp hw)

theorem cycle_headers_hu {E : V → V → Prop} {root : V}
    (headers : HasCycleHeaders E root) : HUreducible E root := by
  let F : V → V → Prop := fun u v => E u v ∧ ¬ Dominates E root v u
  refine ⟨F, fun _ _ edge => edge.1, ?_, ?_⟩
  · apply acyclic_iff_no_simple_cycles.mpr
    intro a xs cycle
    have original : SimpleCycle E a xs :=
      ⟨walk_mono (fun _ _ edge => edge.1) cycle.walk,
        cycle.nonempty, cycle.nodup⟩
    obtain ⟨d, hd, dom⟩ := headers a xs original
    obtain ⟨p, hp, edge⟩ := closed_walk_incoming_edge cycle.walk cycle.nonempty hd
    exact edge.2 (dom p hp)
  · intro u v edge missing
    by_cases dom : Dominates E root v u
    · exact dom
    · exact False.elim (missing ⟨edge, dom⟩)

/-- Lemma `cychead`, in the paper's classical HU characterization. -/
theorem hu_iff_cycle_headers {E : V → V → Prop} {root : V} :
    HUreducible E root ↔ HasCycleHeaders E root :=
  ⟨hu_has_cycle_headers, cycle_headers_hu⟩

end ReducibleFlow.Formal

