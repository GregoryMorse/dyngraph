module
public import Region
public import DominatorTree

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Reachability between distinct condensation classes, without choosing
representatives or counting the root's artificial deleted class. -/
def StrictReach (E : V → V → Prop) (a b : V) : Prop :=
  Reach E a b ∧ ¬ Reach E b a

theorem strict_reach_acyclic (E : V → V → Prop) : Acyclic (StrictReach E) := by
  intro a b edge back
  have lift : ∀ x y, StrictReach E x y → Reach E x y := fun _ _ step => step.1
  have pathLift : ∀ {p q}, Reach (StrictReach E) p q → Reach E p q := by
    intro p q path
    induction path with
    | refl => exact .refl
    | tail _ step ih => exact reach_trans ih (lift _ _ step)
  exact edge.2 (pathLift back)

/-- Every nonempty root-deleted finite graph has an actual sink SCC.
The conclusion uses the full ambient edge relation: the only possible
exit from this SCC is the deleted root. -/
theorem deleted_sink_scc_exists {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (nonempty : ∃ v, v ≠ h) :
    ∃ t, t ≠ h ∧ ∀ a b, DeletedSCC E h t a →
      ¬ DeletedSCC E h t b → E a b → b = h := by
  classical
  obtain ⟨t, different, maximal⟩ := finite_acyclic_source
    (S := fun v => v ≠ h) vertices complete
    (acyclic_reverse (strict_reach_acyclic (deleteVertex E h))) nonempty
  refine ⟨t, different, ?_⟩
  intro a b member outside edge
  by_cases same : b = h
  · exact same
  · have toB : Reach (deleteVertex E h) t b :=
      Reach.tail member.2.1 ⟨member.1, same, edge⟩
    have notBack : ¬ Reach (deleteVertex E h) b t := by
      intro back
      exact outside ⟨same, toB, back⟩
    exact False.elim (maximal b same ⟨toB, notBack⟩)

/-- Domination across a mandatory intermediate vertex composes even
when the second domination statement is rooted at that vertex. -/
theorem dominates_after_gate {E : V → V → Prop} {root gate d target : V}
    (mandatory : Dominates E root gate target)
    (after : Dominates E gate d target) : Dominates E root d target := by
  apply dominates_iff_paths.mpr
  intro xs path
  obtain ⟨ps, qs, _, suffix, split, _⟩ :=
    path_split path (dominates_iff_paths.mp mandatory xs path)
  have member := dominates_iff_paths.mp after qs suffix
  have full : d ∈ ps ++ (qs ++ [target]) := List.mem_append_right ps member
  simpa [split, List.append_assoc] using full

/-- Every path from a region to its exterior crosses its sole exit
target. No simplicity or finite-graph premise is needed here. -/
theorem sink_exit_dominates {E : V → V → Prop} {S : V → Prop}
    {h b v : V} (member : S b) (outside : ¬ S v)
    (exit : ∀ a c, S a → ¬ S c → E a c → c = h) :
    Dominates E b h v := by
  right
  right
  intro path
  have confined : ∀ {v}, Reach (deleteVertex E h) b v → S v := by
    intro v path
    induction path with
    | refl => exact member
    | @tail a c _ edge ih =>
        by_cases inside : S c
        · exact inside
        · exact False.elim (edge.2.1 (exit a c ih inside edge.2.2))
  exact outside (confined path)

/-- A simple cycle avoiding the entry of a single-entry region cannot
straddle that region. This is a cycle lemma, not a Sidon or counting
proxy for reducibility. -/
theorem cycle_single_entry_dichotomy {E : V → V → Prop} {S : V → Prop}
    {b a : V} {xs : List V}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = b)
    (cycle : SimpleCycle E a xs) (avoids : b ∉ xs) :
    (∀ v, v ∈ xs → S v) ∨ (∀ v, v ∈ xs → ¬ S v) := by
  classical
  have startMember := walk_start_mem_of_nonempty cycle.walk cycle.nonempty
  have absent : b ∉ xs ++ [a] := by
    intro member
    rcases (show b ∈ xs ∨ b = a by simpa using member) with old | same
    · exact avoids old
    · exact avoids (same ▸ startMember)
  let deleted : SimpleCycle (deleteVertex E b) a xs :=
    ⟨walk_avoiding_vertex cycle.walk absent, cycle.nonempty, cycle.nodup⟩
  by_cases hasInside : ∃ v, v ∈ xs ∧ S v
  · obtain ⟨v, vm, inside⟩ := hasInside
    left
    intro w wm
    by_cases insideW : S w
    · exact insideW
    · have wv := (sameSCC_trans
        (sameSCC_symm (closed_walk_same_scc deleted.walk wm))
        (closed_walk_same_scc deleted.walk vm)).1
      exact False.elim ((outside_stays_outside entry wv insideW) inside)
  · right
    intro v vm inside
    exact hasInside ⟨v, vm, inside⟩

/-- Rerooting at a common entry is valid when its region has no exit
except the original root. This is stronger than the sink-SCC instance:
no separate strong-region premise is required. -/
theorem hu_sink_region_reroot {E : V → V → Prop} {S : V → Prop}
    {h b : V} (old : HUreducible E h) (member : S b) (outsideRoot : ¬ S h)
    (reachable : Reach E h b)
    (entry : ∀ u v, ¬ S u → S v → E u v → v = b)
    (exit : ∀ u v, S u → ¬ S v → E u v → v = h) : HUreducible E b := by
  classical
  apply cycle_headers_hu
  intro a xs cycle
  by_cases contains : b ∈ xs
  · exact ⟨b, contains, fun v _ => dominates_root E b v⟩
  · rcases cycle_single_entry_dichotomy entry cycle contains with allInside | allOutside
    · have cover : ∀ v, v ∈ xs ++ [a] → S v := by
        intro v mem
        rcases (show v ∈ xs ∨ v = a by simpa using mem) with oldMem | same
        · exact allInside v oldMem
        · subst v
          exact allInside a (walk_start_mem_of_nonempty cycle.walk cycle.nonempty)
      let restricted : SimpleCycle (inside E S) a xs :=
        ⟨walk_inside_of_vertices cycle.walk cover, cycle.nonempty, cycle.nodup⟩
      have localValid := hu_region_restriction old entry outsideRoot reachable
      obtain ⟨d, dm, dom⟩ := hu_has_cycle_headers localValid a xs restricted
      exact ⟨d, dm, fun v vm => local_dominates_at_entry entry (allInside v vm) (dom v vm)⟩
    · obtain ⟨d, dm, dom⟩ := hu_has_cycle_headers old a xs cycle
      exact ⟨d, dm, fun v vm => dominates_after_gate
        (sink_exit_dominates member (allOutside v vm) exit) (dom v vm)⟩

/-- The manuscript's sink-hop statement, for the actual root-deleted
SCC and the literal T1/T2 reducibility predicate. -/
theorem sink_scc_header_reducible {E : V → V → Prop} {h t b : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (valid : T1T2Collapse E h)
    (member : DeletedSCC E h t b)
    (entry : ∀ u v, ¬ DeletedSCC E h t u → DeletedSCC E h t v → E u v → v = b)
    (sink : ∀ u v, DeletedSCC E h t u → ¬ DeletedSCC E h t v → E u v → v = h) :
    T1T2Collapse E b :=
  (finite_collapse_iff_hu vertices complete (strong b)).mpr
    (hu_sink_region_reroot (collapse_hu valid) member (fun impossible => impossible.1 rfl)
      (strong h b) entry sink)

/-- A nontrivial finite strong reducible graph has a second valid root.
The second root and its sink SCC are derived, not supplied as premises. -/
theorem second_valid_header {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (valid : T1T2Collapse E h)
    (nontrivial : ∃ v, v ≠ h) :
    ∃ b, b ≠ h ∧ T1T2Collapse E b := by
  obtain ⟨t, different, sink⟩ := deleted_sink_scc_exists vertices complete nontrivial
  obtain ⟨b, member, _, entry⟩ := hu_deleted_scc_unique_entry
    vertices complete (strong h) (collapse_hu valid) different
  exact ⟨b, member.1, sink_scc_header_reducible vertices complete strong valid member entry sink⟩

end ReducibleFlow.Formal

