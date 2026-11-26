module
public import StrongHeader

@[expose] public section

/-! The all-orders single-deletion criterion (SEM).  The sufficiency
proof descends through strictly smaller SCC regions.  It does not assume
the hierarchy theorem or use finite enumeration as a premise. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem sem_deleted_scc_entry {E : V → V → Prop} {root t : V}
    (strong : Strong E) (sem : SingleEntryAfterDeletion E) (ht : t ≠ root) :
    ∃ k, DeletedSCC E root t k ∧
      ∀ u v, ¬ DeletedSCC E root t u → DeletedSCC E root t v → E u v → v = k := by
  have outsideRoot : ¬ DeletedSCC E root t root := fun h => h.1 rfl
  have inT : DeletedSCC E root t t := ⟨ht, sameSCC_refl _ t⟩
  obtain ⟨u, v, hu, hv, edge, _⟩ := first_entry (strong root t) outsideRoot inT
  exact ⟨v, hv, fun p q hp hq pq => sem root t ht p q u v hp hq hu hv pq edge⟩

/-- Every descent removes the current entry from the finite coverage list.
This is the termination argument in SEM's recursive sufficiency proof. -/
theorem sem_region_cycle_header {E : V → V → Prop} {root a : V}
    {xs : List V} (strong : Strong E) (sem : SingleEntryAfterDeletion E)
    (cycle : SimpleCycle E a xs) (m : Nat) (vertices : List V)
    (S : V → Prop) (e : V) (bound : vertices.length ≤ m)
    (cover : ∀ v, S v → v ∈ vertices) (he : S e) (outsideRoot : ¬ S root)
    (entry : ∀ u v, ¬ S u → S v → E u v → v = e)
    (cycleIn : ∀ v, v ∈ xs → S v) :
    ∃ d, d ∈ xs ∧ ∀ w, w ∈ xs → Dominates E root d w := by
  classical
  induction m using Nat.strongRecOn generalizing vertices S e with
  | ind m ih =>
      by_cases contains : e ∈ xs
      · exact ⟨e, contains, fun w hw =>
          common_entry_dominates entry outsideRoot (cycleIn w hw)⟩
      · have aMem := walk_start_mem_of_nonempty cycle.walk cycle.nonempty
        have ae : a ≠ e := by
          intro eq
          subst a
          exact contains aMem
        have absent : e ∉ xs ++ [a] := by
          simpa only [List.mem_append, List.mem_singleton, not_or] using
            And.intro contains (Ne.symm ae)
        have deletedWalk := walk_avoiding_vertex cycle.walk absent
        let T : V → Prop := DeletedSCC E e a
        have childIn : ∀ v, v ∈ xs → T v := by
          intro v hv
          have ne : v ≠ e := by
            intro eq
            subst v
            exact contains hv
          exact ⟨ne, closed_walk_same_scc deletedWalk hv⟩
        have sub : ∀ v, T v → S v := by
          intro v hv
          exact ((scc_class_exact entry (cycleIn a aMem)).mp hv.2).1
        obtain ⟨f, hf, childEntry⟩ := sem_deleted_scc_entry strong sem ae
        let smaller := vertices.filter (fun v => decide (v ≠ e))
        have smallCover : ∀ v, T v → v ∈ smaller := by
          intro v hv
          simp only [smaller, List.mem_filter, decide_eq_true_eq]
          exact ⟨cover v (sub v hv), hv.1⟩
        have le : smaller.length ≤ vertices.length := List.length_filter_le _ _
        have notEq : smaller.length ≠ vertices.length := by
          intro same
          have every := List.length_filter_eq_length_iff.mp same
          have impossible := every e (cover e he)
          simp at impossible
        have decreases : smaller.length < m := by omega
        exact ih smaller.length decreases smaller T f (Nat.le_refl _)
          smallCover hf (fun h => outsideRoot (sub root h)) childEntry childIn

/-- Sufficiency of SEM, stated in terms of the independently proved
cycle-header characterization. -/
theorem sem_implies_all_root_hu {E : V → V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (sem : SingleEntryAfterDeletion E) :
    ∀ root, HUreducible E root := by
  intro root
  apply cycle_headers_hu
  intro a xs cycle
  by_cases contains : root ∈ xs
  · exact ⟨root, contains, fun w _ => dominates_root E root w⟩
  · have aMem := walk_start_mem_of_nonempty cycle.walk cycle.nonempty
    have ar : a ≠ root := by
      intro eq
      subst a
      exact contains aMem
    have absent : root ∉ xs ++ [a] := by
      simpa only [List.mem_append, List.mem_singleton, not_or] using
        And.intro contains (Ne.symm ar)
    have deletedWalk := walk_avoiding_vertex cycle.walk absent
    let S : V → Prop := DeletedSCC E root a
    have cycleIn : ∀ v, v ∈ xs → S v := by
      intro v hv
      have ne : v ≠ root := by
        intro eq
        subst v
        exact contains hv
      exact ⟨ne, closed_walk_same_scc deletedWalk hv⟩
    obtain ⟨e, he, entry⟩ := sem_deleted_scc_entry strong sem ar
    exact sem_region_cycle_header strong sem cycle vertices.length vertices S e
      (Nat.le_refl _) (fun v _ => complete v) he (fun h => h.1 rfl) entry cycleIn

/-- The manuscript's SEM theorem for finite graphs and HU reducibility. -/
theorem all_root_hu_iff_sem {E : V → V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) :
    (∀ root, HUreducible E root) ↔ SingleEntryAfterDeletion E :=
  ⟨all_root_hu_implies_sem vertices complete strong,
    sem_implies_all_root_hu vertices complete strong⟩

theorem finite_all_root_hu_iff_sem {n : Nat} (G : Adjacency n)
    (strong : StrongGraph G) :
    (∀ root, HUreducible (Arc G) root) ↔ SingleEntryAfterDeletion (Arc G) := by
  exact all_root_hu_iff_sem (List.finRange n) (fun _ => by simp) strong

end ReducibleFlow.Formal

