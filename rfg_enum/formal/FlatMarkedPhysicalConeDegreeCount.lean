module
public import StandaloneValidHeaderFMMConeDegree

@[expose] public section

/-! Degree-refined cone counts on arbitrary physical label carriers, including
singleton cones. Rooted relabeling preserves the actual source outdegree. -/
namespace ReducibleFlow.Formal
universe u w
variable {V : Type u} {W : Type w}
open Classical

theorem flat_marked_cone_portal_degree_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) {h : V} {root : W} (roots : labels.forward h = root)
    (sourceOther : ∃ v, v ≠ h) (targetOther : ∃ v, v ≠ root) (j : Nat) :
    (flatMarkedConePortalDegreeCount source h j : Int) = (flatMarkedConePortalDegreeCount target root j : Int) := by
  rw [flat_marked_cone_portal_degree_weighted_count source h sourceOther,
    flat_marked_cone_portal_degree_weighted_count target root targetOther]
  apply weighted_sum_relabel_integer _ _ (flatMarkedSingleSourceDAGLabels labels roots)
  intro graph
  have size := bijection_listing_length source target labels.forward labels.backward labels.left_inverse labels.right_inverse
  have sinks := transported_dag_sink_count source target labels graph.val
  have degree := selection_size_marked_relabel source target labels
    (fun v => graph.val.val h v) (fun v => (transportDAG labels graph.val).val root v)
    (fun v => by
      rw [← roots]
      exact ((transportedRelationIso labels graph.val.val).edge_iff h v).symm)
  change (2 ^ (source.elements.length - selectionSize source.elements (Sink graph.val.val) - 1) : Nat) *
      ((if selectionSize source.elements (fun v => graph.val.val h v) + 1 = j then (1 : Int) else 0) +
       (if selectionSize source.elements (fun v => graph.val.val h v) = j then (1 : Int) else 0)) = _
  rw [size, sinks, degree]
  rfl

theorem flat_marked_physical_singleton_cone_degree_count (vertices : FiniteListing V) (portal : V)
    (unique : ∀ v, v = portal) (j : Nat) :
    (flatMarkedConePortalDegreeCount vertices portal j : Int) = flatMarkedConePortalNative 1 j := by
  let cone : FlatMarkedConeData V portal :=
    ⟨⟨⟨fun _ _ => False, fun _ _ edge _ => edge⟩,
      fun v => ⟨fun _ => unique v, fun _ _ edge => edge⟩⟩,
      ⟨fun _ => True, fun _ _ => True.intro⟩⟩
  have coneUnique : ∀ other : FlatMarkedConeData V portal, other = cone := by
    intro other
    rcases other with ⟨⟨⟨relation, acyclic⟩, source⟩, ⟨shots, coverage⟩⟩
    have relationEq : relation = fun _ _ => False := by
      funext a b
      apply propext
      constructor
      · intro edge
        have same : b = a := (unique b).trans (unique a).symm
        subst b
        exact acyclic a a edge .refl
      · exact False.elim
    have shotsEq : shots = fun _ => True := by
      funext v
      apply propext
      exact ⟨fun _ => True.intro, fun _ => coverage v
        (fun b edge => by change relation v b at edge; rw [relationEq] at edge; exact edge)⟩
    cases relationEq
    cases shotsEq
    rfl
  have listed := finite_listing_unique (flatMarkedConeListing vertices portal) cone coneUnique
  have degree : flatMarkedConePortalDegree vertices portal cone = 1 := by
    simp [flatMarkedConePortalDegree, cone, selectionSize]
  unfold flatMarkedConePortalDegreeCount
  rw [← finite_listing_indicator_count_integer (flatMarkedConeListing vertices portal)
    (fun code => flatMarkedConePortalDegree vertices portal code = j), listed]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, degree]
  unfold flatMarkedConePortalNative
  rw [ite_eq_left rfl]
  by_cases same : j = 1 <;> simp [same, Eq.comm]

theorem flat_marked_physical_cone_portal_degree_native_count (vertices : FiniteListing V)
    (portal : V) (j : Nat) : (flatMarkedConePortalDegreeCount vertices portal j : Int) =
      flatMarkedConePortalNative vertices.elements.length j := by
  by_cases other : ∃ v, v ≠ portal
  · let n := vertices.elements.length - 1
    let canonical := sumListing unitListing (finListing n)
    have positive := finite_listing_positive vertices portal
    have size : vertices.elements.length = canonical.elements.length := by
      simp only [canonical, sumListing, List.length_append, List.length_map, unitListing,
        List.length_cons, List.length_nil, fin_listing_length]
      dsimp only [n]; omega
    have large : 0 < n := by
      obtain ⟨v, different⟩ := other
      by_cases large : 0 < n
      · exact large
      · have small : vertices.elements.length ≤ 1 := by dsimp only [n] at large; omega
        cases found : vertices.elements with
        | nil => rw [found] at positive; simp only [List.length_nil] at positive; omega
        | cons first rest =>
          have empty : rest = [] := List.length_eq_zero_iff.mp (by
            rw [found] at small
            simp only [List.length_cons] at small
            omega)
          have pMember := vertices.complete portal
          have vMember := vertices.complete v
          simp only [found, empty, List.mem_singleton] at pMember vMember
          exact False.elim (different (vMember.trans pMember.symm))
    let labels := equalSizeRootedLabelIso vertices canonical size portal (.inl ())
    have roots : labels.forward portal = .inl () := equal_size_rooted_labels vertices canonical size
    have canonicalOther : ∃ v : Sum Unit (Fin n), v ≠ .inl () :=
      ⟨.inr ⟨0, large⟩, by intro same; cases same⟩
    rw [flat_marked_cone_portal_degree_count_relabel vertices canonical labels roots other canonicalOther j,
      flat_marked_cone_portal_all_positive_native_count n j]
    have fullSize : n + 1 = vertices.elements.length := by dsimp only [n]; omega
    rw [fullSize]
  · have unique : ∀ v, v = portal := by
      intro v
      by_cases same : v = portal
      · exact same
      · exact False.elim (other ⟨v, same⟩)
    have listed := finite_listing_unique vertices portal unique
    have size : vertices.elements.length = 1 := by rw [listed]; rfl
    rw [size]
    exact flat_marked_physical_singleton_cone_degree_count vertices portal unique j

end ReducibleFlow.Formal

