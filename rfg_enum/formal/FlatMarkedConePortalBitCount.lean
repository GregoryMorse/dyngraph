module
public import FlatMarkedConeNativeCount

@[expose] public section

/-! The portal bit of a sink-cover is free exactly when the portal is not a sink. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

theorem flat_marked_cover_portal_bit_count (vertices : FiniteListing V) (required : V → Prop)
    (root : V) (absent : ¬ required root) :
    finiteCardinality ⟨subtypeListing (coverPredicateListing vertices required) (fun cover => cover.val root)⟩ =
      2 ^ (vertices.elements.length - selectionSize vertices.elements required - 1) ∧
    finiteCardinality ⟨subtypeListing (coverPredicateListing vertices required) (fun cover => ¬ cover.val root)⟩ =
      2 ^ (vertices.elements.length - selectionSize vertices.elements required - 1) := by
  let covers := coverPredicateListing vertices required
  let on := subtypeListing covers (fun cover => cover.val root)
  let off := subtypeListing covers (fun cover => ¬ cover.val root)
  let flip : CoverPredicate required → CoverPredicate required := fun cover =>
    ⟨fun v => if v = root then ¬ cover.val v else cover.val v, by
      intro v needed
      have different : v ≠ root := fun same => absent (same ▸ needed)
      exact (ite_eq_right different).symm ▸ cover.property v needed⟩
  have twice : ∀ cover, flip (flip cover) = cover := by
    intro cover
    apply Subtype.ext
    funext v
    by_cases same : v = root <;> simp [flip, same]
  have countEq : finiteCardinality ⟨on⟩ = finiteCardinality ⟨off⟩ := by
    exact cardinality_bijection _ _
      (fun cover => ⟨flip cover.val, by simpa [flip] using cover.property⟩)
      (fun cover => ⟨flip cover.val, by simpa [flip] using cover.property⟩)
      (fun cover => Subtype.ext (twice cover.val)) (fun cover => Subtype.ext (twice cover.val))
  have split := cardinality_predicate_split ⟨covers⟩ (fun cover => cover.val root) ⟨on⟩ ⟨off⟩
  have freePositive : 0 < vertices.elements.length - selectionSize vertices.elements required := by
    have positive := (selection_size_positive_iff_exists vertices (fun v => ¬ required v)).mpr ⟨root, absent⟩
    have complete := selection_size_complement vertices.elements required
    omega
  have power : 2 ^ (vertices.elements.length - selectionSize vertices.elements required) =
      2 * 2 ^ (vertices.elements.length - selectionSize vertices.elements required - 1) := by
    have size : vertices.elements.length - selectionSize vertices.elements required =
        (vertices.elements.length - selectionSize vertices.elements required - 1) + 1 := by omega
    conv => lhs; rw [size, Nat.pow_succ]
    exact Nat.mul_comm _ _
  rw [cover_predicate_count vertices required, power, countEq] at split
  exact ⟨by omega, by omega⟩

theorem flat_marked_cone_portal_not_sink (vertices : FiniteListing V) (root : V)
    (other : ∃ v, v ≠ root) (cone : FlatMarkedConeData V root) : ¬ Sink cone.fst.val.val root := by
  intro sink
  obtain ⟨v, different⟩ := other
  obtain ⟨s, source, reached⟩ := dag_source_reaches vertices cone.fst.val.property v
  have same := (cone.fst.property s).mp source
  subst s
  exact different (reach_from_sink_eq sink reached)

theorem flat_marked_cover_portal_weighted_sum (vertices : FiniteListing V) (required : V → Prop)
    (root : V) (absent : ¬ required root) (onValue offValue : Int) :
    ((coverPredicateListing vertices required).elements.map (fun cover =>
      if cover.val root then onValue else offValue)).sum =
    (2 ^ (vertices.elements.length - selectionSize vertices.elements required - 1) : Nat) *
      (onValue + offValue) := by
  have pointwise : (fun cover : CoverPredicate required => if cover.val root then onValue else offValue) =
      (fun cover => (if cover.val root then (1 : Int) else 0) * onValue +
        (if ¬ cover.val root then (1 : Int) else 0) * offValue) := by
    funext cover
    by_cases selected : cover.val root <;> simp [selected]
  rw [pointwise, sum_map_add_integer, sum_map_mul_right_integer, sum_map_mul_right_integer,
    finite_listing_indicator_count_integer, finite_listing_indicator_count_integer,
    (flat_marked_cover_portal_bit_count vertices required root absent).1,
    (flat_marked_cover_portal_bit_count vertices required root absent).2, Int.mul_add]

noncomputable def flatMarkedConePortalDegree (vertices : FiniteListing V) (root : V)
    (cone : FlatMarkedConeData V root) : Nat :=
  selectionSize vertices.elements (fun v => cone.fst.val.val root v) + (if cone.snd.val root then 1 else 0)

noncomputable def flatMarkedConePortalDegreeCount (vertices : FiniteListing V) (root : V) (j : Nat) : Nat :=
  finiteCardinality ⟨subtypeListing (flatMarkedConeListing vertices root)
    (fun cone => flatMarkedConePortalDegree vertices root cone = j)⟩

theorem flat_marked_cone_portal_degree_weighted_count (vertices : FiniteListing V) (root : V)
    (other : ∃ v, v ≠ root) (j : Nat) :
    (flatMarkedConePortalDegreeCount vertices root j : Int) =
    ((subtypeListing (dagraphListing vertices) (fun dag => ∀ c, Source dag.val c ↔ c = root)).elements.map
      (fun dag => (2 ^ (vertices.elements.length - selectionSize vertices.elements (Sink dag.val.val) - 1) : Nat) *
        ((if selectionSize vertices.elements (fun v => dag.val.val root v) + 1 = j then (1 : Int) else 0) +
         (if selectionSize vertices.elements (fun v => dag.val.val root v) = j then (1 : Int) else 0)))).sum := by
  unfold flatMarkedConePortalDegreeCount
  rw [← finite_listing_indicator_count_integer (flatMarkedConeListing vertices root)
    (fun cone => flatMarkedConePortalDegree vertices root cone = j)]
  unfold flatMarkedConeListing
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro dag _
  have absent : ¬ Sink dag.val.val root :=
    flat_marked_cone_portal_not_sink vertices root other ⟨dag, ⟨fun _ => True, fun _ _ => True.intro⟩⟩
  have pointwise : (fun cover : CoverPredicate (Sink dag.val.val) =>
      if flatMarkedConePortalDegree vertices root ⟨dag, cover⟩ = j then (1 : Int) else 0) =
      (fun cover => if cover.val root then
        (if selectionSize vertices.elements (fun v => dag.val.val root v) + 1 = j then 1 else 0)
        else (if selectionSize vertices.elements (fun v => dag.val.val root v) = j then 1 else 0)) := by
    funext cover
    by_cases selected : cover.val root <;> simp [flatMarkedConePortalDegree, selected]
  rw [pointwise]
  exact flat_marked_cover_portal_weighted_sum vertices (Sink dag.val.val) root absent _ _

def flatMarkedConePortalNative (n j : Nat) : Int :=
  if n = 1 then (if j = 1 then 1 else 0) else
    IntPrefixSum (n + 1) (fun d => IntPrefixSum (n + 1) (fun t =>
      singleSourceSinkTable n d t * (2 ^ (n - t - 1) : Nat) *
        ((if d + 1 = j then 1 else 0) + (if d = j then 1 else 0))))

theorem flat_marked_cone_portal_native_count (n j : Nat) :
    (flatMarkedConePortalDegreeCount (sumListing unitListing (finListing (n + 1))) (.inl ()) j : Int) =
      flatMarkedConePortalNative (n + 2) j := by
  let vertices := sumListing unitListing (finListing (n + 1))
  have size : vertices.elements.length = n + 2 := by
    simp [vertices, sumListing, unitListing, fin_listing_length]
  have other : ∃ v : Sum Unit (Fin (n + 1)), v ≠ .inl () :=
    ⟨.inr ⟨0, by omega⟩, by intro same; cases same⟩
  rw [flat_marked_cone_portal_degree_weighted_count vertices (.inl ()) other j]
  have relabel := weighted_sum_relabel_integer
    (subtypeListing (dagraphListing vertices) (fun dag => ∀ c, Source dag.val c ↔ c = Sum.inl ()))
    (fixedSingleSourceDAGListing (finListing (n + 1)))
    ({ forward := id, backward := id, left_inverse := fun _ => rfl,
       right_inverse := fun _ => rfl } : LabelIso (FixedSingleSourceDAG (Fin (n + 1))) (FixedSingleSourceDAG (Fin (n + 1))))
    (fun graph => (2 ^ (vertices.elements.length - selectionSize vertices.elements (Sink graph.val.val) - 1) : Nat) *
      ((if selectionSize vertices.elements (fun v => graph.val.val (.inl ()) v) + 1 = j then (1 : Int) else 0) +
       (if selectionSize vertices.elements (fun v => graph.val.val (.inl ()) v) = j then (1 : Int) else 0)))
    (fun graph => (2 ^ (vertices.elements.length - selectionSize vertices.elements (Sink graph.val.val) - 1) : Nat) *
      ((if selectionSize vertices.elements (fun v => graph.val.val (.inl ()) v) + 1 = j then (1 : Int) else 0) +
       (if selectionSize vertices.elements (fun v => graph.val.val (.inl ()) v) = j then (1 : Int) else 0)))
    (fun _ => rfl)
  rw [relabel, flat_marked_single_source_weighted_sum (finListing (n + 1))
    (fun d t => (2 ^ (vertices.elements.length - t - 1) : Nat) *
      ((if d + 1 = j then (1 : Int) else 0) + (if d = j then (1 : Int) else 0)))]
  change IntPrefixSum (vertices.elements.length + 1) _ = _
  rw [size]
  unfold flatMarkedConePortalNative
  rw [ite_eq_right (show n + 2 ≠ 1 by omega)]
  apply int_prefix_sum_congr
  intro d _
  apply int_prefix_sum_congr
  intro t _
  rw [single_source_sink_table_exact]
  exact (Int.mul_assoc _ _ _).symm

theorem flat_marked_cone_portal_singleton_count (j : Nat) :
    (flatMarkedConePortalDegreeCount (sumListing unitListing (finListing 0)) (.inl ()) j : Int) =
      flatMarkedConePortalNative 1 j := by
  let vertices := sumListing unitListing (finListing 0)
  have vertexUnique : ∀ v : Sum Unit (Fin 0), v = .inl () := by
    intro v
    rcases v with v | v
    · cases v; rfl
    · exact Fin.elim0 v
  let cone : FlatMarkedConeData (Sum Unit (Fin 0)) (.inl ()) :=
    ⟨⟨⟨fun _ _ => False, fun _ _ edge _ => edge⟩,
      fun v => ⟨fun _ => vertexUnique v, fun _ _ edge => edge⟩⟩,
      ⟨fun _ => True, fun _ _ => True.intro⟩⟩
  have unique : ∀ other : FlatMarkedConeData (Sum Unit (Fin 0)) (.inl ()), other = cone := by
    intro other
    rcases other with ⟨⟨⟨relation, acyclic⟩, source⟩, ⟨shots, coverage⟩⟩
    have relationEq : relation = fun _ _ => False := by
      funext a b
      apply propext
      constructor
      · intro edge
        have same : b = a := (vertexUnique b).trans (vertexUnique a).symm
        subst b
        exact acyclic a a edge .refl
      · exact False.elim
    have shotsEq : shots = fun _ => True := by
      funext v
      apply propext
      exact ⟨fun _ => True.intro, fun _ => coverage v (fun b edge => by change relation v b at edge; rw [relationEq] at edge; exact edge)⟩
    cases relationEq
    cases shotsEq
    rfl
  have listed := finite_listing_unique (flatMarkedConeListing vertices (.inl ())) cone unique
  have degree : flatMarkedConePortalDegree vertices (.inl ()) cone = 1 := by
    simp [flatMarkedConePortalDegree, cone, selectionSize]
  unfold flatMarkedConePortalDegreeCount
  rw [← finite_listing_indicator_count_integer (flatMarkedConeListing vertices (.inl ()))
    (fun code => flatMarkedConePortalDegree vertices (.inl ()) code = j), listed]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, degree]
  unfold flatMarkedConePortalNative
  rw [ite_eq_left rfl]
  by_cases same : j = 1 <;> simp [same, Eq.comm]

theorem flat_marked_cone_portal_all_positive_native_count (n j : Nat) :
    (flatMarkedConePortalDegreeCount (sumListing unitListing (finListing n)) (.inl ()) j : Int) =
      flatMarkedConePortalNative (n + 1) j := by
  cases n with
  | zero => exact flat_marked_cone_portal_singleton_count j
  | succ n => exact flat_marked_cone_portal_native_count n j

end ReducibleFlow.Formal

