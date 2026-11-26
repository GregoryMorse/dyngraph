module
public import OeisOptionalDAGMarginals
public import BipartiteColumnChoices
public import MarkedDAGRelabeling
public import MarkedDAGOptionStatistics
public import SetPartitionCoefficients
public import MomentInversionCorollary
public import PrueferWordSums

@[expose] public section

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u w
variable {A : Type u} {B : Type w}

noncomputable def dagIndegreeOneStatistic (vertices : FiniteListing B) (E : B → B → Prop) : Nat :=
  selectionSize vertices.elements (fun vertex => graphInDegree vertices E vertex = 1)

noncomputable def A398871EntryNumber (n : Nat) : Nat :=
  ((acyclicGraphListing (finListing n)).elements.map (fun graph =>
    dagIndegreeOneStatistic (finListing n) graph.val)).sum

noncomputable def dagIndegreeOneSourceNumber (vertices : FiniteListing B) (sources : Nat) : Nat := by
  classical
  exact ((acyclicGraphListing vertices).elements.map (fun graph =>
    if selectionSize vertices.elements (Source graph.val) = sources then dagIndegreeOneStatistic vertices graph.val else 0)).sum

abbrev DagMarkedColumnChoice (rows : FiniteListing A) (needed : Prop) (degree : Nat) :=
  {chosen : RequiredColumnChoice A needed // selectionSize rows.elements chosen.val = degree}

noncomputable def dagMarkedColumnChoiceListing (rows : FiniteListing A) (needed : Prop) (degree : Nat) :
    FiniteListing (DagMarkedColumnChoice rows needed degree) :=
  subtypeListing (requiredColumnChoiceListing rows needed) _

def dagMarkedColumnChoiceSubsetLabels (rows : FiniteListing A) (needed : Prop) (degree : Nat)
    (guard : needed → 0 < degree) :
    LabelIso (DagMarkedColumnChoice rows needed degree)
      {chosen : A → Prop // selectionSize rows.elements chosen = degree} where
  forward chosen := ⟨chosen.val.val, chosen.property⟩
  backward chosen := ⟨⟨chosen.val, fun required =>
    (selection_size_positive_iff_exists rows chosen.val).mp (by rw [chosen.property]; exact guard required)⟩,
      chosen.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem dag_arbitrary_MARKED_column_choice_ENTIRE_count (rows : FiniteListing A)
    (needed : Prop) (degree : Nat) (guard : needed → 0 < degree) :
    finiteCardinality ⟨dagMarkedColumnChoiceListing rows needed degree⟩ = Binomial rows.elements.length degree := by
  let labels := dagMarkedColumnChoiceSubsetLabels rows needed degree guard
  rw [cardinality_bijection _ ⟨subsetSizeListing rows degree⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse,
    finite_subset_size_count]

abbrev DagMarkedRequiredMatrix (rows : FiniteListing A) (required : B → Prop) (mark : B) (degree : Nat) :=
  {edges : RequiredColumns A B required // selectionSize rows.elements (fun a => edges.val a mark) = degree}

noncomputable def dagMarkedRequiredMatrixListing (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) (mark : B) (degree : Nat) :
    FiniteListing (DagMarkedRequiredMatrix rows required mark degree) :=
  subtypeListing (requiredColumnsListing rows targets required) _

/-- The actual marked column and every other physical column are independent;
this split places no sink condition on the mark or on the core graph. -/
noncomputable def dagMarkedRequiredMatrixLabels (rows : FiniteListing A)
    (required : B → Prop) (mark : B) (degree : Nat) :
    LabelIso (DagMarkedRequiredMatrix rows required mark degree)
      (DagMarkedColumnChoice rows (required mark) degree ×
        RequiredColumns A {b : B // b ≠ mark} (fun b => required b.val)) := by
  classical
  exact {
    forward := fun edges =>
      (⟨⟨fun a => edges.val.val a mark, edges.val.property mark⟩, edges.property⟩,
        ⟨fun a b => edges.val.val a b.val, fun b need => edges.val.property b.val need⟩)
    backward := fun data =>
      ⟨⟨fun a b => if same : b = mark then data.fst.val.val a else data.snd.val a ⟨b, same⟩,
        fun b need => by
          by_cases same : b = mark
          · subst b
            obtain ⟨a, hit⟩ := data.fst.val.property need
            exact ⟨a, by simpa only [dite_true] using hit⟩
          · obtain ⟨a, hit⟩ := data.snd.property ⟨b, same⟩ need
            exact ⟨a, by simpa only [dite_eq_right same] using hit⟩⟩,
        by simpa only [dite_true] using data.fst.property⟩
    left_inverse := by
      intro edges
      apply Subtype.ext
      apply Subtype.ext
      funext a b
      by_cases same : b = mark
      · subst b; simp only [dite_true]
      · simp only [dite_eq_right same]
    right_inverse := by
      intro data
      apply Prod.ext
      · apply Subtype.ext
        apply Subtype.ext
        funext a
        simp only [dite_true]
      · apply Subtype.ext
        funext a b
        simp only [dite_eq_right b.property] }

theorem dag_arbitrary_MARKED_required_matrix_ENTIRE_physical_column_count
    (rows : FiniteListing A) (targets : FiniteListing B) (required : B → Prop) (mark : B) (degree : Nat)
    (guard : required mark → 0 < degree) :
    finiteCardinality ⟨dagMarkedRequiredMatrixListing rows targets required mark degree⟩ =
      Binomial rows.elements.length degree *
        finiteCardinality ⟨requiredColumnsListing rows (subtypeListing targets (fun b => b ≠ mark))
          (fun b => required b.val)⟩ := by
  let labels := dagMarkedRequiredMatrixLabels rows required mark degree
  rw [cardinality_bijection _ ⟨productListing (dagMarkedColumnChoiceListing rows (required mark) degree)
      (requiredColumnsListing rows (subtypeListing targets (fun b => b ≠ mark)) (fun b => required b.val))⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse,
    cardinality_product ⟨dagMarkedColumnChoiceListing rows (required mark) degree⟩
      ⟨requiredColumnsListing rows (subtypeListing targets (fun b => b ≠ mark)) (fun b => required b.val)⟩,
    dag_arbitrary_MARKED_column_choice_ENTIRE_count rows (required mark) degree guard]

theorem dag_arbitrary_MARKED_uniform_column_PRODUCT (labels : List B) (required : B → Prop) (hit free : Nat) :
    (labels.map (fun b => if required b then hit else free)).prod =
      hit ^ selectionSize labels required * free ^ (labels.length - selectionSize labels required) := by
  classical
  induction labels with
  | nil => simp [selectionSize]
  | cons b labels ih =>
    have bounded := selection_size_bound labels required
    by_cases needed : required b
    · simp only [List.map_cons, List.prod_cons, needed, ite_true, ih]
      have size : selectionSize (b :: labels) required = selectionSize labels required + 1 := by
        simp [selectionSize, needed]
      rw [size, List.length_cons, show labels.length + 1 - (selectionSize labels required + 1) =
        labels.length - selectionSize labels required from by omega, Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    · simp only [List.map_cons, List.prod_cons, needed, ite_false, ih]
      have size : selectionSize (b :: labels) required = selectionSize labels required := by
        simp [selectionSize, needed]
      rw [size, List.length_cons, show labels.length + 1 - selectionSize labels required =
        (labels.length - selectionSize labels required) + 1 from by omega, Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem dag_arbitrary_MARKED_required_matrix_ALL_scalar_factors
    (rows : FiniteListing A) (targets : FiniteListing B) (required : B → Prop) (mark : B) (degree : Nat)
    (guard : required mark → 0 < degree) :
    finiteCardinality ⟨dagMarkedRequiredMatrixListing rows targets required mark degree⟩ =
      Binomial rows.elements.length degree *
        (2 ^ rows.elements.length - 1) ^
          selectionSize (subtypeListing targets (fun b => b ≠ mark)).elements (fun b => required b.val) *
        2 ^ (rows.elements.length *
          ((subtypeListing targets (fun b => b ≠ mark)).elements.length -
            selectionSize (subtypeListing targets (fun b => b ≠ mark)).elements (fun b => required b.val))) := by
  classical
  rw [dag_arbitrary_MARKED_required_matrix_ENTIRE_physical_column_count rows targets required mark degree guard,
    required_columns_count, dag_arbitrary_MARKED_uniform_column_PRODUCT, ← Nat.pow_mul, Nat.mul_assoc]


theorem dag_arbitrary_mark_indicator_sum (vertices : FiniteListing B) (selected : B → Prop) [DecidablePred selected] :
    (vertices.elements.map (fun b => if selected b then 1 else 0)).sum = selectionSize vertices.elements selected := by
  have counted := weighted_subtype_sum vertices selected (fun _ => 1)
  rw [sum_map_constant, Nat.mul_one, selection_size_listing] at counted
  exact counted.symm

theorem dag_arbitrary_mark_column_complement_sources (targets : FiniteListing B)
    (required : B → Prop) (mark : B) :
    selectionSize (subtypeListing targets (fun b => b ≠ mark)).elements (fun b => required b.val) =
      selectionSize targets.elements required - (if required mark then 1 else 0) := by
  let others := subtypeListing targets (fun b => b ≠ mark)
  have split := selection_size_marked_relabel targets (optionListing others) (sinkOptionLabels mark)
    required (fun b => required ((sinkOptionLabels mark).backward b)) (by intro b; rw [LabelIso.left_inverse])
  rw [selection_size_option_split] at split
  change selectionSize targets.elements required =
    (if required mark then 1 else 0) + selectionSize others.elements (fun b => required b.val) at split
  change selectionSize others.elements (fun b => required b.val) = _
  rw [split, Nat.add_sub_cancel_left]

def dagIndegreeOneCoreFactor (k t m d : Nat) : Nat :=
  if d = 0 then k * (2 ^ k - 1) ^ (m - 1) * 2 ^ (k * (t - m))
  else if d = 1 then (2 ^ k - 1) ^ m * 2 ^ (k * (t - m - 1)) else 0

/-- Every indegree-one mark is allowed here, including vertices with outgoing arcs. -/
theorem dag_arbitrary_MARKED_all_matrices_indegree_one_factor
    (rows : FiniteListing A) (targets : FiniteListing B) (core : B → B → Prop) (mark : B) :
    ((requiredColumnsListing rows targets (Source core)).elements.map (fun edges =>
      if selectionSize rows.elements (fun a => edges.val a mark) + graphInDegree targets core mark = 1
      then 1 else 0)).sum =
      dagIndegreeOneCoreFactor rows.elements.length targets.elements.length
        (selectionSize targets.elements (Source core)) (graphInDegree targets core mark) := by
  have others := dag_arbitrary_mark_column_complement_sources targets (Source core) mark
  have length := split_root_complement_size targets mark
  by_cases zero : graphInDegree targets core mark = 0
  · have source : Source core mark := (graph_in_degree_zero_iff_source targets core mark).mp zero
    have flags : (fun edges : RequiredColumns A B (Source core) =>
        selectionSize rows.elements (fun a => edges.val a mark) + graphInDegree targets core mark = 1) =
      (fun edges => selectionSize rows.elements (fun a => edges.val a mark) = 1) := by
      funext edges; simp only [show graphInDegree targets core mark = 0 from zero, Nat.add_zero]
    refine (dag_arbitrary_mark_indicator_sum (requiredColumnsListing rows targets (Source core))
      (fun edges : RequiredColumns A B (Source core) =>
        selectionSize rows.elements (fun a => edges.val a mark) + graphInDegree targets core mark = 1)).trans ?_
    refine (congrArg (fun P : RequiredColumns A B (Source core) → Prop =>
      selectionSize (requiredColumnsListing rows targets (Source core)).elements P) flags).trans ?_
    rw [← selection_size_listing]
    erw [← cardinality_from_listing ⟨dagMarkedRequiredMatrixListing rows targets (Source core) mark 1⟩
      (dagMarkedRequiredMatrixListing rows targets (Source core) mark 1)]
    rw [dag_arbitrary_MARKED_required_matrix_ALL_scalar_factors rows targets (Source core) mark 1 (by intro _; omega)]
    rw [if_pos source] at others
    rw [others, length, binomial_one_column]
    unfold dagIndegreeOneCoreFactor
    rw [if_pos zero]
    have positive : 0 < selectionSize targets.elements (Source core) :=
      (selection_size_positive_iff_exists targets (Source core)).mpr ⟨mark, source⟩
    have bounds := selection_size_bound targets.elements (Source core)
    have exponents : targets.elements.length - 1 - (selectionSize targets.elements (Source core) - 1) =
      targets.elements.length - selectionSize targets.elements (Source core) := by omega
    rw [exponents]
  · by_cases one : graphInDegree targets core mark = 1
    · have nonsource : ¬ Source core mark := fun source => zero ((graph_in_degree_zero_iff_source targets core mark).mpr source)
      have flags : (fun edges : RequiredColumns A B (Source core) =>
          selectionSize rows.elements (fun a => edges.val a mark) + graphInDegree targets core mark = 1) =
        (fun edges => selectionSize rows.elements (fun a => edges.val a mark) = 0) := by
        funext edges
        apply propext
        rw [show graphInDegree targets core mark = 1 from one]
        omega
      refine (dag_arbitrary_mark_indicator_sum (requiredColumnsListing rows targets (Source core))
        (fun edges : RequiredColumns A B (Source core) =>
          selectionSize rows.elements (fun a => edges.val a mark) + graphInDegree targets core mark = 1)).trans ?_
      refine (congrArg (fun P : RequiredColumns A B (Source core) → Prop =>
        selectionSize (requiredColumnsListing rows targets (Source core)).elements P) flags).trans ?_
      rw [← selection_size_listing]
      erw [← cardinality_from_listing ⟨dagMarkedRequiredMatrixListing rows targets (Source core) mark 0⟩
        (dagMarkedRequiredMatrixListing rows targets (Source core) mark 0)]
      rw [dag_arbitrary_MARKED_required_matrix_ALL_scalar_factors rows targets (Source core) mark 0 (by intro h; exact False.elim (nonsource h))]
      rw [if_neg nonsource, Nat.sub_zero] at others
      rw [others, length, binomial_zero_column, Nat.one_mul]
      unfold dagIndegreeOneCoreFactor
      rw [if_neg zero, if_pos one]
      have exponents : targets.elements.length - 1 - selectionSize targets.elements (Source core) =
        targets.elements.length - selectionSize targets.elements (Source core) - 1 := by omega
      rw [exponents]
    · have impossible (edges : RequiredColumns A B (Source core)) :
          ¬ selectionSize rows.elements (fun a => edges.val a mark) + graphInDegree targets core mark = 1 := by
        change ¬ _ + graphInDegree targets core mark = 1
        omega
      simp only [if_neg (impossible _), sum_map_zero_weights, dagIndegreeOneCoreFactor, if_neg zero, if_neg one]


def dagIndegreeOneLayerKernel (k t m one : Nat) : Nat :=
  m * (k * (2 ^ k - 1) ^ (m - 1) * 2 ^ (k * (t - m))) +
    one * ((2 ^ k - 1) ^ m * 2 ^ (k * (t - m - 1)))

theorem dag_arbitrary_MARKED_core_all_vertex_factor_SUM
    (targets : FiniteListing B) (core : B → B → Prop) (k : Nat) :
    (targets.elements.map (fun mark => dagIndegreeOneCoreFactor k targets.elements.length
      (selectionSize targets.elements (Source core)) (graphInDegree targets core mark))).sum =
      dagIndegreeOneLayerKernel k targets.elements.length (selectionSize targets.elements (Source core))
        (dagIndegreeOneStatistic targets core) := by
  have weights (mark : B) : dagIndegreeOneCoreFactor k targets.elements.length
      (selectionSize targets.elements (Source core)) (graphInDegree targets core mark) =
    (if Source core mark then 1 else 0) *
        (k * (2 ^ k - 1) ^ (selectionSize targets.elements (Source core) - 1) *
          2 ^ (k * (targets.elements.length - selectionSize targets.elements (Source core)))) +
      (if graphInDegree targets core mark = 1 then 1 else 0) *
        ((2 ^ k - 1) ^ selectionSize targets.elements (Source core) *
          2 ^ (k * (targets.elements.length - selectionSize targets.elements (Source core) - 1))) := by
    unfold dagIndegreeOneCoreFactor
    by_cases zero : graphInDegree targets core mark = 0
    · have source := (graph_in_degree_zero_iff_source targets core mark).mp zero
      simp [zero, source]
    · have source : ¬ Source core mark := fun hit => zero ((graph_in_degree_zero_iff_source targets core mark).mpr hit)
      by_cases one : graphInDegree targets core mark = 1 <;> simp [zero, source, one]
  rw [show (targets.elements.map (fun mark => dagIndegreeOneCoreFactor k targets.elements.length
        (selectionSize targets.elements (Source core)) (graphInDegree targets core mark))).sum =
      (targets.elements.map (fun mark =>
        (if Source core mark then 1 else 0) *
          (k * (2 ^ k - 1) ^ (selectionSize targets.elements (Source core) - 1) *
            2 ^ (k * (targets.elements.length - selectionSize targets.elements (Source core)))) +
        (if graphInDegree targets core mark = 1 then 1 else 0) *
          ((2 ^ k - 1) ^ selectionSize targets.elements (Source core) *
            2 ^ (k * (targets.elements.length - selectionSize targets.elements (Source core) - 1))))).sum
        from congrArg List.sum (List.map_congr_left (fun mark _ => weights mark)),
    sum_map_add_weights, sum_map_mul_right_nat, sum_map_mul_right_nat,
    dag_arbitrary_mark_indicator_sum, dag_arbitrary_mark_indicator_sum]
  rfl

theorem dag_arbitrary_MARKED_exact_source_columns_ALL_indegree_one_vertices
    (first : FiniteListing A) (second : FiniteListing B) (graph : ExactDAGSourceLayerGraph A B) :
    dagIndegreeOneStatistic (sumListing first second) graph.val =
      (second.elements.map (fun mark =>
        if selectionSize first.elements (fun a => (exactDAGSourceColumnsLabels.forward graph).snd.val a mark) +
          graphInDegree second (exactDAGSourceColumnsLabels.forward graph).fst.val mark = 1 then 1 else 0)).sum := by
  have whole := source_layer_relation_roundtrip graph.val graph.property.2.1
  have flags : (fun vertex => graphInDegree (sumListing first second) graph.val vertex = 1) =
      Sum.elim (fun _ : A => False) (fun mark =>
        selectionSize first.elements (fun a => graph.val (.inl a) (.inr mark)) +
          graphInDegree second (fun b c => graph.val (.inr b) (.inr c)) mark = 1) := by
    funext vertex
    apply propext
    cases vertex with
    | inl a =>
      have zero := (graph_in_degree_zero_iff_source (sumListing first second) graph.val (.inl a)).mpr
        (graph.property.2.1 a)
      simp only [zero, Nat.zero_ne_one, Sum.elim_inl]
    | inr mark =>
      have degree := source_layer_mark_indegree first second
        (fun b c => graph.val (.inr b) (.inr c)) (fun a b => graph.val (.inl a) (.inr b)) mark
      rw [whole] at degree
      exact degree ▸ Iff.rfl
  unfold dagIndegreeOneStatistic
  rw [flags, selection_size_marked_sum]
  have empty : selectionSize first.elements (fun _ => False) = 0 := by simp [selectionSize]
  rw [empty, Nat.zero_add, ← dag_arbitrary_mark_indicator_sum]
  rfl

/-- Complete physical graph/columns inverse maps are used before summing. -/
theorem dag_arbitrary_MARKED_ENTIRE_exact_source_layer_weight
    (first : FiniteListing A) (second : FiniteListing B) :
    ((exactDAGSourceLayerGraphListing first second).elements.map (fun graph =>
      dagIndegreeOneStatistic (sumListing first second) graph.val)).sum =
      ((acyclicGraphListing second).elements.map (fun core =>
        dagIndegreeOneLayerKernel first.elements.length second.elements.length
          (selectionSize second.elements (Source core.val)) (dagIndegreeOneStatistic second core.val))).sum := by
  have moved := weighted_sum_relabel (exactDAGSourceLayerGraphListing first second)
    (exactDAGSourceColumnsListing first second) exactDAGSourceColumnsLabels
    (fun graph => dagIndegreeOneStatistic (sumListing first second) graph.val)
    (fun data => (second.elements.map (fun mark =>
      if selectionSize first.elements (fun a => data.snd.val a mark) + graphInDegree second data.fst.val mark = 1
      then 1 else 0)).sum)
    (dag_arbitrary_MARKED_exact_source_columns_ALL_indegree_one_vertices first second)
  refine moved.trans ?_
  unfold exactDAGSourceColumnsListing
  rw [weighted_sigma_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro core _
  rw [sum_map_exchange]
  refine (congrArg List.sum (List.map_congr_left (fun mark _ =>
    dag_arbitrary_MARKED_all_matrices_indegree_one_factor first second core.val mark))).trans
      (dag_arbitrary_MARKED_core_all_vertex_factor_SUM second core.val first.elements.length)


def dagArbitraryGraphLabels (labels : LabelIso A B) : LabelIso (DAGraph A) (DAGraph B) where
  forward := transportDAG labels
  backward := transportDAG labels.symm
  left_inverse := transported_dag_roundtrip labels
  right_inverse := transported_dag_roundtrip labels.symm

theorem dag_arbitrary_MARKED_indegree_one_statistic_relabel
    (first : FiniteListing A) (second : FiniteListing B) (labels : LabelIso A B) (graph : DAGraph A) :
    dagIndegreeOneStatistic first graph.val = dagIndegreeOneStatistic second (transportDAG labels graph).val :=
  selection_size_marked_relabel first second labels _ _ (fun vertex => by
    rw [← transported_dag_mark_indegree first second labels graph vertex])

theorem dag_arbitrary_MARKED_source_weighted_number_relabel
    (first : FiniteListing A) (second : FiniteListing B) (labels : LabelIso A B) (sources : Nat) :
    dagIndegreeOneSourceNumber first sources = dagIndegreeOneSourceNumber second sources := by
  unfold dagIndegreeOneSourceNumber
  apply weighted_sum_relabel _ _ (dagArbitraryGraphLabels labels)
  intro graph
  change (if selectionSize first.elements (Source graph.val) = sources then _ else 0) =
    (if selectionSize second.elements (Source (transportDAG labels graph).val) = sources then _ else 0)
  rw [transported_dag_source_count first second labels graph,
    dag_arbitrary_MARKED_indegree_one_statistic_relabel first second labels graph]
  rfl

theorem dag_arbitrary_MARKED_source_weighted_number_BY_size (vertices : FiniteListing B) (sources : Nat) :
    dagIndegreeOneSourceNumber vertices sources =
      dagIndegreeOneSourceNumber (finListing vertices.elements.length) sources :=
  dag_arbitrary_MARKED_source_weighted_number_relabel vertices _ (listingLabelIso vertices) sources

theorem dag_arbitrary_SOURCE_indicator_BY_size (vertices : FiniteListing B) (sources : Nat) :
    ((acyclicGraphListing vertices).elements.map (fun graph =>
      if selectionSize vertices.elements (Source graph.val) = sources then 1 else 0)).sum =
      optionalDagSourceNumber vertices.elements.length sources := by
  have moved := weighted_sum_relabel (acyclicGraphListing vertices)
    (acyclicGraphListing (finListing vertices.elements.length)) (dagArbitraryGraphLabels (listingLabelIso vertices))
    (fun graph => if selectionSize vertices.elements (Source graph.val) = sources then 1 else 0)
    (fun graph => if selectionSize (finListing vertices.elements.length).elements (Source graph.val) = sources then 1 else 0)
    (fun graph => by rw [transported_dag_source_count vertices _ (listingLabelIso vertices) graph]; rfl)
  refine moved.trans ?_
  rw [dag_arbitrary_mark_indicator_sum, ← selection_size_listing]
  exact (cardinality_from_listing _ (optionalDagSourceListing vertices.elements.length sources)).symm

theorem dag_arbitrary_weighted_source_bins (vertices : FiniteListing B) (weight : DAGraph B → Nat) (value : Nat → Nat) :
    ((acyclicGraphListing vertices).elements.map (fun graph =>
      weight graph * value (selectionSize vertices.elements (Source graph.val)))).sum =
      NatPrefixSum (vertices.elements.length + 1) (fun m =>
        ((acyclicGraphListing vertices).elements.map (fun graph =>
          if selectionSize vertices.elements (Source graph.val) = m then weight graph else 0)).sum * value m) := by
  let tag : DAGraph B → Fin (vertices.elements.length + 1) := fun graph =>
    ⟨selectionSize vertices.elements (Source graph.val), Nat.lt_succ_of_le (selection_size_bound _ _)⟩
  have each (graph : DAGraph B) : weight graph * value (tag graph).val =
      ((finListing (vertices.elements.length + 1)).elements.map (fun m =>
        if m = tag graph then weight graph * value (tag graph).val else 0)).sum :=
    (sum_map_single_weight (finListing _).nodup (tag graph) ((finListing _).complete _) _).symm
  refine (congrArg List.sum (List.map_congr_left (fun graph _ => each graph))).trans ?_
  rw [sum_map_exchange]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  have weights : (fun graph : DAGraph B => if m = tag graph then weight graph * value (tag graph).val else 0) =
      (fun graph => (if selectionSize vertices.elements (Source graph.val) = m.val then weight graph else 0) * value m.val) := by
    funext graph
    by_cases same : selectionSize vertices.elements (Source graph.val) = m.val
    · have eq : m = tag graph := Fin.ext same.symm
      simp only [eq, if_pos rfl, show selectionSize vertices.elements (Source graph.val) = (tag graph).val from rfl, if_true]
    · have different : m ≠ tag graph := fun eq => same (congrArg Fin.val eq).symm
      simp only [if_neg different, if_neg same, Nat.zero_mul]
  rw [weights, sum_map_mul_right_nat]

def dagIndegreeOneLayerSum (source one : Nat → Nat → Nat) (k t : Nat) : Nat :=
  NatPrefixSum (t + 1) (fun m =>
    source t m * (m * (k * (2 ^ k - 1) ^ (m - 1) * 2 ^ (k * (t - m)))) +
    one t m * ((2 ^ k - 1) ^ m * 2 ^ (k * (t - m - 1))))

theorem dag_arbitrary_MARKED_ENTIRE_exact_source_layer_BY_size
    (first : FiniteListing A) (second : FiniteListing B) :
    ((exactDAGSourceLayerGraphListing first second).elements.map (fun graph =>
      dagIndegreeOneStatistic (sumListing first second) graph.val)).sum =
      dagIndegreeOneLayerSum optionalDagSourceNumber
        (fun t m => dagIndegreeOneSourceNumber (finListing t) m) first.elements.length second.elements.length := by
  rw [dag_arbitrary_MARKED_ENTIRE_exact_source_layer_weight]
  unfold dagIndegreeOneLayerKernel
  rw [sum_map_add_weights]
  have left := dag_arbitrary_weighted_source_bins second (fun _ => 1)
    (fun m => m * (first.elements.length * (2 ^ first.elements.length - 1) ^ (m - 1) *
      2 ^ (first.elements.length * (second.elements.length - m))))
  simp only [Nat.one_mul] at left
  rw [left, dag_arbitrary_weighted_source_bins second (fun graph => dagIndegreeOneStatistic second graph.val)
    (fun m => (2 ^ first.elements.length - 1) ^ m * 2 ^ (first.elements.length * (second.elements.length - m - 1)))]
  unfold NatPrefixSum dagIndegreeOneLayerSum
  rw [← sum_map_add_weights]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  dsimp only
  rw [dag_arbitrary_SOURCE_indicator_BY_size second m.val]
  change _ + dagIndegreeOneSourceNumber second m.val * _ = _
  rw [dag_arbitrary_MARKED_source_weighted_number_BY_size]


theorem dag_arbitrary_MARKED_original_complete_SOURCE_support_sum
    (vertices : FiniteListing B) (sources : Nat) :
    dagIndegreeOneSourceNumber vertices sources =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        if selectionSize vertices.elements selected = sources then
          dagIndegreeOneLayerSum optionalDagSourceNumber
            (fun t m => dagIndegreeOneSourceNumber (finListing t) m)
            (selectionSize vertices.elements selected) (vertices.elements.length - selectionSize vertices.elements selected)
        else 0)).sum := by
  have tagged := weighted_sum_relabel (acyclicGraphListing vertices) (dagSourceSupportsListing vertices)
    (dagSourceSupportLabels B)
    (fun graph => if selectionSize vertices.elements (Source graph.val) = sources then
      dagIndegreeOneStatistic vertices graph.val else 0)
    (fun data => if selectionSize vertices.elements data.fst = sources then
      dagIndegreeOneStatistic vertices data.snd.val.val else 0) (fun _ => rfl)
  refine tagged.trans ?_
  unfold dagSourceSupportsListing
  rw [weighted_sigma_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  by_cases hit : selectionSize vertices.elements selected = sources
  · simp only [if_pos hit]
    let first := subtypeListing vertices selected
    let second := subtypeListing vertices (fun v => ¬ selected v)
    have transported := weighted_sum_relabel (sourceSupportedDAGListing vertices selected)
      (exactDAGSourceLayerGraphListing first second) (sourceSupportExactLayerLabels selected)
      (fun graph => dagIndegreeOneStatistic vertices graph.val.val)
      (fun graph => dagIndegreeOneStatistic (sumListing first second) graph.val)
      (fun graph => dag_arbitrary_MARKED_indegree_one_statistic_relabel vertices (sumListing first second)
        (predicateLabelIso selected) graph.val)
    refine transported.trans ?_
    rw [dag_arbitrary_MARKED_ENTIRE_exact_source_layer_BY_size]
    have sizes := subset_and_complement_size vertices selected
    have sizeFirst : first.elements.length = selectionSize vertices.elements selected := selection_size_listing vertices selected
    have sizeSecond : second.elements.length = vertices.elements.length - selectionSize vertices.elements selected := by
      change (subtypeListing vertices selected).elements.length + second.elements.length = vertices.elements.length at sizes
      rw [sizeFirst] at sizes
      omega
    rw [sizeFirst, sizeSecond]
  · simp only [if_neg hit, sum_map_zero_weights]

theorem dag_arbitrary_natural_prefix_SINGLE (bound chosen : Nat) (within : chosen < bound) (value : Nat → Nat) :
    NatPrefixSum bound (fun j => if j = chosen then value j else 0) = value chosen := by
  let index : Fin bound := ⟨chosen, within⟩
  have weights : (fun j : Fin bound => if j.val = chosen then value j.val else 0) =
      (fun j => if j = index then value chosen else 0) := by
    funext j
    by_cases same : j.val = chosen
    · have equal : j = index := Fin.ext same
      simp [same, equal, index]
    · have different : j ≠ index := fun eq => same (congrArg Fin.val eq)
      simp only [if_neg same, if_neg different]
  unfold NatPrefixSum
  rw [weights]
  exact sum_map_single_weight (finListing bound).nodup index ((finListing bound).complete _) _

/-- The support is the complete actual source set, not an assumed grammar. -/
theorem dag_arbitrary_MARKED_ALL_order_original_SOURCE_recurrence
    (vertices : FiniteListing B) (sources : Nat) (within : sources ≤ vertices.elements.length) :
    dagIndegreeOneSourceNumber vertices sources =
      Binomial vertices.elements.length sources *
        dagIndegreeOneLayerSum optionalDagSourceNumber
          (fun t m => dagIndegreeOneSourceNumber (finListing t) m) sources (vertices.elements.length - sources) := by
  rw [dag_arbitrary_MARKED_original_complete_SOURCE_support_sum,
    subset_natural_size_sum vertices (fun j => if j = sources then
      dagIndegreeOneLayerSum optionalDagSourceNumber
        (fun t m => dagIndegreeOneSourceNumber (finListing t) m) j (vertices.elements.length - j) else 0)]
  change NatPrefixSum (vertices.elements.length + 1) (fun j => Binomial vertices.elements.length j *
    (if j = sources then dagIndegreeOneLayerSum optionalDagSourceNumber
      (fun t m => dagIndegreeOneSourceNumber (finListing t) m) j (vertices.elements.length - j) else 0)) = _
  have masks : (fun j => Binomial vertices.elements.length j *
      (if j = sources then dagIndegreeOneLayerSum optionalDagSourceNumber
        (fun t m => dagIndegreeOneSourceNumber (finListing t) m) j (vertices.elements.length - j) else 0)) =
    (fun j => if j = sources then Binomial vertices.elements.length j *
      dagIndegreeOneLayerSum optionalDagSourceNumber
        (fun t m => dagIndegreeOneSourceNumber (finListing t) m) j (vertices.elements.length - j) else 0) := by
    funext j
    by_cases same : j = sources <;> simp only [same, if_true, if_false, Nat.mul_zero]
  rw [masks, dag_arbitrary_natural_prefix_SINGLE _ sources (by omega)]


theorem dag_arbitrary_MARKED_source_ZERO_boundary (vertices : FiniteListing B) :
    dagIndegreeOneSourceNumber vertices 0 = 0 := by
  have each (graph : DAGraph B) :
      (if selectionSize vertices.elements (Source graph.val) = 0 then dagIndegreeOneStatistic vertices graph.val else 0) = 0 := by
    by_cases hit : selectionSize vertices.elements (Source graph.val) = 0
    · have empty : ∀ vertex : B, False := by
        intro vertex
        have positive := dag_source_count_positive vertices vertex graph
        omega
      have noVertices := finite_listing_empty vertices empty
      rw [if_pos hit, dagIndegreeOneStatistic, noVertices]
      rfl
    · rw [if_neg hit]
  unfold dagIndegreeOneSourceNumber
  exact (congrArg List.sum (List.map_congr_left (fun graph _ => each graph))).trans (sum_map_zero_weights _)

theorem dag_arbitrary_MARKED_source_FULL_or_ABOVE_boundary
    (vertices : FiniteListing B) (sources : Nat) (wide : vertices.elements.length ≤ sources) :
    dagIndegreeOneSourceNumber vertices sources = 0 := by
  have each (graph : DAGraph B) :
      (if selectionSize vertices.elements (Source graph.val) = sources then dagIndegreeOneStatistic vertices graph.val else 0) = 0 := by
    by_cases hit : selectionSize vertices.elements (Source graph.val) = sources
    · have bound := selection_size_bound vertices.elements (Source graph.val)
      have full : selectionSize vertices.elements (Source graph.val) = vertices.elements.length := by omega
      have allSources := (selection_size_full_iff vertices (Source graph.val)).mp full
      have zero (mark : B) := (graph_in_degree_zero_iff_source vertices graph.val mark).mpr (allSources mark)
      rw [if_pos hit]
      unfold dagIndegreeOneStatistic
      have flags : (fun mark => graphInDegree vertices graph.val mark = 1) = (fun _ => False) := by
        funext mark
        apply propext
        rw [zero mark]
        simp
      rw [flags]
      simp [selectionSize]
    · rw [if_neg hit]
  unfold dagIndegreeOneSourceNumber
  exact (congrArg List.sum (List.map_congr_left (fun graph _ => each graph))).trans (sum_map_zero_weights _)

/-- A strict-size recursive arithmetic evaluator; no graph enumeration occurs. -/
def dagIndegreeOneSourceNativeWith (source : Nat → Nat → Nat) (n sources : Nat) : Nat :=
  if sources = 0 ∨ n ≤ sources then 0 else
    Binomial n sources * NatPrefixSum (n - sources + 1) (fun m =>
      source (n - sources) m *
        (m * (sources * (2 ^ sources - 1) ^ (m - 1) * 2 ^ (sources * (n - sources - m)))) +
      dagIndegreeOneSourceNativeWith source (n - sources) m *
        ((2 ^ sources - 1) ^ m * 2 ^ (sources * (n - sources - m - 1))))
termination_by n
decreasing_by omega

/-- Its only external operands are the already certified genuine DAG source counts. -/
theorem dag_arbitrary_MARKED_ENTIRE_recursive_native_exact
    (source : Nat → Nat → Nat) (correct : ∀ n m, source n m = optionalDagSourceNumber n m) (n sources : Nat) :
    dagIndegreeOneSourceNativeWith source n sources = dagIndegreeOneSourceNumber (finListing n) sources := by
  induction n using Nat.strongRecOn generalizing sources with
  | ind n ih =>
    rw [dagIndegreeOneSourceNativeWith]
    by_cases boundary : sources = 0 ∨ n ≤ sources
    · rw [if_pos boundary]
      rcases boundary with zero | wide
      · subst sources
        exact (dag_arbitrary_MARKED_source_ZERO_boundary (finListing n)).symm
      · exact (dag_arbitrary_MARKED_source_FULL_or_ABOVE_boundary (finListing n) sources
          (by rw [fin_listing_length]; exact wide)).symm
    · rw [if_neg boundary]
      have positive : 0 < sources := by omega
      have within : sources ≤ (finListing n).elements.length := by rw [fin_listing_length]; omega
      rw [dag_arbitrary_MARKED_ALL_order_original_SOURCE_recurrence (finListing n) sources within, fin_listing_length]
      apply congrArg (fun value => Binomial n sources * value)
      unfold dagIndegreeOneLayerSum NatPrefixSum
      apply congrArg List.sum
      apply List.map_congr_left
      intro m _
      dsimp only
      rw [correct, ih (n - sources) (by omega)]

def A398871Native (n : Nat) : Nat :=
  NatPrefixSum (n + 1) (fun sources => dagIndegreeOneSourceNativeWith optionalDagSourceNative n sources)

def A398871CachedNative (requests : List Nat) (n : Nat) : Nat :=
  NatPrefixSum (n + 1) (fun sources =>
    dagIndegreeOneSourceNativeWith (optionalDagSourceCachedNative requests) n sources)

theorem a398871_ALL_original_graphs_total_IS_complete_source_marginal_SUM (n : Nat) :
    A398871EntryNumber n = NatPrefixSum (n + 1) (fun sources => dagIndegreeOneSourceNumber (finListing n) sources) := by
  have bins := dag_arbitrary_weighted_source_bins (finListing n)
    (fun graph => dagIndegreeOneStatistic (finListing n) graph.val) (fun _ => 1)
  simp only [Nat.mul_one, fin_listing_length] at bins
  exact bins

theorem a398871_ENTIRE_literal_all_vertex_count_native_and_actual_SOURCE_cached_exports
    (n : Nat) (requests : List Nat) :
    A398871Native n = A398871EntryNumber n ∧ A398871CachedNative requests n = A398871EntryNumber n := by
  have cold : ∀ t m, optionalDagSourceNative t m = optionalDagSourceNumber t m := fun t m =>
    (optional_DAG_ENTIRE_source_marginal_native_and_cached_exports t m []).1
  have cached : ∀ t m, optionalDagSourceCachedNative requests t m = optionalDagSourceNumber t m := fun t m =>
    (optional_DAG_ENTIRE_source_marginal_native_and_cached_exports t m requests).2
  rw [a398871_ALL_original_graphs_total_IS_complete_source_marginal_SUM]
  constructor
  · unfold A398871Native NatPrefixSum
    exact congrArg List.sum (List.map_congr_left (fun sources _ =>
      dag_arbitrary_MARKED_ENTIRE_recursive_native_exact optionalDagSourceNative cold n sources.val))
  · unfold A398871CachedNative NatPrefixSum
    exact congrArg List.sum (List.map_congr_left (fun sources _ =>
      dag_arbitrary_MARKED_ENTIRE_recursive_native_exact (optionalDagSourceCachedNative requests) cached n sources.val))

abbrev OptionalDAGIndegreeOneMarked (n : Nat) :=
  Sigma (fun graph : DAGraph (Fin n) => {mark : Fin n // graphInDegree (finListing n) graph.val mark = 1})

noncomputable def optionalDagIndegreeOneMarkedListing (n : Nat) : FiniteListing (OptionalDAGIndegreeOneMarked n) :=
  sigmaListing (acyclicGraphListing (finListing n))
    (fun graph => subtypeListing (finListing n) (fun mark => graphInDegree (finListing n) graph.val mark = 1))

theorem a398871_ENTIRE_entry_IS_cardinality_of_ALL_graph_vertex_pairs_without_sink_restriction (n : Nat) :
    A398871EntryNumber n = finiteCardinality ⟨optionalDagIndegreeOneMarkedListing n⟩ := by
  rw [cardinality_sigma (acyclicGraphListing (finListing n))
    (fun graph => ⟨subtypeListing (finListing n) (fun mark => graphInDegree (finListing n) graph.val mark = 1)⟩)
    ⟨optionalDagIndegreeOneMarkedListing n⟩]
  unfold A398871EntryNumber dagIndegreeOneStatistic
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  rw [cardinality_from_listing, selection_size_listing]

def A398871NativeTable (bound : Nat) : List Nat := optionalDagOffsetNativeTable A398871Native 0 bound

theorem a398871_ENTIRE_published_offset_ZERO_whole_table_export (bound : Nat) :
    (A398871NativeTable bound).length = bound + 1 ∧
    ∀ n : Nat, n ≤ bound → (A398871NativeTable bound).getD n 0 = A398871EntryNumber n := by
  have table := optional_DAG_ENTIRE_offset_native_table_length_and_getter A398871Native 0 bound
  refine ⟨by simpa [A398871NativeTable] using table.1, ?_⟩
  intro n within
  have getter := table.2 n (by omega) within
  simpa only [A398871NativeTable, Nat.sub_zero,
    (a398871_ENTIRE_literal_all_vertex_count_native_and_actual_SOURCE_cached_exports n []).1] using getter


theorem a398871_exact_initial_TWO_values : A398871Native 0 = 0 ∧ A398871Native 1 = 0 := by
  have zero (n : Nat) (small : n ≤ 1) (sources : Nat) :
      dagIndegreeOneSourceNativeWith optionalDagSourceNative n sources = 0 := by
    rw [dagIndegreeOneSourceNativeWith, if_pos (show sources = 0 ∨ n ≤ sources from by omega)]
  have count (n : Nat) (small : n ≤ 1) : A398871Native n = 0 := by
    unfold A398871Native NatPrefixSum
    simp only [zero n small, sum_map_zero_weights]
  exact ⟨count 0 (by omega), count 1 (by omega)⟩

def optionalDagIndegreeAdapterSequence (entry : String) (bound : Nat) : Option (List Nat) :=
  if entry = "A398871" then some (A398871NativeTable bound) else none

theorem a398871_LITERAL_ID_native_selector (bound : Nat) :
    optionalDagIndegreeAdapterSequence "A398871" bound = some (A398871NativeTable bound) := by
  simp [optionalDagIndegreeAdapterSequence]

theorem a398871_unknown_ID_fails_closed (entry : String) (bound : Nat) (unknown : entry ≠ "A398871") :
    optionalDagIndegreeAdapterSequence entry bound = none := by
  simp [optionalDagIndegreeAdapterSequence, unknown]

end ReducibleFlow.Formal

