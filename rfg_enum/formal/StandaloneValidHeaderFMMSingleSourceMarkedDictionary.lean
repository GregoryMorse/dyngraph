module
public import StandaloneValidHeaderFMMSingleSourceMarkedKernel
public import StandaloneLabeledCfgSparseDictionary
public import MarkedSingleSourceBoundaries

@[expose] public section

/-! Exact six-coordinate sm3 default-zero getters and unique sparse writes. -/
namespace ReducibleFlow.Formal
open Classical

public theorem sm3KernelHighDegree (n m e d : Nat) (positive : 0 < m) (bounded : m ≤ n - 1)
    (optional : 0 < e → m < n - 1) (large : n ≤ d) (hit only : Bool) :
    markedSourceCoverKernel (n - 1) m e d hit only = 0 := by
  by_cases source : e = 0
  · subst e
    rw [marked_source_cover_kernel_source _ _ _ positive]
    have high : n - 1 - m < d - m := by omega
    simp only [sourceCoverDegreeKernel, ite_eq_left (show m ≤ d by omega), binomial_above _ _ high]
    split <;> rfl
  · rw [marked_source_cover_kernel_optional _ _ _ _ (by omega)]
    have high : n - 1 - 1 - m < d - m - bitValue hit := by
      have strict := optional (by omega)
      cases hit <;> simp only [bitValue] <;> omega
    rw [binomial_above _ _ high]
    split <;> rfl

theorem standalone_valid_header_fmm_sm3_literal_count_above_source_degree
    (n d l e o : Nat) (hit only : Bool) (large : n ≤ d) :
    MarkedSingleSourceNumber n d l e hit o only = 0 := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n =>
      have count := marked_single_source_table_exact (n + 2) d l e hit o only
      have zero : markedSingleSourceTable (n + 2) d l e hit o only = 0 := by
        unfold markedSingleSourceTable
        apply (int_prefix_sum_congr _ _ (fun _ => 0) ?_).trans (int_prefix_sum_constant_zero _)
        intro m _
        by_cases empty : markedDAGSourceSinkTable (n + 1) m l e o = 0
        · rw [empty, Int.zero_mul]
        · have positive : 0 < markedDAGSourceSinkTable (n + 1) m l e o := by
            have nonnegative := marked_dag_source_sink_table_nonnegative (n + 1) m l e o
            omega
          have bounds := standalone_valid_header_fmm_marked_native_source_bounds (n + 1) m l e o positive
          have kernel := sm3KernelHighDegree (n + 2) m e d bounds.1 bounds.2.1 bounds.2.2 large hit only
          have size : n + 2 - 1 = n + 1 := by omega
          rw [size] at kernel
          rw [kernel, Int.natCast_zero, Int.mul_zero]
      rw [zero] at count
      exact Int.ofNat_inj.mp count.symm

public theorem sm3CountOutside (n d l e o : Nat) (hit only : Bool)
    (outside : n ≤ d ∨ n ≤ l ∨ n ≤ e ∨ n ≤ o) :
    MarkedSingleSourceNumber n d l e hit o only = 0 := by
  rcases outside with degree | remainder
  · exact standalone_valid_header_fmm_sm3_literal_count_above_source_degree n d l e o hit only degree
  · cases n with
    | zero => rfl
    | succ n => cases n with
      | zero => rfl
      | succ n => exact marked_single_source_large_remainder_keys n d l e hit o only (by omega)

public theorem sm3InsertUnique (added : StandaloneValidHeaderFMMSingleSourceMarkedKey × Int)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) (unique : (table.map Prod.fst).Nodup) :
    ((weightedTableInsert added table).map Prod.fst).Nodup := by
  have written := standalone_cfg_dictionary_write_unique (added.1, standaloneCfgDictionaryRead table added.1 + added.2) table unique
  rw [standalone_cfg_dictionary_assignment_as_increment] at written
  exact written

public theorem sm3FoldInvariant {A B : Type} (property : B → Prop) (step : B → A → B)
    (indices : List A) (initial : B) (valid : property initial)
    (preserves : ∀ item, ∀ current, property current → property (step current item)) :
    property (indices.foldl step initial) := by
  induction indices generalizing initial with
  | nil => exact valid
  | cons head tail ih => exact ih _ (preserves head initial valid)

public theorem sm3DegreeUnique (n : Nat) (entry : StandaloneValidHeaderFMMMarkedKey × Int) (hit : Bool) (d : Nat)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMSingleSourceMarkedDegree n entry hit d table).map Prod.fst).Nodup := by
  unfold standaloneValidHeaderFMMSingleSourceMarkedDegree
  split <;> unfold standaloneValidHeaderFMMSingleSourceMarkedAdd <;> split
  · exact unique
  · exact sm3InsertUnique _ _ unique
  · exact unique
  · exact sm3InsertUnique _ _ unique

public theorem sm3DegreesUnique (n : Nat) (entry : StandaloneValidHeaderFMMMarkedKey × Int) (hit : Bool)
    (degrees : List Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMSingleSourceMarkedDegrees n entry hit degrees table).map Prod.fst).Nodup :=
  sm3FoldInvariant (fun current => (current.map Prod.fst).Nodup) _ degrees table unique
    (fun d current good => sm3DegreeUnique n entry hit d current good)

public theorem sm3ItemUnique (n : Nat) (entry : StandaloneValidHeaderFMMMarkedKey × Int)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMSingleSourceMarkedItem n table entry).map Prod.fst).Nodup := by
  unfold standaloneValidHeaderFMMSingleSourceMarkedItem
  split
  · exact sm3DegreesUnique _ _ _ _ _ unique
  · exact sm3FoldInvariant (fun current => (current.map Prod.fst).Nodup) _ _ table unique
      (fun hit current good => sm3DegreesUnique _ _ _ _ _ good)

theorem standalone_valid_header_fmm_sm3_produce_unique (n : Nat) (child : StandaloneValidHeaderFMMMarkedTable)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMSingleSourceMarkedProduce n child table).map Prod.fst).Nodup :=
  sm3FoldInvariant (fun current => (current.map Prod.fst).Nodup) _ child table unique
    (fun entry current good => sm3ItemUnique n entry current good)

public theorem sm3FourTagTotal (n a b c d : Nat) (value : Nat → Nat → Nat → Nat → Int)
    (outside : ∀ i j k l, n ≤ i ∨ n ≤ j ∨ n ≤ k ∨ n ≤ l → value i j k l = 0) :
    IntPrefixSum n (fun i => IntPrefixSum n (fun j => IntPrefixSum n (fun k => IntPrefixSum n (fun l =>
      if i = a ∧ j = b ∧ k = c ∧ l = d then value i j k l else 0)))) = value a b c d := by
  have inner (i : Nat) : IntPrefixSum n (fun j => IntPrefixSum n (fun k => IntPrefixSum n (fun l =>
      if i = a ∧ j = b ∧ k = c ∧ l = d then value i j k l else 0))) =
      if i = a then value i b c d else 0 := by
    by_cases same : i = a
    · simp only [same, true_and, ite_true]
      exact int_prefix_three_tag_total n b c d (value a) (fun j k l big => outside a j k l (Or.inr big))
    · simp only [same, false_and, ite_false, int_prefix_sum_constant_zero]
  exact (int_prefix_sum_congr n _ _ (fun i _ => inner i)).trans
    (int_prefix_selected_total n a (fun i => value i b c d) (fun big => outside a b c d (Or.inl big)))

theorem standalone_valid_header_fmm_sm3_actual_m3_WHOLE_literal_lookup {Other : Type}
    (n : Nat) (large : 2 ≤ n) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other)
    (valid : StandaloneValidHeaderFMMJointCacheModels cache) (d l e o : Nat) (hit only : Bool) :
    weightedTableLookup (standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache).1 (d,l,e,hit,o,only) =
      (MarkedSingleSourceNumber n d l e hit o only : Int) := by
  unfold weightedTableLookup
  have actual := (standalone_valid_header_fmm_sm3_actual_m3_literal_cardinality_observation n large cache valid
    (fun key => if key = (d,l,e,hit,o,only) then 1 else 0)).1
  refine actual.trans ?_
  have flags (a b c f : Nat) :
      ([false,true].map (fun sh => ([false,true].map (fun so =>
        (MarkedSingleSourceNumber n a b c sh f so : Int) *
          (if (a,b,c,sh,f,so) = (d,l,e,hit,o,only) then 1 else 0))).sum)).sum =
      if a = d ∧ b = l ∧ c = e ∧ f = o then (MarkedSingleSourceNumber n a b c hit f only : Int) else 0 := by
    cases hit <;> cases only <;>
      by_cases aa : a = d <;> by_cases bb : b = l <;> by_cases cc : c = e <;> by_cases ff : f = o <;>
      simp [aa,bb,cc,ff]
  have replaced := int_prefix_sum_congr n _ _ (fun a _ => int_prefix_sum_congr n _ _ (fun b _ =>
    int_prefix_sum_congr n _ _ (fun c _ => int_prefix_sum_congr n _ _ (fun f _ => flags a b c f))))
  exact replaced.trans (sm3FourTagTotal n d l e o
    (fun a b c f => (MarkedSingleSourceNumber n a b c hit f only : Int))
    (fun a b c f outside => by rw [sm3CountOutside n a b c f hit only outside]; rfl))

theorem standalone_valid_header_fmm_sm3_actual_m3_default_zero_dictionary {Other : Type}
    (n : Nat) (large : 2 ≤ n) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other)
    (valid : StandaloneValidHeaderFMMJointCacheModels cache) (d l e o : Nat) (hit only : Bool) :
    standaloneCfgDictionaryRead (standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache).1 (d,l,e,hit,o,only) =
      (MarkedSingleSourceNumber n d l e hit o only : Int) := by
  have unique : (((standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache).1).map Prod.fst).Nodup :=
    standalone_valid_header_fmm_sm3_produce_unique _ _ [] List.nodup_nil
  rw [standalone_cfg_dictionary_read_whole_lookup _ unique]
  exact standalone_valid_header_fmm_sm3_actual_m3_WHOLE_literal_lookup n large cache valid d l e o hit only

theorem standalone_valid_header_fmm_sm3_one_actual_empty {Other : Type}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMJointCacheModels cache) :
    (standaloneValidHeaderFMMSingleSourceMarkedFromM3 1 cache).1 = [] := by
  have child := standalone_valid_header_fmm_shared_m3_complete_models 0 cache valid.2
  have empty : (standaloneValidHeaderFMMSharedM3Query 0 cache).1 = [] := by
    cases entries : (standaloneValidHeaderFMMSharedM3Query 0 cache).1 with
    | nil => rfl
    | cons head tail =>
      have positive := child.2.1.2 head (by rw [entries]; exact List.mem_cons_self)
      rw [marked_dag_source_sink_table_zero] at positive
      omega
  change standaloneValidHeaderFMMSingleSourceMarkedProduce 1 (standaloneValidHeaderFMMSharedM3Query 0 cache).1 [] = []
  rw [empty]
  rfl

end ReducibleFlow.Formal

