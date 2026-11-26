module
public import SelfcoreWholeOriginalTerminalListingRecovery
public import NumericMultinomialWeights
public import LevelReturnShooterCoordinates
public import LevelNamedReturnCoordinateTables
public import FiniteWeightedObservationExt
public import LevelReducedReturnNativeTables
public import TowerOriginalIndependentPhysicalGraftPart09
import all TowerOriginalIndependentPhysicalGraftPart09

@[expose] public section

/-! FR465: ENTIRE original graph and all-fuel native census over ALL distinct
numeric physical profiles, with both naming divisions and reference independence.
Returned-node routed recurrence and SOURCE/cache/PROGRAM remain open. -/

set_option autoImplicit false


/-! FR548: complete all-sibling source census and exact ordered-children DP quotient. -/

set_option autoImplicit false


/-! FR549: whole physical child-stratum census with actual assembled-parent degrees. -/

set_option autoImplicit false

/-! FR550: whole ordinary-parent source census, including singleton/root
contributions, every child vertex, and exact independent source-tag fibers.
Varying-child W recurrence and whole PROGRAM joins remain open. -/

set_option autoImplicit false


/-! Refined ALL-child source census on the entire original returned graph domain. -/

set_option autoImplicit false


/-! FR552: full refined physical-label/profile grouping of the original returned-graph source census. -/

set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


/-! FR555: actual child hierarchies and complete selected-key source contraction. -/

set_option autoImplicit false
set_option autoImplicit false


/-! FR556: contracted hierarchy census, numeric profiles and mixed entry. -/

set_option autoImplicit false


/-! FR557: independent child W factorization, numeric physical normalization and whole parent census. -/

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false


/-! FR558: entire ordered child DP and actual physical graph/source bridge. -/

set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


/-! Original M own-tag and ordered-child production numerator census. -/

set_option autoImplicit false


/-! Actual M owner/entry, own tags and whole parent graph/source census. -/

set_option autoImplicit false


/-! Simultaneous actual child-row sorting and the literal M whole-parent census. -/

set_option autoImplicit false


/-! Actual sorted M allocation coefficients and whole-naming key division. -/

set_option autoImplicit false


/-! Production row support, exact fresh/profile/naming divisions and the whole original graph census. -/

set_option autoImplicit false


/-! Entire arithmetic ordered-row/full-output graph census. -/

set_option autoImplicit false


/-! FR565: literal raw M stock and complete dynamic-row/cached numerator join. -/

set_option autoImplicit false


/-! FR566: guarded arithmetic row stock to entire original graph/cached M recurrence. -/

set_option autoImplicit false


/-! FR567: entire complete-signature recursive W evaluator and actual physical graph census. -/

set_option autoImplicit false


/-! FR568: literal full-signature W source loops, exact group division and original graph census. -/

set_option autoImplicit false


/-! FR569: actual child-options/lift/children memo execution and whole physical child graph/source census. -/

set_option autoImplicit false


/-! FR570: genuine recursive global W memo, warm M groups and entire original physical graph census. -/

set_option autoImplicit false


/-! FR571: full original root degree census through both physical source/graph maps. -/

set_option autoImplicit false


/-! FR572: full original root degree profile census with actual color allocations and both naming divisions. -/

set_option autoImplicit false


/-! FR573: all numeric original-root degree classes and genuine warm R/recursive-child full-degree numerators. -/

set_option autoImplicit false


/-! FR574: exact hierarchy-inflatable root census; ordinary-degree scope correction and whole child-W contraction. -/

set_option autoImplicit false


/-! FR575: hierarchy-inflatable root profile census with BOTH naming divisions and ALL distinct numeric classes. -/


set_option autoImplicit false


/-! FR576: actual root R own/free boundary, whole physical W/source census and genuine flat-first R cache branch. -/


set_option autoImplicit false


/-! FR577: actual root sorted R allocation coefficients and ENTIRE original selected-output census over numeric profiles. -/


set_option autoImplicit false


/-! FR578: entire original root selected-output arithmetic sigma/J/sing census and exact complete-group J! division. -/

set_option autoImplicit false


/-! FR579: exact original root selected-output census through signed literal ordered-row iteration and complete-group J! division. -/

set_option autoImplicit false


/-! FR580: independent numeric root R outer/row stock, exact dynamic guard and ENTIRE original selected-output graph census. -/

set_option autoImplicit false


/-! FR581: complete cached R/whole-child root original graph census, runtime cache updates and exact group J! division. -/

set_option autoImplicit false


/-! FR582: ENTIRE original root graph flat-first source driver, literal guards, threaded cache and exact per-key division. -/

set_option autoImplicit false


/-! FR583: original selected-output graph census through public signed validation, cache routes, stores and cold absent-file execution. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every public cache value is judged by the original physical graph census.
No correctness of arbitrary disk payloads is inferred from their presence. -/
structure MarkedTowerRefinedDegreeContextModels {K V : Type} (cache : MarkedTowerRefinedDegreeContext K V) : Prop where
  runtime : MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedDegreeRuntimeView cache)
  closed : MarkedTowerSourceMemoModels MarkedTowerRefinedPublicDegreeTableCorrect
    (markedTowerNamespaceView markedTowerRefinedDegreeClosedSelect cache.tt)
  disk : ∀ disk,markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt=some disk →
    MarkedTowerSourceMemoModels MarkedTowerRefinedPublicDegreeTableCorrect disk

/-- Each source dictionary copy has exactly the stored content. Values are
immutable here; heap/aliasing behavior is outside this mathematical interface. -/
def markedTowerRefinedDegreeTableCopy (table : FiniteWeightedTable (List Int)) : FiniteWeightedTable (List Int) :=
  table.map (fun entry => (entry.1,entry.2))

theorem marked_tower_refined_public_degree_ENTIRE_copy_content (table : FiniteWeightedTable (List Int)) :
    markedTowerRefinedDegreeTableCopy table=table := by simp [markedTowerRefinedDegreeTableCopy]

/-- _deg_disk's actual absent-file branch; an initialized signed disk is reused. -/
noncomputable def markedTowerRefinedDegreeDiskLoad {K V : Type} (cache : MarkedTowerRefinedDegreeContext K V) :
    MarkedTowerDegreeDisk×MarkedTowerRefinedDegreeContext K V :=
  match markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt with
  | some disk => (disk,cache)
  | none => ([],{cache with tt := (markedTowerNamespaceStore markedTowerRefinedDegreeDiskSelect
      (fun entry => .disk entry.2) () [] cache.tt)})

/-- The public source's miss fallback executes the proved whole driver,
retaining all other TT rows and converting its literal natural degrees to ints. -/
noncomputable def markedTowerRefinedPublicDegreeMiss {K V : Type} (n s : Int)
    (cache : MarkedTowerRefinedDegreeContext K V) :
    FiniteWeightedTable (List Int)×MarkedTowerRefinedDegreeContext K V :=
  let run := markedTowerRootSourceRuntimeMiss (n-s).toNat (s-1).toNat (markedTowerRefinedDegreeRuntimeView cache)
  (weightedTablePushforward (fun word => word.map Int.ofNat) run.1,markedTowerRefinedDegreeInstallRuntime cache run.2)

/-- Literal public signed validation, degclosed lookup before disk loading,
disk-hit store, full miss store, and a result copy on each successful route. -/
noncomputable def markedTowerRefinedPublicDegreeQuery {K V : Type} (n s : Int)
    (cache : MarkedTowerRefinedDegreeContext K V) :
    Except (Int×Int) (FiniteWeightedTable (List Int))×MarkedTowerRefinedDegreeContext K V :=
  if s-1<1 ∨ n<s then (.error (n,s),cache) else
    match markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
    | some table => (.ok (markedTowerRefinedDegreeTableCopy table),cache)
    | none =>
      let loaded := markedTowerRefinedDegreeDiskLoad cache
      match markedTowerSourceMemoFind (n,s) loaded.1 with
      | some table => (.ok (markedTowerRefinedDegreeTableCopy table),{loaded.2 with tt := (
          markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect (fun entry => .closed entry.1 entry.2)
            (n,s) table loaded.2.tt)})
      | none =>
        let run := markedTowerRefinedPublicDegreeMiss n s loaded.2
        (.ok (markedTowerRefinedDegreeTableCopy run.1),{run.2 with tt := (
          markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect (fun entry => .closed entry.1 entry.2)
            (n,s) run.1 run.2.tt)})

/-- Any observable disjoint from W is retained by the non-W namespace view. -/
theorem marked_tower_refined_public_degree_ENTIRE_nonW_projection
    {K V A : Type} (select : MarkedTowerRefinedDegreeTTEntry K V → Option A)
    (outside : ∀ key table,select (.wd key table)=none) (tt : List (MarkedTowerRefinedDegreeTTEntry K V)) :
    markedTowerNamespaceView select (markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect tt)=
      markedTowerNamespaceView select tt := by
  induction tt with
  | nil => rfl
  | cons entry rest ih =>
    cases entry with
    | wd key table => simp only [markedTowerNamespaceView,markedTowerRefinedDegreeNonWSelect,outside key table,ih]
    | closed key table => simp only [markedTowerNamespaceView,markedTowerRefinedDegreeNonWSelect,ih]
    | disk disk => simp only [markedTowerNamespaceView,markedTowerRefinedDegreeNonWSelect,ih]
    | foreign key value => simp only [markedTowerNamespaceView,markedTowerRefinedDegreeNonWSelect,ih]

/-- Installing all executed helper updates preserves the public cache models
and does not invent correctness for any external signed disk table. -/
theorem marked_tower_refined_public_degree_ENTIRE_install_models
    {K V : Type} (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache)
    (runtime : MarkedTowerRefinedRuntimeCache) (runtimeValid : MarkedTowerRefinedRuntimeCacheModels runtime) :
    MarkedTowerRefinedDegreeContextModels (markedTowerRefinedDegreeInstallRuntime cache runtime) := by
  have installed := marked_tower_refined_public_degree_ENTIRE_runtime_namespace_install cache runtime
  have retained {A : Type} (select : MarkedTowerRefinedDegreeTTEntry K V → Option A)
      (outside : ∀ key table,select (.wd key table)=none) :
      markedTowerNamespaceView select (markedTowerRefinedDegreeInstallRuntime cache runtime).tt=
        markedTowerNamespaceView select cache.tt := by
    rw [←marked_tower_refined_public_degree_ENTIRE_nonW_projection select outside,installed.2,
      marked_tower_refined_public_degree_ENTIRE_nonW_projection select outside]
  constructor
  · rw [installed.1]; exact runtimeValid
  · rw [retained markedTowerRefinedDegreeClosedSelect (fun _ _ => rfl)]; exact valid.closed
  · intro disk found
    apply valid.disk disk
    rw [marked_tower_namespace_ENTIRE_lookup] at found ⊢
    rw [retained markedTowerRefinedDegreeDiskSelect (fun _ _ => rfl)] at found
    exact found

noncomputable def markedTowerRefinedDegreeStoreClosed {K V : Type}
    (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedDegreeContext K V) :
    MarkedTowerRefinedDegreeContext K V :=
  {cache with tt := (markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect
    (fun entry => .closed entry.1 entry.2) key table cache.tt)}

/-- Actual degclosed assignment changes that namespace alone, preserves every
helper, and makes the exact returned table available on the next lookup. -/
theorem marked_tower_refined_public_degree_ENTIRE_closed_assignment
    {K V : Type} (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedDegreeContext K V) :
    let stored := markedTowerRefinedDegreeStoreClosed key table cache
    markedTowerRefinedDegreeRuntimeView stored=markedTowerRefinedDegreeRuntimeView cache ∧
    markedTowerNamespaceView markedTowerRefinedDegreeClosedSelect stored.tt=
      markedTowerSourceMemoStore key table (markedTowerNamespaceView markedTowerRefinedDegreeClosedSelect cache.tt) ∧
    markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () stored.tt=
      markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt ∧
    markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect key stored.tt=some table := by
  dsimp only
  have retained {A : Type} (select : MarkedTowerRefinedDegreeTTEntry K V → Option A)
      (outside : ∀ k t,select (.closed k t)=none) :
      markedTowerNamespaceView select (markedTowerRefinedDegreeStoreClosed key table cache).tt=
        markedTowerNamespaceView select cache.tt := by
    exact marked_tower_namespace_ENTIRE_other_assignment markedTowerRefinedDegreeClosedSelect
      (fun entry => .closed entry.1 entry.2) select
      (by intro entry hit; cases entry <;> simp_all [markedTowerRefinedDegreeClosedSelect])
      (fun entry => outside entry.1 entry.2) key table cache.tt
  have assigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedDegreeClosedSelect
    (fun entry => MarkedTowerRefinedDegreeTTEntry.closed (K:=K) (V:=V) entry.1 entry.2) (fun _ => rfl) key table cache.tt
  refine ⟨?_,assigned,?_,?_⟩
  · unfold markedTowerRefinedDegreeRuntimeView
    change MarkedTowerRefinedRuntimeCache.mk _ _
      (markedTowerNamespaceView markedTowerRefinedDegreeWSelect (markedTowerRefinedDegreeStoreClosed key table cache).tt) _ _=_
    rw [retained markedTowerRefinedDegreeWSelect (fun _ _ => rfl)]
    rfl
  · rw [marked_tower_namespace_ENTIRE_lookup,marked_tower_namespace_ENTIRE_lookup,
      retained markedTowerRefinedDegreeDiskSelect (fun _ _ => rfl)]
  · unfold markedTowerRefinedDegreeStoreClosed
    rw [marked_tower_namespace_ENTIRE_lookup,assigned,marked_tower_source_memo_ENTIRE_stored_find]

/-- A correctly counted result stays correct when installed in the literal
shared degclosed namespace; all prior valid caches remain valid. -/
theorem marked_tower_refined_public_degree_ENTIRE_closed_store_models
    {K V : Type} (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedDegreeContext K V)
    (valid : MarkedTowerRefinedDegreeContextModels cache) (correct : MarkedTowerRefinedPublicDegreeTableCorrect key table) :
    MarkedTowerRefinedDegreeContextModels (markedTowerRefinedDegreeStoreClosed key table cache) := by
  have assigned := marked_tower_refined_public_degree_ENTIRE_closed_assignment key table cache
  constructor
  · rw [assigned.1]; exact valid.runtime
  · rw [assigned.2.1]
    exact marked_tower_source_memo_ENTIRE_store _ key table _ valid.closed correct
  · intro disk found
    exact valid.disk disk (assigned.2.2.1.symm.trans found)

/-- The real absent-file loader retains all helpers and all degclosed rows;
its result is installed at the shared degdisk key, with valid signed contents. -/
theorem marked_tower_refined_public_degree_ENTIRE_disk_load
    {K V : Type} (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache) :
    let run := markedTowerRefinedDegreeDiskLoad cache
    markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () run.2.tt=some run.1 ∧
    markedTowerRefinedDegreeRuntimeView run.2=markedTowerRefinedDegreeRuntimeView cache ∧
    markedTowerNamespaceView markedTowerRefinedDegreeClosedSelect run.2.tt=
      markedTowerNamespaceView markedTowerRefinedDegreeClosedSelect cache.tt ∧
    MarkedTowerSourceMemoModels MarkedTowerRefinedPublicDegreeTableCorrect run.1 ∧
    MarkedTowerRefinedDegreeContextModels run.2 := by
  unfold markedTowerRefinedDegreeDiskLoad
  cases found : markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt with
  | some disk => exact ⟨found,rfl,rfl,valid.disk disk found,valid⟩
  | none =>
    dsimp only
    let stored : MarkedTowerRefinedDegreeContext K V := {cache with tt :=
      (markedTowerNamespaceStore markedTowerRefinedDegreeDiskSelect (fun entry => .disk entry.2) () [] cache.tt)}
    have retained {A : Type} (select : MarkedTowerRefinedDegreeTTEntry K V → Option A)
        (outside : ∀ disk,select (.disk disk)=none) :
        markedTowerNamespaceView select stored.tt=markedTowerNamespaceView select cache.tt :=
      marked_tower_namespace_ENTIRE_other_assignment markedTowerRefinedDegreeDiskSelect
        (fun entry => .disk entry.2) select
        (by intro entry hit; cases entry <;> simp_all [markedTowerRefinedDegreeDiskSelect])
        (fun entry => outside entry.2) () [] cache.tt
    have assigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedDegreeDiskSelect
      (fun entry => MarkedTowerRefinedDegreeTTEntry.disk (K:=K) (V:=V) entry.2)
      (by intro entry; cases entry; rfl) () [] cache.tt
    have lookup : markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () stored.tt=some [] := by
      rw [marked_tower_namespace_ENTIRE_lookup,assigned,marked_tower_source_memo_ENTIRE_stored_find]
    have runtime : markedTowerRefinedDegreeRuntimeView stored=markedTowerRefinedDegreeRuntimeView cache := by
      unfold markedTowerRefinedDegreeRuntimeView
      change MarkedTowerRefinedRuntimeCache.mk _ _ (markedTowerNamespaceView markedTowerRefinedDegreeWSelect stored.tt) _ _=_
      rw [retained markedTowerRefinedDegreeWSelect (fun _ => rfl)]
    have closed := retained markedTowerRefinedDegreeClosedSelect (fun _ => rfl)
    have empty := marked_tower_source_memo_ENTIRE_empty MarkedTowerRefinedPublicDegreeTableCorrect
    refine ⟨lookup,runtime,closed,empty,?_,?_,?_⟩
    · rw [runtime]; exact valid.runtime
    · rw [closed]; exact valid.closed
    · intro disk hit
      have same : disk=[] := Option.some.inj (hit.symm.trans lookup)
      rw [same]; exact empty

/-- Runtime validity of the complete source driver needs no supplied physical
grammar or output population, even on arithmetic inputs outside public guards. -/
theorem marked_tower_root_R_ENTIRE_source_runtime_miss_cache_models
    (plain proper : Nat) (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache) :
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRootSourceRuntimeMiss plain proper cache).2 := by
  have flat := marked_tower_root_R_ENTIRE_source_runtime_flat_cache plain proper cache valid (fun _ => 0)
  have loop := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedRuntimeCacheModels
    (fun row : Nat×Nat×Nat => markedTowerRootSourceRuntimeDividedGroup plain proper row.1 row.2.1 row.2.2)
    (fun _ => []) (fun _ => 0) (markedTowerRootSourceGroups plain proper)
    (by
      intro row member state stateValid
      have bound := marked_tower_root_R_ENTIRE_source_group_bounds plain proper row member
      refine ⟨?_,?_⟩
      · simp [weightedTableObservation,sum_map_zero_integer]
      · exact (marked_tower_root_R_ENTIRE_source_guarded_runtime_group_observation
          plain proper row.1 row.2.1 row.2.2 bound.1 state stateValid (fun _ => 0)).2)
    (markedTowerRootSourceRuntimeFlat plain proper cache).2 flat.2
  exact loop.2

/-- The real full miss table satisfies the public contract for ALL original
physical label sets and signed consumers, and every modeled cache remains valid. -/
theorem marked_tower_refined_public_degree_ENTIRE_miss_original_contract
    {K V : Type} (n s : Int) (guard : ¬(s-1<1 ∨ n<s))
    (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache) :
    MarkedTowerRefinedPublicDegreeTableCorrect (n,s) (markedTowerRefinedPublicDegreeMiss n s cache).1 ∧
    MarkedTowerRefinedDegreeContextModels (markedTowerRefinedPublicDegreeMiss n s cache).2 := by
  constructor
  · constructor
    · have unique : (((markedTowerRootSourceRuntimeMiss (n-s).toNat (s-1).toNat
          (markedTowerRefinedDegreeRuntimeView cache)).1).map Prod.fst).Nodup :=
        marked_tower_source_table_compact_ENTIRE_unique _
      have mapped := nodup_map_on unique (fun a _ b _ (same : a.map Int.ofNat=b.map Int.ofNat) => by
        have recovered := congrArg (List.map Int.toNat) same
        simp only [List.map_map] at recovered
        change a.map (fun n => n)=b.map (fun n => n) at recovered
        simpa only [List.map_id'] using recovered)
      simpa only [markedTowerRefinedPublicDegreeMiss,weightedTablePushforward,List.map_map,Function.comp_def] using mapped
    · intro C vertices header marks sizeEq marksEq consume
      have total := marked_tower_original_root_ENTIRE_proper_color_total vertices header marks
      have plain : (n-s).toNat=(markedTowerNumericProperColorPool vertices header marks false).elements.length := by
        dsimp only at sizeEq marksEq; omega
      have proper : (s-1).toNat=(markedTowerNumericProperColorPool vertices header marks true).elements.length := by
        dsimp only at marksEq; omega
      unfold markedTowerRefinedPublicDegreeMiss
      rw [weighted_table_pushforward_observation,plain,proper]
      exact (marked_tower_root_R_ENTIRE_source_runtime_miss_original_graph_census vertices header marks
        (markedTowerRefinedDegreeRuntimeView cache) valid.runtime (fun word => consume (word.map Int.ofNat))).1
  · exact marked_tower_refined_public_degree_ENTIRE_install_models cache valid _
      (marked_tower_root_R_ENTIRE_source_runtime_miss_cache_models _ _ _ valid.runtime)

/-- Public invalid signed inputs return their exact ValueError payload before
any cache lookup or mutation, as in the original function. -/
theorem marked_tower_refined_public_degree_ENTIRE_invalid
    {K V : Type} (n s : Int) (invalid : s-1<1 ∨ n<s) (cache : MarkedTowerRefinedDegreeContext K V) :
    markedTowerRefinedPublicDegreeQuery n s cache=(.error (n,s),cache) := by
  simp only [markedTowerRefinedPublicDegreeQuery,ite_eq_left invalid]

/-- A degclosed hit returns a copy of the exact signed table and executes no
loader/helper update, even when unrelated disk payloads are present. -/
theorem marked_tower_refined_public_degree_ENTIRE_closed_hit
    {K V : Type} (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedDegreeContext K V)
    (table : FiniteWeightedTable (List Int))
    (found : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=some table) :
    markedTowerRefinedPublicDegreeQuery n s cache=(.ok table,cache) := by
  simp only [markedTowerRefinedPublicDegreeQuery,ite_eq_right guard,found,
    marked_tower_refined_public_degree_ENTIRE_copy_content]

/-- Disk-hit behavior retains the literal signed stored table and installs it
at degclosed; this equation alone asserts no external archive correctness. -/
theorem marked_tower_refined_public_degree_ENTIRE_disk_hit
    {K V : Type} (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedDegreeContext K V)
    (absent : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=none)
    (table : FiniteWeightedTable (List Int))
    (found : markedTowerSourceMemoFind (n,s) (markedTowerRefinedDegreeDiskLoad cache).1=some table) :
    markedTowerRefinedPublicDegreeQuery n s cache=
      (.ok table,markedTowerRefinedDegreeStoreClosed (n,s) table (markedTowerRefinedDegreeDiskLoad cache).2) := by
  simp only [markedTowerRefinedPublicDegreeQuery,ite_eq_right guard,absent,found,
    marked_tower_refined_public_degree_ENTIRE_copy_content,markedTowerRefinedDegreeStoreClosed]

/-- The genuine fallback is executed on the post-loader cache before its
complete result is stored; a copied result has precisely that stored content. -/
theorem marked_tower_refined_public_degree_ENTIRE_miss_route
    {K V : Type} (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedDegreeContext K V)
    (absent : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=none)
    (diskAbsent : markedTowerSourceMemoFind (n,s) (markedTowerRefinedDegreeDiskLoad cache).1=none) :
    markedTowerRefinedPublicDegreeQuery n s cache=
      let run := markedTowerRefinedPublicDegreeMiss n s (markedTowerRefinedDegreeDiskLoad cache).2
      (.ok run.1,markedTowerRefinedDegreeStoreClosed (n,s) run.1 run.2) := by
  simp only [markedTowerRefinedPublicDegreeQuery,ite_eq_right guard,absent,diskAbsent,
    marked_tower_refined_public_degree_ENTIRE_copy_content,markedTowerRefinedDegreeStoreClosed]

/-- EVERY valid public query returns an original-graph-correct table, leaves
all cache models valid, and stores precisely the returned table at degclosed.
The disk branch uses independently validated contents, never a lookup-as-proof. -/
theorem marked_tower_refined_public_degree_ENTIRE_valid_execution
    {K V : Type} (n s : Int) (guard : ¬(s-1<1 ∨ n<s))
    (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache) :
    let run := markedTowerRefinedPublicDegreeQuery n s cache
    ∃ table,run.1=.ok table ∧ MarkedTowerRefinedPublicDegreeTableCorrect (n,s) table ∧
      MarkedTowerRefinedDegreeContextModels run.2 ∧
      markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) run.2.tt=some table := by
  dsimp only
  cases found : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
  | some table =>
    rw [marked_tower_refined_public_degree_ENTIRE_closed_hit n s guard cache table found]
    refine ⟨table,rfl,?_,valid,found⟩
    apply marked_tower_source_memo_ENTIRE_find _ (n,s) _ valid.closed table
    exact (marked_tower_namespace_ENTIRE_lookup _ _ _).symm.trans found
  | none =>
    have loaded := marked_tower_refined_public_degree_ENTIRE_disk_load cache valid
    cases diskFound : markedTowerSourceMemoFind (n,s) (markedTowerRefinedDegreeDiskLoad cache).1 with
    | some table =>
      rw [marked_tower_refined_public_degree_ENTIRE_disk_hit n s guard cache found table diskFound]
      have correct := marked_tower_source_memo_ENTIRE_find _ (n,s) _ loaded.2.2.2.1 table diskFound
      have stored := marked_tower_refined_public_degree_ENTIRE_closed_assignment (n,s) table (markedTowerRefinedDegreeDiskLoad cache).2
      exact ⟨table,rfl,correct,marked_tower_refined_public_degree_ENTIRE_closed_store_models _ _ _ loaded.2.2.2.2 correct,
        stored.2.2.2⟩
    | none =>
      rw [marked_tower_refined_public_degree_ENTIRE_miss_route n s guard cache found diskFound]
      have run := marked_tower_refined_public_degree_ENTIRE_miss_original_contract n s guard
        (markedTowerRefinedDegreeDiskLoad cache).2 loaded.2.2.2.2
      have stored := marked_tower_refined_public_degree_ENTIRE_closed_assignment (n,s)
        (markedTowerRefinedPublicDegreeMiss n s (markedTowerRefinedDegreeDiskLoad cache).2).1
        (markedTowerRefinedPublicDegreeMiss n s (markedTowerRefinedDegreeDiskLoad cache).2).2
      exact ⟨_,rfl,run.1,marked_tower_refined_public_degree_ENTIRE_closed_store_models _ _ _ run.2 run.1,stored.2.2.2⟩

/-- The returned table is immediately reusable without loading or recomputing:
the next source call returns the same content and the same complete cache. -/
theorem marked_tower_refined_public_degree_ENTIRE_query_repeat
    {K V : Type} (n s : Int) (guard : ¬(s-1<1 ∨ n<s))
    (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache) :
    let run := markedTowerRefinedPublicDegreeQuery n s cache
    ∃ table,run.1=.ok table ∧
      markedTowerRefinedPublicDegreeQuery n s run.2=(.ok table,run.2) := by
  obtain ⟨table,result,_,_,found⟩ := marked_tower_refined_public_degree_ENTIRE_valid_execution n s guard cache valid
  exact ⟨table,result,marked_tower_refined_public_degree_ENTIRE_closed_hit n s guard _ table found⟩

/-- End-to-end public graph census on EVERY original physical population,
with the original proper-mark offset and signed source guard. -/
theorem marked_tower_refined_public_degree_ENTIRE_original_graph_census
    {C K V : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache)
    (consume : List Int → Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedPublicDegreeQuery vertices.elements.length (proper+1) cache
    ∃ table,run.1=.ok table ∧ (table.map Prod.fst).Nodup ∧ weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum ∧
      MarkedTowerRefinedDegreeContextModels run.2 := by
  dsimp only
  have total := marked_tower_original_root_ENTIRE_proper_color_total vertices header marks
  have guard : ¬(((markedTowerNumericProperColorPool vertices header marks true).elements.length+1 : Int)-1<1 ∨
      (vertices.elements.length : Int)<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1) := by omega
  obtain ⟨table,result,correct,models,_⟩ := marked_tower_refined_public_degree_ENTIRE_valid_execution
    vertices.elements.length ((markedTowerNumericProperColorPool vertices header marks true).elements.length+1) guard cache valid
  exact ⟨table,result,correct.1,correct.2 C vertices header marks rfl rfl consume,models⟩

/-- Every absent/present signed output word has the original graph cardinality;
no tuple coercion clips negative archived degrees into natural values. -/
theorem marked_tower_refined_public_degree_ENTIRE_original_output_fiber
    {C K V : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache)
    (wanted : List Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedPublicDegreeQuery vertices.elements.length (proper+1) cache
    ∃ table,run.1=.ok table ∧ weightedTableLookup table wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat=wanted)⟩ : Int) ∧
      MarkedTowerRefinedDegreeContextModels run.2 := by
  obtain ⟨table,result,_,counted,models⟩ := marked_tower_refined_public_degree_ENTIRE_original_graph_census
    vertices header marks positive cache valid (fun word => if word=wanted then 1 else 0)
  exact ⟨table,result,counted.trans (finite_listing_indicator_count_integer _ _),models⟩

/-- No archived data, foreign state or public table correctness is assumed at
cold startup: both public namespaces and all helper LRUs are empty. -/
def markedTowerRefinedDegreeColdContext (K V : Type) : MarkedTowerRefinedDegreeContext K V :=
  ⟨markedTowerRefinedRuntimeColdCache.orbits,markedTowerRefinedRuntimeColdCache.lift,[],[],[]⟩

theorem marked_tower_refined_public_degree_ENTIRE_cold_models (K V : Type) :
    MarkedTowerRefinedDegreeContextModels (markedTowerRefinedDegreeColdContext K V) := by
  constructor
  · exact marked_tower_refined_runtime_ENTIRE_cold_models
  · exact marked_tower_source_memo_ENTIRE_empty _
  · intro disk found; cases found

/-- Literal cold absent-file execution counts EVERY original graph/output
with no warm-cache/archive correctness premise. -/
theorem marked_tower_refined_public_degree_ENTIRE_cold_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (consume : List Int → Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedPublicDegreeQuery vertices.elements.length (proper+1)
      (markedTowerRefinedDegreeColdContext Unit Unit)
    ∃ table,run.1=.ok table ∧ (table.map Prod.fst).Nodup ∧ weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum ∧
      MarkedTowerRefinedDegreeContextModels run.2 :=
  marked_tower_refined_public_degree_ENTIRE_original_graph_census vertices header marks positive
    (markedTowerRefinedDegreeColdContext Unit Unit) (marked_tower_refined_public_degree_ENTIRE_cold_models Unit Unit) consume

/-- Literal Wd assignment in the same physical TT dictionary. -/
noncomputable def markedTowerRefinedDegreeStoreW {K V : Type} (key : MarkedTowerWCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature) (cache : MarkedTowerRefinedDegreeContext K V) :
    MarkedTowerRefinedDegreeContext K V :=
  {cache with tt := (markedTowerNamespaceStore markedTowerRefinedDegreeWSelect
    (fun entry => .wd entry.1 entry.2) key table cache.tt)}

/-- The actual shared-dictionary Wd lookup and assignment have exactly the
runtime helper view, while every public/foreign row remains in its order. This
is the primitive bridge for subsequent whole recursive TT-operation simulation. -/
theorem marked_tower_refined_public_degree_ENTIRE_shared_W_operations
    {K V : Type} (key : MarkedTowerWCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (cache : MarkedTowerRefinedDegreeContext K V) :
    markedTowerNamespaceFind markedTowerRefinedDegreeWSelect key cache.tt=
      markedTowerSourceMemoFind key (markedTowerRefinedDegreeRuntimeView cache).w ∧
    markedTowerRefinedDegreeRuntimeView (markedTowerRefinedDegreeStoreW key table cache)=
      {markedTowerRefinedDegreeRuntimeView cache with w := (
        markedTowerSourceMemoStore key table (markedTowerRefinedDegreeRuntimeView cache).w)} ∧
    markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect (markedTowerRefinedDegreeStoreW key table cache).tt=
      markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect cache.tt := by
  have assigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedDegreeWSelect
    (fun entry => MarkedTowerRefinedDegreeTTEntry.wd (K:=K) (V:=V) entry.1 entry.2) (fun _ => rfl) key table cache.tt
  refine ⟨marked_tower_namespace_ENTIRE_lookup _ _ _,?_,?_⟩
  · unfold markedTowerRefinedDegreeRuntimeView markedTowerRefinedDegreeStoreW
    rw [assigned]
  · exact marked_tower_namespace_ENTIRE_other_assignment markedTowerRefinedDegreeWSelect
      (fun entry => .wd entry.1 entry.2) markedTowerRefinedDegreeNonWSelect
      (by intro entry hit; cases entry <;> simp_all [markedTowerRefinedDegreeWSelect,markedTowerRefinedDegreeNonWSelect])
      (fun _ => rfl) key table cache.tt

end ReducibleFlow.Formal


/-! FR584: direct heterogeneous TT execution of the entire recursive W/root/public degree graph census. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Complete table/state simulation, plus the ordered non-W namespace.
The relation is unconditional, including signed/duplicate input payloads. -/
def MarkedTowerRefinedSharedSimulates {K V A : Type}
    (actual : MarkedTowerRefinedDegreeContext K V → A×MarkedTowerRefinedDegreeContext K V)
    (reference : MarkedTowerRefinedRuntimeCache → A×MarkedTowerRefinedRuntimeCache) : Prop :=
  ∀ cache,(actual cache).1=(reference (markedTowerRefinedDegreeRuntimeView cache)).1 ∧
    markedTowerRefinedDegreeRuntimeView (actual cache).2=(reference (markedTowerRefinedDegreeRuntimeView cache)).2 ∧
    markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect (actual cache).2.tt=
      markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect cache.tt

abbrev MarkedTowerRefinedSharedWQuery (K V : Type) := Nat → Nat → Bool → Nat →
  MarkedTowerRefinedDegreeContext K V → FiniteWeightedTable MarkedTowerRefinedSourceSignature × MarkedTowerRefinedDegreeContext K V

/-- The actual ordered state loop transports complete values and states,
including calls that emit no result rows but still update helper caches. -/
theorem marked_tower_refined_shared_ENTIRE_flatMap_simulation
    {K V I A : Type}
    (actual : I → MarkedTowerRefinedDegreeContext K V → List A×MarkedTowerRefinedDegreeContext K V)
    (reference : I → MarkedTowerRefinedRuntimeCache → List A×MarkedTowerRefinedRuntimeCache)
    (correct : ∀ i,MarkedTowerRefinedSharedSimulates (actual i) (reference i)) (indices : List I) :
    MarkedTowerRefinedSharedSimulates (markedTowerLevelStateFlatMap actual indices)
      (markedTowerLevelStateFlatMap reference indices) := by
  intro cache
  induction indices generalizing cache with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i rest ih =>
    have first := correct i cache
    have later := ih (actual i cache).2
    refine ⟨?_,?_,later.2.2.trans first.2.2⟩
    · change (actual i cache).1++(markedTowerLevelStateFlatMap actual rest (actual i cache).2).1=_
      rw [first.1,later.1,first.2.1]
      rfl
    · change markedTowerRefinedDegreeRuntimeView (markedTowerLevelStateFlatMap actual rest (actual i cache).2).2=_
      rw [later.2.1,first.2.1]
      rfl


noncomputable def markedTowerRefinedSharedChildOptionAt {K V : Type} (targets depth : Nat) (flag : Bool)
    (entry : MarkedTowerRefinedSourceSignature × Int) (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedDegreeContext K V) :=
  let signature := entry.1
  let hp := signature.1.take depth
  let op := signature.2.1.take depth
  let ac := hp.sum+(op.map List.length).sum
  if decide (0<ac)=flag then
    let run := markedTowerRefinedLiftCached targets op
      (signature.1.getD depth 0) hp.sum (signature.2.1.getD depth []) cache.lift
    (weightedTableScale entry.2 (weightedTablePushforward
      (fun lifted => (hp,lifted.1,sortedMassList (signature.2.2++lifted.2)))
      (weightedTableRemoveZeros run.1)),{cache with lift := run.2})
  else ([],cache)

noncomputable def markedTowerRefinedSharedChildOptions {K V : Type}
    (query : (MarkedTowerRefinedSharedWQuery K V)) (row : MarkedTowerNumericChildRow)
    (depth : Nat) (input : Nat×Bool) (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedDegreeContext K V) :=
  let key := (row,depth,input)
  match markedTowerSourceMemoFind key cache.options with
  | some table => (table,cache)
  | none =>
    let sub := query row.1 row.2.1 row.2.2 (depth+1) cache
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedSharedChildOptionAt input.1 depth input.2) sub.1 sub.2
    let table := weightedTableCoalesce run.1
    (table,{run.2 with options := markedTowerSourceMemoStore key table run.2.options})

noncomputable def markedTowerRefinedSharedRow {K V : Type}
    (query : (MarkedTowerRefinedSharedWQuery K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow)
    (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedDegreeContext K V) :=
  if state.2.2.1<row.1-row.2.1 then ([],cache) else
    let run := markedTowerRefinedSharedChildOptions query row depth input cache
    let labels := markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row
    (if labels=0 then [] else weightedTableScale (labels : Int)
      (weightedTablePushforward (markedTowerRefinedChildrenAdvance depth row state) run.1),run.2)

noncomputable def markedTowerRefinedSharedTransition {K V : Type}
    (query : (MarkedTowerRefinedSharedWQuery K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) : (MarkedTowerRefinedDegreeContext K V) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedDegreeContext K V) :=
  markedTowerLevelStateFlatMap (fun size =>
    markedTowerLevelStateFlatMap (fun marks =>
      markedTowerLevelStateFlatMap (fun em => markedTowerRefinedSharedRow query depth input state (size,marks,em))
        boolListing.elements) (List.range' 1 (min state.2.1 size))) (List.range' 2 (state.1-1))

noncomputable def markedTowerRefinedSharedStatesStep {K V : Type}
    (query : (MarkedTowerRefinedSharedWQuery K V)) (depth : Nat) (input : Nat×Bool)
    (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedDegreeContext K V) :=
  let run := markedTowerLevelStateFlatMap (fun entry current =>
    let next := markedTowerRefinedSharedTransition query depth input entry.1 current
    (weightedTableScale entry.2 next.1,next.2)) states cache
  (weightedTableCoalesce run.1,run.2)

noncomputable def markedTowerRefinedSharedChildrenDP {K V : Type}
    (query : (MarkedTowerRefinedSharedWQuery K V)) (depth : Nat) : List (Nat×Bool) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState → (MarkedTowerRefinedDegreeContext K V) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedDegreeContext K V)
  | [],states,cache => (states,cache)
  | input::inputs,states,cache =>
    let run := markedTowerRefinedSharedStatesStep query depth input states cache
    markedTowerRefinedSharedChildrenDP query depth inputs run.1 run.2

noncomputable def markedTowerRefinedSharedChildren {K V : Type}
    (query : (MarkedTowerRefinedSharedWQuery K V)) (depth : Nat) (inputs : List (Nat×Bool))
    (size proper free : Nat) (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedDegreeContext K V) :=
  let key := (size,proper,inputs.length,depth,free,inputs)
  match markedTowerSourceMemoFind key cache.children with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedSharedChildrenDP query depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] cache
    let table := markedTowerRefinedChildrenFinal run.1
    (table,{run.2 with children := markedTowerSourceMemoStore key table run.2.children})

noncomputable def markedTowerRefinedSharedMItem {K V : Type}
    (query : (MarkedTowerRefinedSharedWQuery K V)) (depth size proper free : Nat) (factor : Int)
    (entry : MarkedTowerRefinedMOrbitKey × Int) (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedDegreeContext K V) :=
  let run := markedTowerRefinedSharedChildren query depth entry.1.2.1 size proper free cache
  (weightedTableScale entry.2 (weightedTableScale factor
    (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
      (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own) run.1))),run.2)

noncomputable def markedTowerRefinedSharedWTmp {K V : Type}
    (query : (MarkedTowerRefinedSharedWQuery K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedDegreeContext K V) :=
  if MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j then ([],cache) else
    let called := markedTowerRefinedMOrbitCached (sing+sigma+j+1) j sigma cache.orbits
    let current := {cache with orbits := called.2}
    let factor := markedTowerNumericWParentLabelFactor size marks em sigma sing
    if factor=0 then ([],current) else
      let run := markedTowerLevelStateFlatMap
        (markedTowerRefinedSharedMItem query depth (size-1-sigma-sing)
          (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))) (factor : Int)) called.1 current
      (weightedTableCoalesce run.1,run.2)

noncomputable def markedTowerRefinedSharedWDividedGroup {K V : Type}
    (query : (MarkedTowerRefinedSharedWQuery K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedDegreeContext K V) :=
  let run := markedTowerRefinedSharedWTmp query size marks em sigma sing j depth cache
  (run.1.map (fun entry => (entry.1,entry.2/(Factorial j : Int))),run.2)

noncomputable def markedTowerRefinedSharedWOut {K V : Type}
    (query : (MarkedTowerRefinedSharedWQuery K V)) (size marks : Nat) (em : Bool)
    (depth : Nat) (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedDegreeContext K V) :=
  if marks≤size then
    if bitValue em≤marks then
      let run := markedTowerLevelStateFlatMap (fun sigma =>
        markedTowerLevelStateFlatMap (fun j =>
          markedTowerLevelStateFlatMap (fun sing =>
            markedTowerRefinedSharedWDividedGroup query size marks em sigma sing j depth)
            (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1)) cache
      (weightedTableCoalesce run.1,run.2)
    else ([],cache)
  else ([],cache)

noncomputable def markedTowerRefinedSharedWFuel {K V : Type} : Nat → (MarkedTowerRefinedSharedWQuery K V)
  | 0,size,marks,em,depth,cache =>
    ((markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt).getD [],cache)
  | fuel+1,size,marks,em,depth,cache =>
    match markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table => (table,cache)
    | none =>
      let run := markedTowerRefinedSharedWOut (markedTowerRefinedSharedWFuel fuel) size marks em depth cache
      (run.1,markedTowerRefinedDegreeStoreW (size,marks,em,depth) run.1 run.2)

noncomputable def markedTowerRefinedSharedW {K V : Type} : (MarkedTowerRefinedSharedWQuery K V) :=
  fun size marks em depth => markedTowerRefinedSharedWFuel (size+1) size marks em depth

noncomputable def markedTowerRefinedSharedRItem {K V : Type} (size proper free : Nat) (factor : Int)
    (entry : MarkedTowerRefinedROrbitKey × Int) (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedDegreeContext K V) :=
  let run := markedTowerRefinedSharedChildren markedTowerRefinedSharedW 0
    (entry.1.1.map (fun target => (target,false))) size proper free cache
  (weightedTableScale entry.2 (weightedTableScale factor
    (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2) run.1)),run.2)

noncomputable def markedTowerRefinedSharedRChildrenNumerator {K V : Type}
    (m J sigma size proper free : Nat) (factor : Nat) (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedDegreeContext K V) :=
  let called := markedTowerRefinedROrbitCached m J sigma cache.orbits
  let current := {cache with orbits := called.2}
  if factor=0 then ([],current) else
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedSharedRItem size proper free (factor : Int)) called.1 current
    (weightedTableCoalesce run.1,run.2)

noncomputable def markedTowerRootSourceSharedGroupNumerator {K V : Type}
    (plain proper sigma j sing : Nat) (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedDegreeContext K V) :=
  if proper-sigma<j then ([],cache) else
    if plain+proper-sigma-sing<2*j then ([],cache) else
      markedTowerRefinedSharedRChildrenNumerator (1+sigma+sing+j) j sigma
        (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache

noncomputable def markedTowerRootSourceSharedDividedGroup {K V : Type}
    (plain proper sigma j sing : Nat) (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedDegreeContext K V) :=
  let run := markedTowerRootSourceSharedGroupNumerator plain proper sigma j sing cache
  ((weightedTableCoalesce run.1).map (fun entry => (entry.1,entry.2/(Factorial j : Int))),run.2)

noncomputable def markedTowerRootSourceSharedFlat {K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedDegreeContext K V) :=
  let run := markedTowerRefinedRootFlatDegreeBoundary (plain+proper+1) proper cache.orbits
  (run.1,{cache with orbits:=run.2})

noncomputable def markedTowerRootSourceSharedPositive {K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedDegreeContext K V) :=
  markedTowerLevelStateFlatMap (fun row : Nat×Nat×Nat =>
    markedTowerRootSourceSharedDividedGroup plain proper row.1 row.2.1 row.2.2)
    (markedTowerRootSourceGroups plain proper) cache

noncomputable def markedTowerRootSourceSharedMiss {K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedDegreeContext K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedDegreeContext K V) :=
  let flat := markedTowerRootSourceSharedFlat plain proper cache
  let nonflat := markedTowerRootSourceSharedPositive plain proper flat.2
  (weightedTableCompact (flat.1++nonflat.1),nonflat.2)

/-- Simulation composes through actual returned values and complete states. -/
theorem marked_tower_refined_shared_ENTIRE_bind_simulation
    {K V A B : Type}
    (actual : MarkedTowerRefinedDegreeContext K V → A×MarkedTowerRefinedDegreeContext K V)
    (reference : MarkedTowerRefinedRuntimeCache → A×MarkedTowerRefinedRuntimeCache)
    (next : A → MarkedTowerRefinedDegreeContext K V → B×MarkedTowerRefinedDegreeContext K V)
    (referenceNext : A → MarkedTowerRefinedRuntimeCache → B×MarkedTowerRefinedRuntimeCache)
    (firstCorrect : MarkedTowerRefinedSharedSimulates actual reference)
    (nextCorrect : ∀ value,MarkedTowerRefinedSharedSimulates (next value) (referenceNext value)) :
    MarkedTowerRefinedSharedSimulates
      (fun cache => let first := actual cache; next first.1 first.2)
      (fun cache => let first := reference cache; referenceNext first.1 first.2) := by
  intro cache
  have first := firstCorrect cache
  have later := nextCorrect (actual cache).1 (actual cache).2
  refine ⟨?_,?_,later.2.2.trans first.2.2⟩
  · simpa only [first.1,first.2.1] using later.1
  · simpa only [first.1,first.2.1] using later.2.1

/-- Pure complete-output transformations retain the actual executed state. -/
theorem marked_tower_refined_shared_ENTIRE_map_simulation
    {K V A B : Type}
    (actual : MarkedTowerRefinedDegreeContext K V → A×MarkedTowerRefinedDegreeContext K V)
    (reference : MarkedTowerRefinedRuntimeCache → A×MarkedTowerRefinedRuntimeCache)
    (mapping : A → B) (correct : MarkedTowerRefinedSharedSimulates actual reference) :
    MarkedTowerRefinedSharedSimulates (fun cache => let run := actual cache; (mapping run.1,run.2))
      (fun cache => let run := reference cache; (mapping run.1,run.2)) :=
  marked_tower_refined_shared_ENTIRE_bind_simulation actual reference
    (fun value cache => (mapping value,cache)) (fun value cache => (mapping value,cache)) correct
    (by intro value cache; exact ⟨rfl,rfl,rfl⟩)

/-- The direct lift-cache call updates the same entire lift state. -/
theorem marked_tower_refined_shared_ENTIRE_child_option_simulation
    {K V : Type} (targets depth : Nat) (flag : Bool) (entry : MarkedTowerRefinedSourceSignature×Int) :
    MarkedTowerRefinedSharedSimulates (K:=K) (V:=V)
      (markedTowerRefinedSharedChildOptionAt targets depth flag entry)
      (markedTowerRefinedRuntimeChildOptionAt targets depth flag entry) := by
  intro cache
  unfold markedTowerRefinedSharedChildOptionAt markedTowerRefinedRuntimeChildOptionAt
  dsimp only [markedTowerRefinedDegreeRuntimeView]
  split <;> exact ⟨rfl,rfl,rfl⟩

/-- Child options call direct shared W, retain its updated dictionary, visit
all lift rows, and store the complete options table in the genuine helper LRU. -/
theorem marked_tower_refined_shared_ENTIRE_child_options_simulation
    {K V : Type} (actual : MarkedTowerRefinedSharedWQuery K V) (reference : MarkedTowerRefinedRuntimeWQuery)
    (callback : ∀ size marks em depth,MarkedTowerRefinedSharedSimulates
      (actual size marks em depth) (reference size marks em depth))
    (row : MarkedTowerNumericChildRow) (depth : Nat) (input : Nat×Bool) :
    MarkedTowerRefinedSharedSimulates (markedTowerRefinedSharedChildOptions actual row depth input)
      (markedTowerRefinedRuntimeChildOptions reference row depth input) := by
  have miss := marked_tower_refined_shared_ENTIRE_bind_simulation
    (actual row.1 row.2.1 row.2.2 (depth+1)) (reference row.1 row.2.1 row.2.2 (depth+1))
    (fun sub cache =>
      let run := markedTowerLevelStateFlatMap (markedTowerRefinedSharedChildOptionAt input.1 depth input.2) sub cache
      let table := weightedTableCoalesce run.1
      (table,{run.2 with options := markedTowerSourceMemoStore (row,depth,input) table run.2.options}))
    (fun sub cache =>
      let run := markedTowerLevelStateFlatMap (markedTowerRefinedRuntimeChildOptionAt input.1 depth input.2) sub cache
      let table := weightedTableCoalesce run.1
      (table,{run.2 with options := markedTowerSourceMemoStore (row,depth,input) table run.2.options}))
    (callback _ _ _ _)
    (fun sub => marked_tower_refined_shared_ENTIRE_bind_simulation _ _
      (fun rows cache => let table := weightedTableCoalesce rows
        (table,{cache with options := markedTowerSourceMemoStore (row,depth,input) table cache.options}))
      (fun rows cache => let table := weightedTableCoalesce rows
        (table,{cache with options := markedTowerSourceMemoStore (row,depth,input) table cache.options}))
      (marked_tower_refined_shared_ENTIRE_flatMap_simulation _ _
        (fun entry => marked_tower_refined_shared_ENTIRE_child_option_simulation input.1 depth input.2 entry) sub)
      (by intro rows cache; exact ⟨rfl,rfl,rfl⟩))
  intro cache
  unfold markedTowerRefinedSharedChildOptions markedTowerRefinedRuntimeChildOptions
  change (match markedTowerSourceMemoFind (row,depth,input) cache.options with
      | some table => (table,cache) | none => _).1=_ ∧ _
  cases found : markedTowerSourceMemoFind (row,depth,input) cache.options with
  | some table => simp [markedTowerRefinedDegreeRuntimeView,found]
  | none => simpa only [markedTowerRefinedDegreeRuntimeView,found] using miss cache

/-- The free-pool guard and options-before-factor ordering preserve all direct
shared updates even when a row contributes zero complete output. -/
theorem marked_tower_refined_shared_ENTIRE_row_simulation
    {K V : Type} (actual : MarkedTowerRefinedSharedWQuery K V) (reference : MarkedTowerRefinedRuntimeWQuery)
    (callback : ∀ size marks em depth,MarkedTowerRefinedSharedSimulates
      (actual size marks em depth) (reference size marks em depth))
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow) :
    MarkedTowerRefinedSharedSimulates (markedTowerRefinedSharedRow actual depth input state row)
      (markedTowerRefinedRuntimeRow reference depth input state row) := by
  have accepted := marked_tower_refined_shared_ENTIRE_bind_simulation _ _
    (fun table cache => (if markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row=0 then [] else
      weightedTableScale (markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row : Int)
        (weightedTablePushforward (markedTowerRefinedChildrenAdvance depth row state) table),cache))
    (fun table cache => (if markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row=0 then [] else
      weightedTableScale (markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row : Int)
        (weightedTablePushforward (markedTowerRefinedChildrenAdvance depth row state) table),cache))
    (marked_tower_refined_shared_ENTIRE_child_options_simulation actual reference callback row depth input)
    (by intro table cache; exact ⟨rfl,rfl,rfl⟩)
  intro cache
  unfold markedTowerRefinedSharedRow markedTowerRefinedRuntimeRow
  split
  · exact ⟨rfl,rfl,rfl⟩
  · exact accepted cache

/-- All size/mark/entry loops transport exact state and preserve every public
or foreign TT row, without requiring a selected graph/output population. -/
theorem marked_tower_refined_shared_ENTIRE_transition_simulation
    {K V : Type} (actual : MarkedTowerRefinedSharedWQuery K V) (reference : MarkedTowerRefinedRuntimeWQuery)
    (callback : ∀ size marks em depth,MarkedTowerRefinedSharedSimulates
      (actual size marks em depth) (reference size marks em depth))
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState) :
    MarkedTowerRefinedSharedSimulates (markedTowerRefinedSharedTransition actual depth input state)
      (markedTowerRefinedRuntimeTransition reference depth input state) := by
  unfold markedTowerRefinedSharedTransition markedTowerRefinedRuntimeTransition
  apply marked_tower_refined_shared_ENTIRE_flatMap_simulation
  intro size
  apply marked_tower_refined_shared_ENTIRE_flatMap_simulation
  intro marks
  apply marked_tower_refined_shared_ENTIRE_flatMap_simulation
  intro em
  exact marked_tower_refined_shared_ENTIRE_row_simulation actual reference callback depth input state (size,marks,em)

/-- Every incoming DP state coefficient and its complete collision quotient
survive the direct heterogeneous TT operation execution. -/
theorem marked_tower_refined_shared_ENTIRE_states_step_simulation
    {K V : Type} (actual : MarkedTowerRefinedSharedWQuery K V) (reference : MarkedTowerRefinedRuntimeWQuery)
    (callback : ∀ size marks em depth,MarkedTowerRefinedSharedSimulates
      (actual size marks em depth) (reference size marks em depth))
    (depth : Nat) (input : Nat×Bool) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState) :
    MarkedTowerRefinedSharedSimulates (markedTowerRefinedSharedStatesStep actual depth input states)
      (markedTowerRefinedRuntimeStatesStep reference depth input states) := by
  unfold markedTowerRefinedSharedStatesStep markedTowerRefinedRuntimeStatesStep
  apply marked_tower_refined_shared_ENTIRE_bind_simulation _ _
    (fun rows cache => (weightedTableCoalesce rows,cache))
    (fun rows cache => (weightedTableCoalesce rows,cache))
  · apply marked_tower_refined_shared_ENTIRE_flatMap_simulation
    intro entry
    exact marked_tower_refined_shared_ENTIRE_bind_simulation _ _
      (fun rows cache => (weightedTableScale entry.2 rows,cache))
      (fun rows cache => (weightedTableScale entry.2 rows,cache))
      (marked_tower_refined_shared_ENTIRE_transition_simulation actual reference callback depth input entry.1)
      (by intro rows cache; exact ⟨rfl,rfl,rfl⟩)
  · intro rows cache; exact ⟨rfl,rfl,rfl⟩

/-- Complete states/nxt recursion, retaining all sibling cache effects. -/
theorem marked_tower_refined_shared_ENTIRE_children_DP_simulation
    {K V : Type} (actual : MarkedTowerRefinedSharedWQuery K V) (reference : MarkedTowerRefinedRuntimeWQuery)
    (callback : ∀ size marks em depth,MarkedTowerRefinedSharedSimulates
      (actual size marks em depth) (reference size marks em depth))
    (depth : Nat) (inputs : List (Nat×Bool)) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState) :
    MarkedTowerRefinedSharedSimulates (markedTowerRefinedSharedChildrenDP actual depth inputs states)
      (markedTowerRefinedRuntimeChildrenDP reference depth inputs states) := by
  induction inputs generalizing states with
  | nil => intro cache; exact ⟨rfl,rfl,rfl⟩
  | cons input inputs ih =>
    exact marked_tower_refined_shared_ENTIRE_bind_simulation _ _ _ _
      (marked_tower_refined_shared_ENTIRE_states_step_simulation actual reference callback depth input states)
      (fun next => ih next)

/-- A whole children hit/miss has the same literal output table and helper
state, retaining all public/foreign TT entries at every actual sibling step. -/
theorem marked_tower_refined_shared_ENTIRE_children_simulation
    {K V : Type} (actual : MarkedTowerRefinedSharedWQuery K V) (reference : MarkedTowerRefinedRuntimeWQuery)
    (callback : ∀ size marks em depth,MarkedTowerRefinedSharedSimulates
      (actual size marks em depth) (reference size marks em depth))
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat) :
    MarkedTowerRefinedSharedSimulates (markedTowerRefinedSharedChildren actual depth inputs size proper free)
      (markedTowerRefinedRuntimeChildren reference depth inputs size proper free) := by
  have miss := marked_tower_refined_shared_ENTIRE_bind_simulation _ _
    (fun rows cache => let table := markedTowerRefinedChildrenFinal rows
      (table,{cache with children := markedTowerSourceMemoStore (size,proper,inputs.length,depth,free,inputs) table cache.children}))
    (fun rows cache => let table := markedTowerRefinedChildrenFinal rows
      (table,{cache with children := markedTowerSourceMemoStore (size,proper,inputs.length,depth,free,inputs) table cache.children}))
    (marked_tower_refined_shared_ENTIRE_children_DP_simulation actual reference callback depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)])
    (by intro rows cache; exact ⟨rfl,rfl,rfl⟩)
  intro cache
  unfold markedTowerRefinedSharedChildren markedTowerRefinedRuntimeChildren
  cases found : markedTowerSourceMemoFind (size,proper,inputs.length,depth,free,inputs) cache.children with
  | some table => simp [markedTowerRefinedDegreeRuntimeView,found]
  | none => simpa only [markedTowerRefinedDegreeRuntimeView,found] using miss cache

/-- All M own/child convolution coefficients and every direct child update
are retained, before any complete-group quotient. -/
theorem marked_tower_refined_shared_ENTIRE_M_item_simulation
    {K V : Type} (actual : MarkedTowerRefinedSharedWQuery K V) (reference : MarkedTowerRefinedRuntimeWQuery)
    (callback : ∀ size marks em depth,MarkedTowerRefinedSharedSimulates
      (actual size marks em depth) (reference size marks em depth))
    (depth size proper free : Nat) (factor : Int) (entry : MarkedTowerRefinedMOrbitKey×Int) :
    MarkedTowerRefinedSharedSimulates (markedTowerRefinedSharedMItem actual depth size proper free factor entry)
      (markedTowerRefinedRuntimeMItem reference depth size proper free factor entry) := by
  unfold markedTowerRefinedSharedMItem markedTowerRefinedRuntimeMItem
  exact marked_tower_refined_shared_ENTIRE_map_simulation _ _
    (fun table => weightedTableScale entry.2 (weightedTableScale factor
      (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
        (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own) table))))
    (marked_tower_refined_shared_ENTIRE_children_simulation actual reference callback depth entry.1.2.1 size proper free)

/-- Direct M querying preserves the source's guard/query/factor order and
EVERY recursive shared TT update, including zero-factor R/M calls. -/
theorem marked_tower_refined_shared_ENTIRE_W_tmp_simulation
    {K V : Type} (actual : MarkedTowerRefinedSharedWQuery K V) (reference : MarkedTowerRefinedRuntimeWQuery)
    (callback : ∀ size marks em depth,MarkedTowerRefinedSharedSimulates
      (actual size marks em depth) (reference size marks em depth))
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerRefinedSharedSimulates (markedTowerRefinedSharedWTmp actual size marks em sigma sing j depth)
      (markedTowerRefinedRuntimeWTmp reference size marks em sigma sing j depth) := by
  intro cache
  unfold markedTowerRefinedSharedWTmp markedTowerRefinedRuntimeWTmp
  split
  · exact ⟨rfl,rfl,rfl⟩
  · dsimp only [markedTowerRefinedDegreeRuntimeView]
    split
    · exact ⟨rfl,rfl,rfl⟩
    · have loop := marked_tower_refined_shared_ENTIRE_flatMap_simulation _ _
        (fun entry => marked_tower_refined_shared_ENTIRE_M_item_simulation actual reference callback depth
          (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
          (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int) entry)
        (markedTowerRefinedMOrbitCached (sing+sigma+j+1) j sigma cache.orbits).1
        {cache with orbits := (markedTowerRefinedMOrbitCached (sing+sigma+j+1) j sigma cache.orbits).2}
      exact ⟨congrArg weightedTableCoalesce loop.1,loop.2.1,loop.2.2⟩

/-- The complete coalesced per-key quotient has exactly the same returned
table and shared helper state; no row is independently floor-divided. -/
theorem marked_tower_refined_shared_ENTIRE_W_group_simulation
    {K V : Type} (actual : MarkedTowerRefinedSharedWQuery K V) (reference : MarkedTowerRefinedRuntimeWQuery)
    (callback : ∀ size marks em depth,MarkedTowerRefinedSharedSimulates
      (actual size marks em depth) (reference size marks em depth))
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerRefinedSharedSimulates (markedTowerRefinedSharedWDividedGroup actual size marks em sigma sing j depth)
      (markedTowerRefinedRuntimeWDividedGroup reference size marks em sigma sing j depth) := by
  unfold markedTowerRefinedSharedWDividedGroup markedTowerRefinedRuntimeWDividedGroup
  exact marked_tower_refined_shared_ENTIRE_map_simulation _ _
    (fun rows => rows.map (fun entry => (entry.1,entry.2/(Factorial j : Int))))
    (marked_tower_refined_shared_ENTIRE_W_tmp_simulation actual reference callback size marks em sigma sing j depth)

/-- The complete parent sigma/J/sing source loops have an exact direct TT
operation simulation at arbitrary arithmetic inputs and arbitrary cache values. -/
theorem marked_tower_refined_shared_ENTIRE_W_out_simulation
    {K V : Type} (actual : MarkedTowerRefinedSharedWQuery K V) (reference : MarkedTowerRefinedRuntimeWQuery)
    (callback : ∀ size marks em depth,MarkedTowerRefinedSharedSimulates
      (actual size marks em depth) (reference size marks em depth))
    (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerRefinedSharedSimulates (markedTowerRefinedSharedWOut actual size marks em depth)
      (markedTowerRefinedRuntimeWOut reference size marks em depth) := by
  have loop := marked_tower_refined_shared_ENTIRE_flatMap_simulation _ _
    (fun sigma => marked_tower_refined_shared_ENTIRE_flatMap_simulation _ _
      (fun j => marked_tower_refined_shared_ENTIRE_flatMap_simulation _ _
        (fun sing => marked_tower_refined_shared_ENTIRE_W_group_simulation actual reference callback size marks em sigma sing j depth)
        (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1))
  have accepted := marked_tower_refined_shared_ENTIRE_bind_simulation _ _
    (fun rows cache => (weightedTableCoalesce rows,cache))
    (fun rows cache => (weightedTableCoalesce rows,cache)) loop
    (by intro rows cache; exact ⟨rfl,rfl,rfl⟩)
  intro cache
  unfold markedTowerRefinedSharedWOut markedTowerRefinedRuntimeWOut
  split
  · split
    · exact accepted cache
    · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩

/-- EVERY recursive Wd lookup/store is executed in the actual heterogeneous
TT dictionary. Whole values/states and all non-W rows commute with the protected
runtime at every fuel, without graph/cache-model or adequate-fuel assumptions. -/
theorem marked_tower_refined_shared_ENTIRE_W_fuel_simulation
    {K V : Type} (fuel size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerRefinedSharedSimulates (K:=K) (V:=V)
      (markedTowerRefinedSharedWFuel fuel size marks em depth)
      (markedTowerRefinedRuntimeWFuel fuel size marks em depth) := by
  induction fuel generalizing size marks em depth with
  | zero =>
    intro cache
    unfold markedTowerRefinedSharedWFuel markedTowerRefinedRuntimeWFuel
    rw [(marked_tower_refined_public_degree_ENTIRE_shared_W_operations (size,marks,em,depth) [] cache).1]
    exact ⟨rfl,rfl,rfl⟩
  | succ fuel ih =>
    have miss := marked_tower_refined_shared_ENTIRE_bind_simulation _ _
      (fun table cache => (table,markedTowerRefinedDegreeStoreW (size,marks,em,depth) table cache))
      (fun table cache => (table,{cache with w := markedTowerSourceMemoStore (size,marks,em,depth) table cache.w}))
      (marked_tower_refined_shared_ENTIRE_W_out_simulation _ _ (fun a b c d => ih a b c d) size marks em depth)
      (by
        intro table cache
        have operation := marked_tower_refined_public_degree_ENTIRE_shared_W_operations (size,marks,em,depth) table cache
        exact ⟨rfl,operation.2.1,operation.2.2⟩)
    intro cache
    have lookup := (marked_tower_refined_public_degree_ENTIRE_shared_W_operations (size,marks,em,depth) [] cache).1
    unfold markedTowerRefinedSharedWFuel markedTowerRefinedRuntimeWFuel
    cases found : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table =>
      have refFound := lookup.symm.trans found
      simp [refFound]
    | none =>
      have refFound := lookup.symm.trans found
      simpa only [refFound] using miss cache

/-- Whole terminating direct W execution: no callback, projection/reassembly,
correctness oracle, desired grammar or finite prefix appears in the program. -/
theorem marked_tower_refined_shared_ENTIRE_W_simulation
    {K V : Type} (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerRefinedSharedSimulates (K:=K) (V:=V)
      (markedTowerRefinedSharedW size marks em depth) (markedTowerRefinedRuntimeW size marks em depth) :=
  marked_tower_refined_shared_ENTIRE_W_fuel_simulation (size+1) size marks em depth

/-- Whole root R rows call the direct recursive W/children execution. -/
theorem marked_tower_refined_shared_ENTIRE_R_item_simulation
    {K V : Type} (size proper free : Nat) (factor : Int) (entry : MarkedTowerRefinedROrbitKey×Int) :
    MarkedTowerRefinedSharedSimulates (K:=K) (V:=V)
      (markedTowerRefinedSharedRItem size proper free factor entry)
      (markedTowerRefinedRuntimeRItem size proper free factor entry) := by
  unfold markedTowerRefinedSharedRItem markedTowerRefinedRuntimeRItem
  exact marked_tower_refined_shared_ENTIRE_map_simulation _ _
    (fun table => weightedTableScale entry.2 (weightedTableScale factor
      (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2) table)))
    (marked_tower_refined_shared_ENTIRE_children_simulation _ _
      (fun a b c d => marked_tower_refined_shared_ENTIRE_W_simulation a b c d)
      0 (entry.1.1.map (fun target => (target,false))) size proper free)

/-- The entire R query, factor skip, actual R-row loop and coalesced root
numerator transport complete output/state through direct shared TT execution. -/
theorem marked_tower_refined_shared_ENTIRE_R_numerator_simulation
    {K V : Type} (m j sigma size proper free factor : Nat) :
    MarkedTowerRefinedSharedSimulates (K:=K) (V:=V)
      (markedTowerRefinedSharedRChildrenNumerator m j sigma size proper free factor)
      (markedTowerRefinedRuntimeRChildrenNumerator m j sigma size proper free factor) := by
  intro cache
  unfold markedTowerRefinedSharedRChildrenNumerator markedTowerRefinedRuntimeRChildrenNumerator
  dsimp only [markedTowerRefinedDegreeRuntimeView]
  split
  · exact ⟨rfl,rfl,rfl⟩
  · have loop := marked_tower_refined_shared_ENTIRE_flatMap_simulation _ _
      (fun entry => marked_tower_refined_shared_ENTIRE_R_item_simulation size proper free (factor : Int) entry)
      (markedTowerRefinedROrbitCached m j sigma cache.orbits).1
      {cache with orbits := (markedTowerRefinedROrbitCached m j sigma cache.orbits).2}
    exact ⟨congrArg weightedTableCoalesce loop.1,loop.2.1,loop.2.2⟩

/-- Both original root guards occur before any helper query. -/
theorem marked_tower_refined_shared_ENTIRE_root_group_simulation
    {K V : Type} (plain proper sigma j sing : Nat) :
    MarkedTowerRefinedSharedSimulates (K:=K) (V:=V)
      (markedTowerRootSourceSharedGroupNumerator plain proper sigma j sing)
      (markedTowerRootSourceRuntimeGroupNumerator plain proper sigma j sing) := by
  intro cache
  unfold markedTowerRootSourceSharedGroupNumerator markedTowerRootSourceRuntimeGroupNumerator
  split
  · exact ⟨rfl,rfl,rfl⟩
  · split
    · exact ⟨rfl,rfl,rfl⟩
    · exact marked_tower_refined_shared_ENTIRE_R_numerator_simulation _ _ _ _ _ _ _ cache

theorem marked_tower_refined_shared_ENTIRE_root_divided_group_simulation
    {K V : Type} (plain proper sigma j sing : Nat) :
    MarkedTowerRefinedSharedSimulates (K:=K) (V:=V)
      (markedTowerRootSourceSharedDividedGroup plain proper sigma j sing)
      (markedTowerRootSourceRuntimeDividedGroup plain proper sigma j sing) := by
  unfold markedTowerRootSourceSharedDividedGroup markedTowerRootSourceRuntimeDividedGroup
  exact marked_tower_refined_shared_ENTIRE_map_simulation _ _
    (fun table => (weightedTableCoalesce table).map (fun entry => (entry.1,entry.2/(Factorial j : Int))))
    (marked_tower_refined_shared_ENTIRE_root_group_simulation plain proper sigma j sing)

theorem marked_tower_refined_shared_ENTIRE_root_flat_simulation
    {K V : Type} (plain proper : Nat) :
    MarkedTowerRefinedSharedSimulates (K:=K) (V:=V)
      (markedTowerRootSourceSharedFlat plain proper) (markedTowerRootSourceRuntimeFlat plain proper) := by
  intro cache; exact ⟨rfl,rfl,rfl⟩

theorem marked_tower_refined_shared_ENTIRE_root_positive_simulation
    {K V : Type} (plain proper : Nat) :
    MarkedTowerRefinedSharedSimulates (K:=K) (V:=V)
      (markedTowerRootSourceSharedPositive plain proper) (markedTowerRootSourceRuntimePositive plain proper) := by
  unfold markedTowerRootSourceSharedPositive markedTowerRootSourceRuntimePositive
  apply marked_tower_refined_shared_ENTIRE_flatMap_simulation
  intro row
  exact marked_tower_refined_shared_ENTIRE_root_divided_group_simulation plain proper row.1 row.2.1 row.2.2

/-- The ENTIRE flat-first root driver has a complete direct TT operation
simulation. No namespace installation/reassembly implements this program. -/
theorem marked_tower_refined_shared_ENTIRE_root_miss_simulation
    {K V : Type} (plain proper : Nat) :
    MarkedTowerRefinedSharedSimulates (K:=K) (V:=V)
      (markedTowerRootSourceSharedMiss plain proper) (markedTowerRootSourceRuntimeMiss plain proper) := by
  unfold markedTowerRootSourceSharedMiss markedTowerRootSourceRuntimeMiss
  apply marked_tower_refined_shared_ENTIRE_bind_simulation _ _
    (fun flat cache => let run := markedTowerRootSourceSharedPositive plain proper cache
      (weightedTableCompact (flat++run.1),run.2))
    (fun flat cache => let run := markedTowerRootSourceRuntimePositive plain proper cache
      (weightedTableCompact (flat++run.1),run.2))
    (marked_tower_refined_shared_ENTIRE_root_flat_simulation plain proper)
  intro flat
  exact marked_tower_refined_shared_ENTIRE_map_simulation _ _
    (fun rows => weightedTableCompact (flat++rows))
    (marked_tower_refined_shared_ENTIRE_root_positive_simulation plain proper)

/-- A complete helper simulation transfers all modeled namespace values to
the actual direct shared TT state, preserving independently judged disk contents. -/
theorem marked_tower_refined_shared_ENTIRE_models_transport
    {K V A : Type}
    (actual : MarkedTowerRefinedDegreeContext K V → A×MarkedTowerRefinedDegreeContext K V)
    (reference : MarkedTowerRefinedRuntimeCache → A×MarkedTowerRefinedRuntimeCache)
    (correct : MarkedTowerRefinedSharedSimulates actual reference)
    (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache)
    (runtimeValid : MarkedTowerRefinedRuntimeCacheModels (reference (markedTowerRefinedDegreeRuntimeView cache)).2) :
    MarkedTowerRefinedDegreeContextModels (actual cache).2 := by
  have sim := correct cache
  have retained {B : Type} (select : MarkedTowerRefinedDegreeTTEntry K V → Option B)
      (outside : ∀ key table,select (.wd key table)=none) :
      markedTowerNamespaceView select (actual cache).2.tt=markedTowerNamespaceView select cache.tt := by
    rw [←marked_tower_refined_public_degree_ENTIRE_nonW_projection select outside,sim.2.2,
      marked_tower_refined_public_degree_ENTIRE_nonW_projection select outside]
  constructor
  · rw [sim.2.1]; exact runtimeValid
  · rw [retained markedTowerRefinedDegreeClosedSelect (fun _ _ => rfl)]; exact valid.closed
  · intro disk found
    apply valid.disk disk
    rw [marked_tower_namespace_ENTIRE_lookup] at found ⊢
    rw [retained markedTowerRefinedDegreeDiskSelect (fun _ _ => rfl)] at found
    exact found

/-- The entire original selected-output graph census now executes DIRECT
heterogeneous TT lookups/stores through every recursive W/child call. -/
theorem marked_tower_refined_shared_ENTIRE_root_original_graph_census
    {C K V : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceSharedMiss plain proper cache
    weightedTableObservation run.1 consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum ∧
      MarkedTowerRefinedDegreeContextModels run.2 := by
  dsimp only
  have sim := marked_tower_refined_shared_ENTIRE_root_miss_simulation (K:=K) (V:=V)
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length
  have original := marked_tower_root_R_ENTIRE_source_runtime_miss_original_graph_census vertices header marks
    (markedTowerRefinedDegreeRuntimeView cache) valid.runtime consume
  exact ⟨(congrArg (fun table => weightedTableObservation table consume) (sim cache).1).trans original.1,
    marked_tower_refined_shared_ENTIRE_models_transport _ _ sim cache valid original.2⟩

/-- Complete signed public miss: its entire helper program executes direct
shared TT operations, and the returned state is that actual final state. -/
noncomputable def markedTowerRefinedSharedPublicDegreeMiss {K V : Type} (n s : Int)
    (cache : MarkedTowerRefinedDegreeContext K V) :
    FiniteWeightedTable (List Int)×MarkedTowerRefinedDegreeContext K V :=
  let run := markedTowerRootSourceSharedMiss (n-s).toNat (s-1).toNat cache
  (weightedTablePushforward (fun word => word.map Int.ofNat) run.1,run.2)

/-- Signed public table correctness and every updated namespace survive the
whole direct TT miss, without a reconstructed helper dictionary. -/
theorem marked_tower_refined_shared_ENTIRE_public_miss_contract
    {K V : Type} (n s : Int) (guard : ¬(s-1<1 ∨ n<s))
    (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache) :
    MarkedTowerRefinedPublicDegreeTableCorrect (n,s) (markedTowerRefinedSharedPublicDegreeMiss n s cache).1 ∧
    MarkedTowerRefinedDegreeContextModels (markedTowerRefinedSharedPublicDegreeMiss n s cache).2 := by
  have old := marked_tower_refined_public_degree_ENTIRE_miss_original_contract n s guard cache valid
  have sim := marked_tower_refined_shared_ENTIRE_root_miss_simulation (K:=K) (V:=V) (n-s).toNat (s-1).toNat
  constructor
  · change MarkedTowerRefinedPublicDegreeTableCorrect (n,s)
      (weightedTablePushforward (fun word => word.map Int.ofNat) (markedTowerRootSourceSharedMiss (n-s).toNat (s-1).toNat cache).1)
    rw [(sim cache).1]
    exact old.1
  · exact marked_tower_refined_shared_ENTIRE_models_transport _ _ sim cache valid
      (marked_tower_root_R_ENTIRE_source_runtime_miss_cache_models _ _ _ valid.runtime)


/-- Public source branches with the actual direct heterogeneous TT miss. -/
noncomputable def markedTowerRefinedSharedPublicDegreeQuery {K V : Type} (n s : Int)
    (cache : MarkedTowerRefinedDegreeContext K V) :
    Except (Int×Int) (FiniteWeightedTable (List Int))×MarkedTowerRefinedDegreeContext K V :=
  if s-1<1 ∨ n<s then (.error (n,s),cache) else
    match markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
    | some table => (.ok (markedTowerRefinedDegreeTableCopy table),cache)
    | none =>
      let loaded := markedTowerRefinedDegreeDiskLoad cache
      match markedTowerSourceMemoFind (n,s) loaded.1 with
      | some table => (.ok (markedTowerRefinedDegreeTableCopy table),{loaded.2 with tt := (
          markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect (fun entry => .closed entry.1 entry.2)
            (n,s) table loaded.2.tt)})
      | none =>
        let run := markedTowerRefinedSharedPublicDegreeMiss n s loaded.2
        (.ok (markedTowerRefinedDegreeTableCopy run.1),{run.2 with tt := (
          markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect (fun entry => .closed entry.1 entry.2)
            (n,s) run.1 run.2.tt)})

theorem marked_tower_refined_shared_ENTIRE_public_invalid
    {K V : Type} (n s : Int) (invalid : s-1<1 ∨ n<s) (cache : MarkedTowerRefinedDegreeContext K V) :
    markedTowerRefinedSharedPublicDegreeQuery n s cache=(.error (n,s),cache) := by
  simp only [markedTowerRefinedSharedPublicDegreeQuery,ite_eq_left invalid]

theorem marked_tower_refined_shared_ENTIRE_public_closed_hit
    {K V : Type} (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedDegreeContext K V)
    (table : FiniteWeightedTable (List Int))
    (found : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=some table) :
    markedTowerRefinedSharedPublicDegreeQuery n s cache=(.ok table,cache) := by
  simp only [markedTowerRefinedSharedPublicDegreeQuery,ite_eq_right guard,found,
    marked_tower_refined_public_degree_ENTIRE_copy_content]

theorem marked_tower_refined_shared_ENTIRE_public_disk_hit
    {K V : Type} (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedDegreeContext K V)
    (absent : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=none)
    (table : FiniteWeightedTable (List Int))
    (found : markedTowerSourceMemoFind (n,s) (markedTowerRefinedDegreeDiskLoad cache).1=some table) :
    markedTowerRefinedSharedPublicDegreeQuery n s cache=
      (.ok table,markedTowerRefinedDegreeStoreClosed (n,s) table (markedTowerRefinedDegreeDiskLoad cache).2) := by
  simp only [markedTowerRefinedSharedPublicDegreeQuery,ite_eq_right guard,absent,found,
    marked_tower_refined_public_degree_ENTIRE_copy_content,markedTowerRefinedDegreeStoreClosed]

theorem marked_tower_refined_shared_ENTIRE_public_miss_route
    {K V : Type} (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedDegreeContext K V)
    (absent : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=none)
    (diskAbsent : markedTowerSourceMemoFind (n,s) (markedTowerRefinedDegreeDiskLoad cache).1=none) :
    markedTowerRefinedSharedPublicDegreeQuery n s cache=
      let run := markedTowerRefinedSharedPublicDegreeMiss n s (markedTowerRefinedDegreeDiskLoad cache).2
      (.ok run.1,markedTowerRefinedDegreeStoreClosed (n,s) run.1 run.2) := by
  simp only [markedTowerRefinedSharedPublicDegreeQuery,ite_eq_right guard,absent,diskAbsent,
    marked_tower_refined_public_degree_ENTIRE_copy_content,markedTowerRefinedDegreeStoreClosed]

theorem marked_tower_refined_shared_ENTIRE_public_valid_execution
    {K V : Type} (n s : Int) (guard : ¬(s-1<1 ∨ n<s))
    (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache) :
    let run := markedTowerRefinedSharedPublicDegreeQuery n s cache
    ∃ table,run.1=.ok table ∧ MarkedTowerRefinedPublicDegreeTableCorrect (n,s) table ∧
      MarkedTowerRefinedDegreeContextModels run.2 ∧
      markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) run.2.tt=some table := by
  dsimp only
  cases found : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
  | some table =>
    rw [marked_tower_refined_shared_ENTIRE_public_closed_hit n s guard cache table found]
    refine ⟨table,rfl,?_,valid,found⟩
    apply marked_tower_source_memo_ENTIRE_find _ (n,s) _ valid.closed table
    exact (marked_tower_namespace_ENTIRE_lookup _ _ _).symm.trans found
  | none =>
    have loaded := marked_tower_refined_public_degree_ENTIRE_disk_load cache valid
    cases diskFound : markedTowerSourceMemoFind (n,s) (markedTowerRefinedDegreeDiskLoad cache).1 with
    | some table =>
      rw [marked_tower_refined_shared_ENTIRE_public_disk_hit n s guard cache found table diskFound]
      have correct := marked_tower_source_memo_ENTIRE_find _ (n,s) _ loaded.2.2.2.1 table diskFound
      have stored := marked_tower_refined_public_degree_ENTIRE_closed_assignment (n,s) table (markedTowerRefinedDegreeDiskLoad cache).2
      exact ⟨table,rfl,correct,marked_tower_refined_public_degree_ENTIRE_closed_store_models _ _ _ loaded.2.2.2.2 correct,
        stored.2.2.2⟩
    | none =>
      rw [marked_tower_refined_shared_ENTIRE_public_miss_route n s guard cache found diskFound]
      have run := marked_tower_refined_shared_ENTIRE_public_miss_contract n s guard
        (markedTowerRefinedDegreeDiskLoad cache).2 loaded.2.2.2.2
      have stored := marked_tower_refined_public_degree_ENTIRE_closed_assignment (n,s)
        (markedTowerRefinedSharedPublicDegreeMiss n s (markedTowerRefinedDegreeDiskLoad cache).2).1
        (markedTowerRefinedSharedPublicDegreeMiss n s (markedTowerRefinedDegreeDiskLoad cache).2).2
      exact ⟨_,rfl,run.1,marked_tower_refined_public_degree_ENTIRE_closed_store_models _ _ _ run.2 run.1,stored.2.2.2⟩

theorem marked_tower_refined_shared_ENTIRE_public_query_repeat
    {K V : Type} (n s : Int) (guard : ¬(s-1<1 ∨ n<s))
    (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache) :
    let run := markedTowerRefinedSharedPublicDegreeQuery n s cache
    ∃ table,run.1=.ok table ∧
      markedTowerRefinedSharedPublicDegreeQuery n s run.2=(.ok table,run.2) := by
  obtain ⟨table,result,_,_,found⟩ := marked_tower_refined_shared_ENTIRE_public_valid_execution n s guard cache valid
  exact ⟨table,result,marked_tower_refined_shared_ENTIRE_public_closed_hit n s guard _ table found⟩

theorem marked_tower_refined_shared_ENTIRE_public_original_graph_census
    {C K V : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache)
    (consume : List Int → Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSharedPublicDegreeQuery vertices.elements.length (proper+1) cache
    ∃ table,run.1=.ok table ∧ (table.map Prod.fst).Nodup ∧ weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum ∧
      MarkedTowerRefinedDegreeContextModels run.2 := by
  dsimp only
  have total := marked_tower_original_root_ENTIRE_proper_color_total vertices header marks
  have guard : ¬(((markedTowerNumericProperColorPool vertices header marks true).elements.length+1 : Int)-1<1 ∨
      (vertices.elements.length : Int)<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1) := by omega
  obtain ⟨table,result,correct,models,_⟩ := marked_tower_refined_shared_ENTIRE_public_valid_execution
    vertices.elements.length ((markedTowerNumericProperColorPool vertices header marks true).elements.length+1) guard cache valid
  exact ⟨table,result,correct.1,correct.2 C vertices header marks rfl rfl consume,models⟩

theorem marked_tower_refined_shared_ENTIRE_public_original_output_fiber
    {C K V : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache)
    (wanted : List Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSharedPublicDegreeQuery vertices.elements.length (proper+1) cache
    ∃ table,run.1=.ok table ∧ weightedTableLookup table wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat=wanted)⟩ : Int) ∧
      MarkedTowerRefinedDegreeContextModels run.2 := by
  obtain ⟨table,result,_,counted,models⟩ := marked_tower_refined_shared_ENTIRE_public_original_graph_census
    vertices header marks positive cache valid (fun word => if word=wanted then 1 else 0)
  exact ⟨table,result,counted.trans (finite_listing_indicator_count_integer _ _),models⟩

theorem marked_tower_refined_shared_ENTIRE_public_cold_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (consume : List Int → Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSharedPublicDegreeQuery vertices.elements.length (proper+1)
      (markedTowerRefinedDegreeColdContext Unit Unit)
    ∃ table,run.1=.ok table ∧ (table.map Prod.fst).Nodup ∧ weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum ∧
      MarkedTowerRefinedDegreeContextModels run.2 :=
  marked_tower_refined_shared_ENTIRE_public_original_graph_census vertices header marks positive
    (markedTowerRefinedDegreeColdContext Unit Unit) (marked_tower_refined_public_degree_ENTIRE_cold_models Unit Unit) consume

/-- Every original returned graph/tag fiber is counted by direct recursive
heterogeneous Wd operations, retaining all ancestor degree/histogram coordinates
and every independent entry-label multiplicity. -/
theorem marked_tower_refined_shared_ENTIRE_W_original_output_fiber
    {K V : Type} (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    let run := markedTowerRefinedSharedW size marks em depth cache
    weightedTableLookup run.1 wanted=
      (if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
        ((if em then 1 else size-marks : Nat) : Int)*
          (finiteCardinality ⟨subtypeListing
            (markedTowerNumericHierarchyGraphDataListing (size,marks,em) depth)
            (fun data => markedTowerNumericHierarchyGraphDataSignature (size,marks,em) depth data=wanted)⟩ : Int)
      else 0) ∧ MarkedTowerRefinedDegreeContextModels run.2 := by
  dsimp only
  have sim := marked_tower_refined_shared_ENTIRE_W_simulation (K:=K) (V:=V) size marks em depth
  constructor
  · rw [(sim cache).1]
    exact marked_tower_refined_runtime_W_ENTIRE_original_graph_output_fiber size marks em depth positive
      (markedTowerRefinedDegreeRuntimeView cache) valid.runtime wanted
  · exact marked_tower_refined_shared_ENTIRE_models_transport _ _ sim cache valid
      (marked_tower_refined_runtime_W_ENTIRE_execution size marks em depth positive
        (markedTowerRefinedDegreeRuntimeView cache) valid.runtime).2

/-- Every source per-key division assertion also holds in the actual direct
shared TT execution, including absent outputs and rejected/zero-factor groups. -/
theorem marked_tower_refined_shared_ENTIRE_root_group_divmod
    {C K V : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedDegreeContext K V) (valid : MarkedTowerRefinedDegreeContextModels cache)
    (wanted : List Nat) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let numerator := weightedTableLookup (markedTowerRootSourceSharedGroupNumerator plain proper sigma j sing cache).1 wanted
    (Factorial j : Int)*weightedTableLookup
      (markedTowerRootSourceSharedDividedGroup plain proper sigma j sing cache).1 wanted=numerator ∧
      numerator%(Factorial j : Int)=0 := by
  dsimp only
  rw [(marked_tower_refined_shared_ENTIRE_root_group_simulation _ _ sigma j sing cache).1,
    (marked_tower_refined_shared_ENTIRE_root_divided_group_simulation _ _ sigma j sing cache).1]
  exact marked_tower_root_R_ENTIRE_source_runtime_group_divmod vertices header marks sigma j sing sigmaBound arityBound
    (markedTowerRefinedDegreeRuntimeView cache) valid.runtime wanted

end ReducibleFlow.Formal


/-! FR585: direct heterogeneous refined FF level/orbit execution and entire original physical graph census. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every other dptree refinement combination is an independent population. -/
abbrev MarkedTowerRefinedOtherDPFlags := {flags : Bool×Bool // flags≠(true,false)}

/-- Flat source dlvl/dasm keys and exact-multiset dptree keys coexist with
all other dptree flags and arbitrary foreign keys/payloads in the SAME FF state. -/
inductive MarkedTowerRefinedFFEntry (K V : Type) where
  | level : MarkedTowerLevelRawCacheKey → FiniteWeightedTable MarkedTowerRefinedLevelRawKey → MarkedTowerRefinedFFEntry K V
  | assembly : MarkedTowerAssemblyCacheKey → FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey → MarkedTowerRefinedFFEntry K V
  | dp : MarkedTowerAssemblyCacheKey → FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey → MarkedTowerRefinedFFEntry K V
  | otherDP : MarkedTowerAssemblyCacheKey → MarkedTowerRefinedOtherDPFlags → V → MarkedTowerRefinedFFEntry K V
  | foreign : K → V → MarkedTowerRefinedFFEntry K V

def markedTowerRefinedFFLevelSelect {K V : Type} : MarkedTowerRefinedFFEntry K V →
    Option (MarkedTowerLevelRawCacheKey×FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
  | .level key table => some (key,table) | _ => none

def markedTowerRefinedFFAssemblySelect {K V : Type} : MarkedTowerRefinedFFEntry K V →
    Option (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
  | .assembly key table => some (key,table) | _ => none

def markedTowerRefinedFFDPSelect {K V : Type} : MarkedTowerRefinedFFEntry K V →
    Option (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
  | .dp key table => some (key,table) | _ => none

def markedTowerRefinedFFForeignSelect {K V : Type} : MarkedTowerRefinedFFEntry K V → Option (MarkedTowerRefinedFFEntry K V)
  | .otherDP key flags value => some (.otherDP key flags value)
  | .foreign key value => some (.foreign key value)
  | _ => none

/-- Literal bool(refined),bool(stat_refined) flags of a physical dptree key. -/
def markedTowerRefinedFFDPFlags {K V : Type} : MarkedTowerRefinedFFEntry K V → Option (Bool×Bool)
  | .dp _ _ => some (true,false)
  | .otherDP _ flags _ => some flags.val
  | _ => none

theorem marked_tower_refined_FF_ENTIRE_DP_flag_separation
    {K V : Type} (entry : MarkedTowerRefinedFFEntry K V) (key : MarkedTowerAssemblyCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (selected : markedTowerRefinedFFDPSelect entry=some (key,table)) :
    markedTowerRefinedFFDPFlags entry=some (true,false) := by
  cases entry <;> simp_all [markedTowerRefinedFFDPSelect,markedTowerRefinedFFDPFlags]

structure MarkedTowerRefinedFFContext (K V : Type) where
  dictionary : List (MarkedTowerRefinedFFEntry K V)
  mapped : List (LevelSlotSignature×FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)

def markedTowerRefinedFFView {K V : Type} (cache : MarkedTowerRefinedFFContext K V) : MarkedTowerRefinedLevelCache :=
  ⟨markedTowerNamespaceView markedTowerRefinedFFLevelSelect cache.dictionary,cache.mapped,
    ⟨markedTowerNamespaceView markedTowerRefinedFFAssemblySelect cache.dictionary,
      markedTowerNamespaceView markedTowerRefinedFFDPSelect cache.dictionary⟩⟩

def markedTowerRefinedFFForeignView {K V : Type} (cache : MarkedTowerRefinedFFContext K V) :=
  markedTowerNamespaceView markedTowerRefinedFFForeignSelect cache.dictionary

/-- Exact returned table, ENTIRE active cache view, and ordered independent
foreign/other-refinement populations are all retained by source execution. -/
def MarkedTowerRefinedFFSimulates {K V A : Type}
    (actual : MarkedTowerRefinedFFContext K V → A×MarkedTowerRefinedFFContext K V)
    (reference : MarkedTowerRefinedLevelCache → A×MarkedTowerRefinedLevelCache) : Prop :=
  ∀ cache,(actual cache).1=(reference (markedTowerRefinedFFView cache)).1 ∧
    markedTowerRefinedFFView (actual cache).2=(reference (markedTowerRefinedFFView cache)).2 ∧
    markedTowerRefinedFFForeignView (actual cache).2=markedTowerRefinedFFForeignView cache

noncomputable def markedTowerRefinedFFStoreLevel {K V : Type} (key : MarkedTowerLevelRawCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) (cache : MarkedTowerRefinedFFContext K V) :=
  {cache with dictionary := (markedTowerNamespaceStore markedTowerRefinedFFLevelSelect
    (fun entry => .level entry.1 entry.2) key table cache.dictionary)}

noncomputable def markedTowerRefinedFFStoreAssembly {K V : Type} (key : MarkedTowerAssemblyCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey) (cache : MarkedTowerRefinedFFContext K V) :=
  {cache with dictionary := (markedTowerNamespaceStore markedTowerRefinedFFAssemblySelect
    (fun entry => .assembly entry.1 entry.2) key table cache.dictionary)}

noncomputable def markedTowerRefinedFFStoreDP {K V : Type} (key : MarkedTowerAssemblyCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey) (cache : MarkedTowerRefinedFFContext K V) :=
  {cache with dictionary := (markedTowerNamespaceStore markedTowerRefinedFFDPSelect
    (fun entry => .dp entry.1 entry.2) key table cache.dictionary)}

theorem marked_tower_refined_FF_ENTIRE_level_assignment
    {K V : Type} (key : MarkedTowerLevelRawCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) (cache : MarkedTowerRefinedFFContext K V) :
    markedTowerRefinedFFView (markedTowerRefinedFFStoreLevel key table cache)={markedTowerRefinedFFView cache with dlevelG := (markedTowerSourceMemoStore key table (markedTowerRefinedFFView cache).dlevelG)} ∧
      markedTowerRefinedFFForeignView (markedTowerRefinedFFStoreLevel key table cache)=markedTowerRefinedFFForeignView cache := by
  have levelView := marked_tower_namespace_ENTIRE_assignment (markedTowerRefinedFFLevelSelect (K:=K) (V:=V))
    (fun entry => MarkedTowerRefinedFFEntry.level entry.1 entry.2) (fun _ => rfl) key table cache.dictionary
  have assemblyView := marked_tower_namespace_ENTIRE_other_assignment (markedTowerRefinedFFLevelSelect (K:=K) (V:=V))
    (fun entry => MarkedTowerRefinedFFEntry.level entry.1 entry.2) markedTowerRefinedFFAssemblySelect
    (by intro entry hit; cases entry <;> simp_all [markedTowerRefinedFFLevelSelect,markedTowerRefinedFFAssemblySelect])
    (fun _ => rfl) key table cache.dictionary
  have dpView := marked_tower_namespace_ENTIRE_other_assignment (markedTowerRefinedFFLevelSelect (K:=K) (V:=V))
    (fun entry => MarkedTowerRefinedFFEntry.level entry.1 entry.2) markedTowerRefinedFFDPSelect
    (by intro entry hit; cases entry <;> simp_all [markedTowerRefinedFFLevelSelect,markedTowerRefinedFFDPSelect])
    (fun _ => rfl) key table cache.dictionary
  have foreignView := marked_tower_namespace_ENTIRE_other_assignment (markedTowerRefinedFFLevelSelect (K:=K) (V:=V))
    (fun entry => MarkedTowerRefinedFFEntry.level entry.1 entry.2) markedTowerRefinedFFForeignSelect
    (by intro entry hit; cases entry <;> simp_all [markedTowerRefinedFFLevelSelect,markedTowerRefinedFFForeignSelect])
    (fun _ => rfl) key table cache.dictionary
  constructor
  · dsimp only [markedTowerRefinedFFStoreLevel,markedTowerRefinedFFView]
    rw [levelView,assemblyView,dpView]
  · exact foreignView

theorem marked_tower_refined_FF_ENTIRE_assembly_assignment
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey) (cache : MarkedTowerRefinedFFContext K V) :
    markedTowerRefinedFFView (markedTowerRefinedFFStoreAssembly key table cache)={markedTowerRefinedFFView cache with assembly := ({(markedTowerRefinedFFView cache).assembly with dasm := (markedTowerSourceMemoStore key table (markedTowerRefinedFFView cache).assembly.dasm)})} ∧
      markedTowerRefinedFFForeignView (markedTowerRefinedFFStoreAssembly key table cache)=markedTowerRefinedFFForeignView cache := by
  have levelView := marked_tower_namespace_ENTIRE_other_assignment (markedTowerRefinedFFAssemblySelect (K:=K) (V:=V))
    (fun entry => MarkedTowerRefinedFFEntry.assembly entry.1 entry.2) markedTowerRefinedFFLevelSelect
    (by intro entry hit; cases entry <;> simp_all [markedTowerRefinedFFAssemblySelect,markedTowerRefinedFFLevelSelect])
    (fun _ => rfl) key table cache.dictionary
  have assemblyView := marked_tower_namespace_ENTIRE_assignment (markedTowerRefinedFFAssemblySelect (K:=K) (V:=V))
    (fun entry => MarkedTowerRefinedFFEntry.assembly entry.1 entry.2) (fun _ => rfl) key table cache.dictionary
  have dpView := marked_tower_namespace_ENTIRE_other_assignment (markedTowerRefinedFFAssemblySelect (K:=K) (V:=V))
    (fun entry => MarkedTowerRefinedFFEntry.assembly entry.1 entry.2) markedTowerRefinedFFDPSelect
    (by intro entry hit; cases entry <;> simp_all [markedTowerRefinedFFAssemblySelect,markedTowerRefinedFFDPSelect])
    (fun _ => rfl) key table cache.dictionary
  have foreignView := marked_tower_namespace_ENTIRE_other_assignment (markedTowerRefinedFFAssemblySelect (K:=K) (V:=V))
    (fun entry => MarkedTowerRefinedFFEntry.assembly entry.1 entry.2) markedTowerRefinedFFForeignSelect
    (by intro entry hit; cases entry <;> simp_all [markedTowerRefinedFFAssemblySelect,markedTowerRefinedFFForeignSelect])
    (fun _ => rfl) key table cache.dictionary
  constructor
  · dsimp only [markedTowerRefinedFFStoreAssembly,markedTowerRefinedFFView]
    rw [levelView,assemblyView,dpView]
  · exact foreignView

theorem marked_tower_refined_FF_ENTIRE_dp_assignment
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey) (cache : MarkedTowerRefinedFFContext K V) :
    markedTowerRefinedFFView (markedTowerRefinedFFStoreDP key table cache)={markedTowerRefinedFFView cache with assembly := ({(markedTowerRefinedFFView cache).assembly with dptree := (markedTowerSourceMemoStore key table (markedTowerRefinedFFView cache).assembly.dptree)})} ∧
      markedTowerRefinedFFForeignView (markedTowerRefinedFFStoreDP key table cache)=markedTowerRefinedFFForeignView cache := by
  have levelView := marked_tower_namespace_ENTIRE_other_assignment (markedTowerRefinedFFDPSelect (K:=K) (V:=V))
    (fun entry => MarkedTowerRefinedFFEntry.dp entry.1 entry.2) markedTowerRefinedFFLevelSelect
    (by intro entry hit; cases entry <;> simp_all [markedTowerRefinedFFDPSelect,markedTowerRefinedFFLevelSelect])
    (fun _ => rfl) key table cache.dictionary
  have assemblyView := marked_tower_namespace_ENTIRE_other_assignment (markedTowerRefinedFFDPSelect (K:=K) (V:=V))
    (fun entry => MarkedTowerRefinedFFEntry.dp entry.1 entry.2) markedTowerRefinedFFAssemblySelect
    (by intro entry hit; cases entry <;> simp_all [markedTowerRefinedFFDPSelect,markedTowerRefinedFFAssemblySelect])
    (fun _ => rfl) key table cache.dictionary
  have dpView := marked_tower_namespace_ENTIRE_assignment (markedTowerRefinedFFDPSelect (K:=K) (V:=V))
    (fun entry => MarkedTowerRefinedFFEntry.dp entry.1 entry.2) (fun _ => rfl) key table cache.dictionary
  have foreignView := marked_tower_namespace_ENTIRE_other_assignment (markedTowerRefinedFFDPSelect (K:=K) (V:=V))
    (fun entry => MarkedTowerRefinedFFEntry.dp entry.1 entry.2) markedTowerRefinedFFForeignSelect
    (by intro entry hit; cases entry <;> simp_all [markedTowerRefinedFFDPSelect,markedTowerRefinedFFForeignSelect])
    (fun _ => rfl) key table cache.dictionary
  constructor
  · dsimp only [markedTowerRefinedFFStoreDP,markedTowerRefinedFFView]
    rw [levelView,assemblyView,dpView]
  · exact foreignView

theorem marked_tower_refined_FF_ENTIRE_flatMap_simulation
    {K V I A : Type}
    (actual : I → MarkedTowerRefinedFFContext K V → List A×MarkedTowerRefinedFFContext K V)
    (reference : I → MarkedTowerRefinedLevelCache → List A×MarkedTowerRefinedLevelCache)
    (correct : ∀ i,MarkedTowerRefinedFFSimulates (actual i) (reference i)) (indices : List I) :
    MarkedTowerRefinedFFSimulates (markedTowerLevelStateFlatMap actual indices)
      (markedTowerLevelStateFlatMap reference indices) := by
  intro cache
  induction indices generalizing cache with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i rest ih =>
    have first := correct i cache
    have later := ih (actual i cache).2
    refine ⟨?_,?_,later.2.2.trans first.2.2⟩
    · change (actual i cache).1++(markedTowerLevelStateFlatMap actual rest (actual i cache).2).1=_
      rw [first.1,later.1,first.2.1]
      rfl
    · change markedTowerRefinedFFView (markedTowerLevelStateFlatMap actual rest (actual i cache).2).2=_
      rw [later.2.1,first.2.1]
      rfl

theorem marked_tower_refined_FF_ENTIRE_bind_simulation
    {K V A B : Type}
    (actual : MarkedTowerRefinedFFContext K V → A×MarkedTowerRefinedFFContext K V)
    (reference : MarkedTowerRefinedLevelCache → A×MarkedTowerRefinedLevelCache)
    (next : A → MarkedTowerRefinedFFContext K V → B×MarkedTowerRefinedFFContext K V)
    (referenceNext : A → MarkedTowerRefinedLevelCache → B×MarkedTowerRefinedLevelCache)
    (firstCorrect : MarkedTowerRefinedFFSimulates actual reference)
    (nextCorrect : ∀ value,MarkedTowerRefinedFFSimulates (next value) (referenceNext value)) :
    MarkedTowerRefinedFFSimulates
      (fun cache => let first := actual cache; next first.1 first.2)
      (fun cache => let first := reference cache; referenceNext first.1 first.2) := by
  intro cache
  have first := firstCorrect cache
  have later := nextCorrect (actual cache).1 (actual cache).2
  refine ⟨?_,?_,later.2.2.trans first.2.2⟩
  · simpa only [first.1,first.2.1] using later.1
  · simpa only [first.1,first.2.1] using later.2.1

theorem marked_tower_refined_FF_ENTIRE_map_simulation
    {K V A B : Type}
    (actual : MarkedTowerRefinedFFContext K V → A×MarkedTowerRefinedFFContext K V)
    (reference : MarkedTowerRefinedLevelCache → A×MarkedTowerRefinedLevelCache)
    (mapping : A → B) (correct : MarkedTowerRefinedFFSimulates actual reference) :
    MarkedTowerRefinedFFSimulates (fun cache => let run := actual cache; (mapping run.1,run.2))
      (fun cache => let run := reference cache; (mapping run.1,run.2)) :=
  marked_tower_refined_FF_ENTIRE_bind_simulation actual reference
    (fun value cache => (mapping value,cache)) (fun value cache => (mapping value,cache)) correct
    (by intro value cache; exact ⟨rfl,rfl,rfl⟩)

/-- Lift an assembly operation to the entire protected level-cache state. -/
def markedTowerRefinedFFLiftAssembly {A : Type} (run : MarkedTowerRefinedAssemblyCache → A×MarkedTowerRefinedAssemblyCache)
    (cache : MarkedTowerRefinedLevelCache) : A×MarkedTowerRefinedLevelCache :=
  let result := run cache.assembly
  (result.1,{cache with assembly := result.2})

/-- A native exact-multiset DP miss writes its literal (true,false) dptree
namespace, while every other flag/key population stays untouched. -/
noncomputable def markedTowerRefinedFFDPCached {K V : Type} (key : MarkedTowerAssemblyCacheKey)
    (cache : MarkedTowerRefinedFFContext K V) : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedFFContext K V :=
  match markedTowerNamespaceFind markedTowerRefinedFFDPSelect key cache.dictionary with
  | some table => (table,cache)
  | none =>
    let table := markedTowerRefinedAssemblyNativeRawTable key.1 key.2.1 key.2.2.1 key.2.2.2
    (table,markedTowerRefinedFFStoreDP key table cache)

theorem marked_tower_refined_FF_ENTIRE_DP_simulation
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) :
    MarkedTowerRefinedFFSimulates (K:=K) (V:=V) (markedTowerRefinedFFDPCached key)
      (markedTowerRefinedFFLiftAssembly (markedTowerRefinedAssemblyDPCached key)) := by
  intro cache
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedFFDPSelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerRefinedFFDPSelect key cache.dictionary with
  | some table =>
    simp only [markedTowerRefinedFFDPCached,markedTowerRefinedFFLiftAssembly,markedTowerRefinedAssemblyDPCached,
      markedTowerRefinedFFView,←lookup,found]
    exact ⟨trivial,trivial,trivial⟩
  | none =>
    have assigned := marked_tower_refined_FF_ENTIRE_dp_assignment key
      (markedTowerRefinedAssemblyNativeRawTable key.1 key.2.1 key.2.2.1 key.2.2.2) cache
    simp only [markedTowerRefinedFFDPCached,markedTowerRefinedFFLiftAssembly,markedTowerRefinedAssemblyDPCached,
      markedTowerRefinedFFView,←lookup,found]
    exact ⟨trivial,assigned⟩

/-- Flat dasm lookup/store around the native DP. Disk is an explicitly
supplied external value; its parsing, loader and getter side effects remain a
separate source I/O bridge, not silently included in this operation. -/
noncomputable def markedTowerRefinedFFAssemblyRawCached {K V : Type}
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedFFContext K V) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedFFContext K V :=
  match markedTowerNamespaceFind markedTowerRefinedFFAssemblySelect key cache.dictionary with
  | some table => (table,cache)
  | none =>
    match disk key with
    | some table => (table,markedTowerRefinedFFStoreAssembly key table cache)
    | none =>
      let run := markedTowerRefinedFFDPCached key cache
      let table := weightedTableRemoveZeros run.1
      (table,markedTowerRefinedFFStoreAssembly key table run.2)

theorem marked_tower_refined_FF_ENTIRE_assembly_raw_simulation
    {K V : Type}
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) :
    MarkedTowerRefinedFFSimulates (K:=K) (V:=V) (markedTowerRefinedFFAssemblyRawCached disk key)
      (markedTowerRefinedFFLiftAssembly (markedTowerRefinedAssemblyRawCached disk key)) := by
  have miss := marked_tower_refined_FF_ENTIRE_bind_simulation (K:=K) (V:=V) _ _
    (fun rows cache => let table := weightedTableRemoveZeros rows
      (table,markedTowerRefinedFFStoreAssembly key table cache))
    (fun rows cache => let table := weightedTableRemoveZeros rows
      (table,{cache with assembly := ({cache.assembly with dasm := (markedTowerSourceMemoStore key table cache.assembly.dasm)})}))
    (marked_tower_refined_FF_ENTIRE_DP_simulation key)
    (by intro rows cache; exact ⟨rfl,marked_tower_refined_FF_ENTIRE_assembly_assignment key (weightedTableRemoveZeros rows) cache⟩)
  intro cache
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedFFAssemblySelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerRefinedFFAssemblySelect key cache.dictionary with
  | some table =>
    simp only [markedTowerRefinedFFAssemblyRawCached,markedTowerRefinedFFLiftAssembly,
      markedTowerRefinedAssemblyRawCached,markedTowerRefinedFFView,←lookup,found]
    exact ⟨trivial,trivial,trivial⟩
  | none =>
    cases external : disk key with
    | some table =>
      have assigned := marked_tower_refined_FF_ENTIRE_assembly_assignment key table cache
      simp only [markedTowerRefinedFFAssemblyRawCached,markedTowerRefinedFFLiftAssembly,
        markedTowerRefinedAssemblyRawCached,markedTowerRefinedFFView,←lookup,found,external]
      exact ⟨trivial,assigned⟩
    | none =>
      simpa only [markedTowerRefinedFFAssemblyRawCached,markedTowerRefinedFFLiftAssembly,
        markedTowerRefinedAssemblyRawCached,markedTowerRefinedFFView,←lookup,found,external] using miss cache

noncomputable def markedTowerRefinedFFLevelAssemblyCached {K V : Type}
    (rows : List LevelSlotSignature) (size : Nat) (present : Bool) :
    MarkedTowerRefinedFFContext K V → FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedFFContext K V :=
  markedTowerRefinedFFAssemblyRawCached (fun _ => none) (rows.length,size,(markedTowerLevelLiteralMaskPair rows).1,present)

theorem marked_tower_refined_FF_ENTIRE_level_assembly_simulation
    {K V : Type} (rows : List LevelSlotSignature) (size : Nat) (present : Bool) :
    MarkedTowerRefinedFFSimulates (K:=K) (V:=V) (markedTowerRefinedFFLevelAssemblyCached rows size present)
      (markedTowerRefinedLevelAssemblyCached rows size present) :=
  marked_tower_refined_FF_ENTIRE_assembly_raw_simulation (fun _ => none) _

abbrev MarkedTowerRefinedFFLevelQuery (K V : Type) := Nat → Nat → Nat → Bool →
  MarkedTowerRefinedFFContext K V → FiniteWeightedTable MarkedTowerRefinedLevelRawKey×MarkedTowerRefinedFFContext K V

/-- Mapped-slot LRU is independent of the shared FF dictionary; misses recurse
through the actual dlvl operation and retain the whole returned FF state. -/
noncomputable def markedTowerRefinedFFMappedCached {K V : Type}
    (query : MarkedTowerRefinedFFLevelQuery K V) (signature : LevelSlotSignature) (cache : MarkedTowerRefinedFFContext K V) :
    FiniteWeightedTable MarkedTowerRefinedMappedSlotKey×MarkedTowerRefinedFFContext K V :=
  match markedTowerSourceMemoFind signature cache.mapped with
  | some table => (table,cache)
  | none =>
    let run := query (signature.size-1) (levelSlotRecursiveMarkBudget signature)
      (levelSlotRecursiveChildBudget signature) signature.absorbed cache
    let table := markedTowerRefinedMappedSlotRun signature.rootColor run.1
    (table,{run.2 with mapped := markedTowerSourceMemoStore signature table run.2.mapped})

theorem marked_tower_refined_FF_ENTIRE_mapped_simulation
    {K V : Type} (actual : MarkedTowerRefinedFFLevelQuery K V) (reference : MarkedTowerRefinedLevelCachedQuery)
    (callback : ∀ size mu chi present,MarkedTowerRefinedFFSimulates (actual size mu chi present) (reference size mu chi present))
    (signature : LevelSlotSignature) :
    MarkedTowerRefinedFFSimulates (markedTowerRefinedFFMappedCached actual signature)
      (markedTowerRefinedMappedCached reference signature) := by
  have miss := marked_tower_refined_FF_ENTIRE_bind_simulation (K:=K) (V:=V) _ _
    (fun rows cache => let table := markedTowerRefinedMappedSlotRun signature.rootColor rows
      (table,{cache with mapped := markedTowerSourceMemoStore signature table cache.mapped}))
    (fun rows cache => let table := markedTowerRefinedMappedSlotRun signature.rootColor rows
      (table,{cache with mapped := markedTowerSourceMemoStore signature table cache.mapped}))
    (callback (signature.size-1) (levelSlotRecursiveMarkBudget signature) (levelSlotRecursiveChildBudget signature) signature.absorbed)
    (by intro rows cache; exact ⟨rfl,rfl,rfl⟩)
  intro cache
  unfold markedTowerRefinedFFMappedCached markedTowerRefinedMappedCached
  cases found : markedTowerSourceMemoFind signature cache.mapped with
  | some table => simp [markedTowerRefinedFFView,found]
  | none => simpa only [markedTowerRefinedFFView,found] using miss cache

theorem marked_tower_refined_FF_ENTIRE_DFS_simulation
    {K V : Type}
    (actualSlot : LevelSlotSignature → MarkedTowerRefinedFFContext K V →
      FiniteWeightedTable MarkedTowerRefinedMappedSlotKey×MarkedTowerRefinedFFContext K V)
    (referenceSlot : LevelSlotSignature → MarkedTowerRefinedLevelCache →
      FiniteWeightedTable MarkedTowerRefinedMappedSlotKey×MarkedTowerRefinedLevelCache)
    (actualAssembly : List LevelSlotSignature → Nat → Bool → MarkedTowerRefinedFFContext K V →
      FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedFFContext K V)
    (referenceAssembly : List LevelSlotSignature → Nat → Bool → MarkedTowerRefinedLevelCache →
      FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedLevelCache)
    (slotSimulates : ∀ signature,MarkedTowerRefinedFFSimulates (actualSlot signature) (referenceSlot signature))
    (assemblySimulates : ∀ rows size present,
      MarkedTowerRefinedFFSimulates (actualAssembly rows size present) (referenceAssembly rows size present))
    (left size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature)
    (rows : List LevelSlotSignature) (slots : List (FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)) :
    MarkedTowerRefinedFFSimulates
      (markedTowerRefinedCachedDFS actualSlot actualAssembly left size mu chi phi present previous rows slots)
      (markedTowerRefinedCachedDFS referenceSlot referenceAssembly left size mu chi phi present previous rows slots) := by
  induction left generalizing size mu chi phi present previous rows slots with
  | zero =>
    intro cache
    simp only [markedTowerRefinedCachedDFS]
    split
    · have sim := assemblySimulates rows size present cache
      exact ⟨congrArg (fun table => [(rows,markedTowerRefinedExecutedLeafTable rows slots table present)]) sim.1,sim.2⟩
    · exact ⟨rfl,rfl,rfl⟩
  | succ left ih =>
    apply marked_tower_refined_FF_ENTIRE_flatMap_simulation
    intro signature cache
    have sim := slotSimulates signature cache
    by_cases empty : (referenceSlot signature (markedTowerRefinedFFView cache)).1=[]
    · simp only [sim.1,empty,ite_true]
      exact ⟨trivial,sim.2⟩
    · simp only [sim.1,empty,ite_false]
      have later := ih (size-signature.size) (mu-signature.markCount)
        (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
        (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
        (rows++[signature]) (slots++[(referenceSlot signature (markedTowerRefinedFFView cache)).1])
        (actualSlot signature cache).2
      rw [sim.2.1] at later
      exact ⟨later.1,later.2.1,later.2.2.trans sim.2.2⟩

section RefinedFFLoops
variable {K V : Type}
    (actualSlot : LevelSlotSignature → MarkedTowerRefinedFFContext K V →
      FiniteWeightedTable MarkedTowerRefinedMappedSlotKey×MarkedTowerRefinedFFContext K V)
    (referenceSlot : LevelSlotSignature → MarkedTowerRefinedLevelCache →
      FiniteWeightedTable MarkedTowerRefinedMappedSlotKey×MarkedTowerRefinedLevelCache)
    (actualAssembly : List LevelSlotSignature → Nat → Bool → MarkedTowerRefinedFFContext K V →
      FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedFFContext K V)
    (referenceAssembly : List LevelSlotSignature → Nat → Bool → MarkedTowerRefinedLevelCache →
      FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedLevelCache)
    (slotSimulates : ∀ signature,MarkedTowerRefinedFFSimulates (actualSlot signature) (referenceSlot signature))
    (assemblySimulates : ∀ rows size present,
      MarkedTowerRefinedFFSimulates (actualAssembly rows size present) (referenceAssembly rows size present))
include slotSimulates assemblySimulates

/-- Complete descriptor/filler coefficients, actual slot products and assembly
rows all precede the whole tmp quotient, with exact direct FF state simulation. -/
theorem marked_tower_refined_FF_ENTIRE_tmp_simulation
    (size mu chi : Nat) (present : Bool) (c : Nat) :
    MarkedTowerRefinedFFSimulates (markedTowerRefinedCachedTmp actualSlot actualAssembly size mu chi present c)
      (markedTowerRefinedCachedTmp referenceSlot referenceAssembly size mu chi present c) := by
  intro cache
  have sim := marked_tower_refined_FF_ENTIRE_DFS_simulation actualSlot referenceSlot actualAssembly referenceAssembly
    slotSimulates assemblySimulates c size mu chi (size-mu-chi-bitValue present) present none [] [] cache
  unfold markedTowerRefinedCachedTmp
  refine ⟨?_,sim.2⟩
  dsimp only
  rw [sim.1]

theorem marked_tower_refined_FF_ENTIRE_stratum_simulation
    (size mu chi : Nat) (present : Bool) (c : Nat) :
    MarkedTowerRefinedFFSimulates (markedTowerRefinedCachedStratum actualSlot actualAssembly size mu chi present c)
      (markedTowerRefinedCachedStratum referenceSlot referenceAssembly size mu chi present c) := by
  unfold markedTowerRefinedCachedStratum
  exact marked_tower_refined_FF_ENTIRE_map_simulation _ _ (markedTowerRawQuotientTable (Factorial c))
    (marked_tower_refined_FF_ENTIRE_tmp_simulation actualSlot referenceSlot actualAssembly referenceAssembly
      slotSimulates assemblySimulates size mu chi present c)

/-- ALL arities retain the signed complete coefficient sums, exact quotient,
coalescing and every source FF update, including empty rejected branches. -/
theorem marked_tower_refined_FF_ENTIRE_miss_simulation
    (size mu chi : Nat) (present : Bool) :
    MarkedTowerRefinedFFSimulates (markedTowerRefinedCachedMiss actualSlot actualAssembly size mu chi present)
      (markedTowerRefinedCachedMiss referenceSlot referenceAssembly size mu chi present) := by
  intro cache
  unfold markedTowerRefinedCachedMiss
  split
  · have sim := marked_tower_refined_FF_ENTIRE_flatMap_simulation _ _
      (fun c : Fin (size+1) => marked_tower_refined_FF_ENTIRE_stratum_simulation actualSlot referenceSlot actualAssembly referenceAssembly
        slotSimulates assemblySimulates size mu chi present c.val) (finListing (size+1)).elements cache
    exact ⟨congrArg weightedTableCompact sim.1,sim.2⟩
  · exact ⟨rfl,rfl,rfl⟩
end RefinedFFLoops

/-- Actual dlvl lookup/store and mapped recursion run through the same flat
FF dictionary as dasm and exact-multiset dptree; no namespace reconstruction. -/
noncomputable def markedTowerRefinedFFLevelFuel {K V : Type} : Nat → MarkedTowerRefinedFFLevelQuery K V
  | 0,size,mu,chi,present,cache =>
    ((markedTowerNamespaceFind markedTowerRefinedFFLevelSelect (size,mu,chi,present) cache.dictionary).getD [],cache)
  | fuel+1,size,mu,chi,present,cache =>
    match markedTowerNamespaceFind markedTowerRefinedFFLevelSelect (size,mu,chi,present) cache.dictionary with
    | some table => (table,cache)
    | none =>
      let run := markedTowerRefinedCachedMiss
        (markedTowerRefinedFFMappedCached (markedTowerRefinedFFLevelFuel fuel))
        markedTowerRefinedFFLevelAssemblyCached size mu chi present cache
      (run.1,markedTowerRefinedFFStoreLevel (size,mu,chi,present) run.1 run.2)

/-- Exact complete table/state coupling holds at EVERY fuel and arithmetic
input; no graph grammar, cache correctness, output bounds or size adequacy is a
premise of the direct source FF operation simulation. -/
theorem marked_tower_refined_FF_ENTIRE_level_fuel_simulation
    {K V : Type} (fuel size mu chi : Nat) (present : Bool) :
    MarkedTowerRefinedFFSimulates (K:=K) (V:=V)
      (markedTowerRefinedFFLevelFuel fuel size mu chi present)
      (markedTowerRefinedLevelCachedFuel fuel size mu chi present) := by
  induction fuel generalizing size mu chi present with
  | zero =>
    intro cache
    have lookup : markedTowerSourceMemoFind (size,mu,chi,present) (markedTowerRefinedFFView cache).dlevelG=
        markedTowerNamespaceFind markedTowerRefinedFFLevelSelect (size,mu,chi,present) cache.dictionary :=
      (marked_tower_namespace_ENTIRE_lookup _ _ _).symm
    simp only [markedTowerRefinedFFLevelFuel,markedTowerRefinedLevelCachedFuel,lookup]
    exact ⟨trivial,trivial,trivial⟩
  | succ fuel ih =>
    intro cache
    have lookup : markedTowerSourceMemoFind (size,mu,chi,present) (markedTowerRefinedFFView cache).dlevelG=
        markedTowerNamespaceFind markedTowerRefinedFFLevelSelect (size,mu,chi,present) cache.dictionary :=
      (marked_tower_namespace_ENTIRE_lookup _ _ _).symm
    cases found : markedTowerNamespaceFind markedTowerRefinedFFLevelSelect (size,mu,chi,present) cache.dictionary with
    | some table =>
      simp only [markedTowerRefinedFFLevelFuel,markedTowerRefinedLevelCachedFuel,lookup,found]
      exact ⟨trivial,trivial,trivial⟩
    | none =>
      have sim := marked_tower_refined_FF_ENTIRE_miss_simulation
        (markedTowerRefinedFFMappedCached (markedTowerRefinedFFLevelFuel fuel))
        (markedTowerRefinedMappedCached (markedTowerRefinedLevelCachedFuel fuel))
        markedTowerRefinedFFLevelAssemblyCached markedTowerRefinedLevelAssemblyCached
        (marked_tower_refined_FF_ENTIRE_mapped_simulation _ _ ih)
        marked_tower_refined_FF_ENTIRE_level_assembly_simulation size mu chi present cache
      have stored := marked_tower_refined_FF_ENTIRE_level_assignment (size,mu,chi,present)
        (markedTowerRefinedCachedMiss (markedTowerRefinedFFMappedCached (markedTowerRefinedFFLevelFuel fuel))
          markedTowerRefinedFFLevelAssemblyCached size mu chi present cache).1
        (markedTowerRefinedCachedMiss (markedTowerRefinedFFMappedCached (markedTowerRefinedFFLevelFuel fuel))
          markedTowerRefinedFFLevelAssemblyCached size mu chi present cache).2
      simp only [markedTowerRefinedFFLevelFuel,markedTowerRefinedLevelCachedFuel,lookup,found]
      refine ⟨sim.1,?_,stored.2.trans sim.2.2⟩
      rw [stored.1,sim.1,sim.2.1]

noncomputable def markedTowerRefinedFFLevelSource {K V : Type} (size mu chi : Nat) (present : Bool) :
    MarkedTowerRefinedFFContext K V → FiniteWeightedTable MarkedTowerRefinedLevelRawKey×MarkedTowerRefinedFFContext K V :=
  markedTowerRefinedFFLevelFuel (size+1) size mu chi present

theorem marked_tower_refined_FF_ENTIRE_level_source_simulation
    {K V : Type} (size mu chi : Nat) (present : Bool) :
    MarkedTowerRefinedFFSimulates (K:=K) (V:=V) (markedTowerRefinedFFLevelSource size mu chi present)
      (markedTowerRefinedLevelCachedSource size mu chi present) :=
  marked_tower_refined_FF_ENTIRE_level_fuel_simulation (size+1) size mu chi present

/-- The complete returned raw table is the protected graph-correct stock,
and the actual source-state view retains every updated native cache namespace. -/
theorem marked_tower_refined_FF_ENTIRE_level_dictionary
    {K V : Type} (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedFFContext K V)
    (valid : MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView cache)) :
    let run := markedTowerRefinedFFLevelSource size mu chi present cache
    MarkedTowerRefinedLevelTableCorrect (size,mu,chi,present) run.1 ∧
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView run.2) ∧
      markedTowerRefinedFFForeignView run.2=markedTowerRefinedFFForeignView cache := by
  have sim := marked_tower_refined_FF_ENTIRE_level_source_simulation size mu chi present cache
  have counted := marked_tower_refined_level_cached_source_ENTIRE_dictionary size mu chi present (markedTowerRefinedFFView cache) valid
  exact ⟨sim.1.symm ▸ counted.1,sim.2.1.symm ▸ counted.2,sim.2.2⟩

/-- Every original physical refined-key fiber, including absent outputs, has
its ENTIRE graph count under direct heterogeneous FF recursion and native DP. -/
theorem marked_tower_refined_FF_ENTIRE_level_original_physical_graph_count
    {C K V : Type} {header : C} (vertices : FiniteListing C) {marks children : C → Prop} {ret : Option C}
    (colors : LevelSlotColorSpec header marks children ret) (cache : MarkedTowerRefinedFFContext K V)
    (valid : MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView cache)) (wanted : MarkedTowerRefinedLevelRawKey) :
    let run := markedTowerRefinedFFLevelSource (vertices.elements.length-1)
      (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome cache
    weightedTableLookup run.1 wanted=
      (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) ret)
        (fun graph => markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=wanted)⟩ : Int) ∧
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView run.2) ∧
      markedTowerRefinedFFForeignView run.2=markedTowerRefinedFFForeignView cache := by
  have sim := marked_tower_refined_FF_ENTIRE_level_source_simulation (vertices.elements.length-1)
    (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome cache
  have counted := marked_tower_refined_level_cached_source_ENTIRE_physical_graph_count vertices colors (markedTowerRefinedFFView cache) valid wanted
  exact ⟨(congrArg (fun table => weightedTableLookup table wanted) sim.1).trans counted.1,
    sim.2.1.symm ▸ counted.2,sim.2.2⟩

/-- Positive and unique final dictionary rows survive exact FF execution;
temporary signed assembly/DFS rows are never promoted to a final count. -/
theorem marked_tower_refined_FF_ENTIRE_level_payload
    {K V : Type} (size mu chi : Nat) (present : Bool) (guard : mu+chi+bitValue present≤size)
    (cache : MarkedTowerRefinedFFContext K V) (valid : MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView cache)) :
    let run := markedTowerRefinedFFLevelSource size mu chi present cache
    (∀ entry∈run.1,0<entry.2) ∧ (run.1.map Prod.fst).Nodup ∧
      (∀ key,weightedTableLookup run.1 key=weightedTableLookup (markedTowerRefinedNumericOriginalStock size mu chi present) key) ∧
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView run.2) := by
  have sim := marked_tower_refined_FF_ENTIRE_level_source_simulation size mu chi present cache
  have counted := marked_tower_refined_level_cached_source_ENTIRE_payload size mu chi present guard (markedTowerRefinedFFView cache) valid
  exact ⟨sim.1.symm ▸ counted.1,sim.1.symm ▸ counted.2.1,sim.1.symm ▸ counted.2.2.1,
    sim.2.1.symm ▸ counted.2.2.2⟩

def markedTowerRefinedFFColdContext (K V : Type) : MarkedTowerRefinedFFContext K V := ⟨[],[]⟩

theorem marked_tower_refined_FF_ENTIRE_cold_models (K V : Type) :
    MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView (markedTowerRefinedFFColdContext K V)) :=
  marked_tower_refined_level_ENTIRE_cold_models

/-- Cold original graph count requires no archive/cache correctness premise. -/
theorem marked_tower_refined_FF_ENTIRE_cold_original_physical_graph_count
    {C : Type} {header : C} (vertices : FiniteListing C) {marks children : C → Prop} {ret : Option C}
    (colors : LevelSlotColorSpec header marks children ret) (wanted : MarkedTowerRefinedLevelRawKey) :
    let run := markedTowerRefinedFFLevelSource (vertices.elements.length-1)
      (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome
      (markedTowerRefinedFFColdContext Unit Unit)
    weightedTableLookup run.1 wanted=
      (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) ret)
        (fun graph => markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=wanted)⟩ : Int) ∧
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView run.2) ∧ markedTowerRefinedFFForeignView run.2=[] :=
  marked_tower_refined_FF_ENTIRE_level_original_physical_graph_count vertices colors
    (markedTowerRefinedFFColdContext Unit Unit) (marked_tower_refined_FF_ENTIRE_cold_models Unit Unit) wanted

/-- Independent orbit LRUs surround the ACTUAL shared FF level state. -/
structure MarkedTowerRefinedFFOrbitContext (K V : Type) where
  ff : MarkedTowerRefinedFFContext K V
  dM : List (MarkedTowerRefinedOrbitQueryKey×FiniteWeightedTable MarkedTowerRefinedMOrbitKey)
  dR : List (MarkedTowerRefinedOrbitQueryKey×FiniteWeightedTable MarkedTowerRefinedROrbitKey)

def markedTowerRefinedFFOrbitView {K V : Type} (cache : MarkedTowerRefinedFFOrbitContext K V) : MarkedTowerRefinedOrbitCache :=
  ⟨cache.dM,cache.dR,markedTowerRefinedFFView cache.ff⟩

def MarkedTowerRefinedFFOrbitSimulates {K V A : Type}
    (actual : MarkedTowerRefinedFFOrbitContext K V → A×MarkedTowerRefinedFFOrbitContext K V)
    (reference : MarkedTowerRefinedOrbitCache → A×MarkedTowerRefinedOrbitCache) : Prop :=
  ∀ cache,(actual cache).1=(reference (markedTowerRefinedFFOrbitView cache)).1 ∧
    markedTowerRefinedFFOrbitView (actual cache).2=(reference (markedTowerRefinedFFOrbitView cache)).2 ∧
    markedTowerRefinedFFForeignView (actual cache).2.ff=markedTowerRefinedFFForeignView cache.ff

/-- Cached M retains its exact orbit output, own free degrees and all FF
updates. All individual child pairs and return/free profiles remain present. -/
noncomputable def markedTowerRefinedFFMOrbitCached {K V : Type} (m j sig : Nat)
    (cache : MarkedTowerRefinedFFOrbitContext K V) :
    FiniteWeightedTable MarkedTowerRefinedMOrbitKey×MarkedTowerRefinedFFOrbitContext K V :=
  match markedTowerSourceMemoFind (m,j,sig) cache.dM with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedFFLevelSource m sig j true cache.ff
    let table := markedTowerRefinedOrbitAggregate markedTowerRefinedMOrbitKey run.1
    (table,{cache with ff := run.2,dM := (markedTowerSourceMemoStore (m,j,sig) table cache.dM)})

theorem marked_tower_refined_FF_ENTIRE_M_orbit_simulation
    {K V : Type} (m j sig : Nat) :
    MarkedTowerRefinedFFOrbitSimulates (K:=K) (V:=V) (markedTowerRefinedFFMOrbitCached m j sig)
      (markedTowerRefinedMOrbitCached m j sig) := by
  intro cache
  cases found : markedTowerSourceMemoFind (m,j,sig) cache.dM with
  | some table =>
    simp only [markedTowerRefinedFFMOrbitCached,markedTowerRefinedMOrbitCached,markedTowerRefinedFFOrbitView,found]
    exact ⟨trivial,trivial,trivial⟩
  | none =>
    have sim := marked_tower_refined_FF_ENTIRE_level_source_simulation m sig j true cache.ff
    simp only [markedTowerRefinedFFMOrbitCached,markedTowerRefinedMOrbitCached,markedTowerRefinedFFOrbitView,found]
    refine ⟨congrArg (markedTowerRefinedOrbitAggregate markedTowerRefinedMOrbitKey) sim.1,?_,sim.2.2⟩
    rw [sim.1,sim.2.1]

theorem marked_tower_refined_FF_ENTIRE_M_orbit_dictionary
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedFFOrbitContext K V)
    (valid : MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView cache)) :
    let run := markedTowerRefinedFFMOrbitCached m j sig cache
    MarkedTowerRefinedMOrbitTableCorrect (m,j,sig) run.1 ∧
      MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView run.2) ∧
      markedTowerRefinedFFForeignView run.2.ff=markedTowerRefinedFFForeignView cache.ff := by
  have sim := marked_tower_refined_FF_ENTIRE_M_orbit_simulation m j sig cache
  have counted := marked_tower_refined_M_orbit_cached_ENTIRE_dictionary m j sig (markedTowerRefinedFFOrbitView cache) valid
  exact ⟨sim.1.symm ▸ counted.1,sim.2.1.symm ▸ counted.2,sim.2.2⟩

/-- Cached R retains its exact orbit output, own free degrees and all FF
updates. The positive physical R adapter does not settle signed raw m=0 / level-size -1. -/
noncomputable def markedTowerRefinedFFROrbitCached {K V : Type} (m j sig : Nat)
    (cache : MarkedTowerRefinedFFOrbitContext K V) :
    FiniteWeightedTable MarkedTowerRefinedROrbitKey×MarkedTowerRefinedFFOrbitContext K V :=
  match markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedFFLevelSource (m-1) sig j false cache.ff
    let table := markedTowerRefinedOrbitAggregate markedTowerRefinedROrbitKey run.1
    (table,{cache with ff := run.2,dR := (markedTowerSourceMemoStore (m,j,sig) table cache.dR)})

theorem marked_tower_refined_FF_ENTIRE_R_orbit_simulation
    {K V : Type} (m j sig : Nat) :
    MarkedTowerRefinedFFOrbitSimulates (K:=K) (V:=V) (markedTowerRefinedFFROrbitCached m j sig)
      (markedTowerRefinedROrbitCached m j sig) := by
  intro cache
  cases found : markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table =>
    simp only [markedTowerRefinedFFROrbitCached,markedTowerRefinedROrbitCached,markedTowerRefinedFFOrbitView,found]
    exact ⟨trivial,trivial,trivial⟩
  | none =>
    have sim := marked_tower_refined_FF_ENTIRE_level_source_simulation (m-1) sig j false cache.ff
    simp only [markedTowerRefinedFFROrbitCached,markedTowerRefinedROrbitCached,markedTowerRefinedFFOrbitView,found]
    refine ⟨congrArg (markedTowerRefinedOrbitAggregate markedTowerRefinedROrbitKey) sim.1,?_,sim.2.2⟩
    rw [sim.1,sim.2.1]

theorem marked_tower_refined_FF_ENTIRE_R_orbit_dictionary
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedFFOrbitContext K V)
    (valid : MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView cache)) :
    let run := markedTowerRefinedFFROrbitCached m j sig cache
    MarkedTowerRefinedROrbitTableCorrect (m,j,sig) run.1 ∧
      MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView run.2) ∧
      markedTowerRefinedFFForeignView run.2.ff=markedTowerRefinedFFForeignView cache.ff := by
  have sim := marked_tower_refined_FF_ENTIRE_R_orbit_simulation m j sig cache
  have counted := marked_tower_refined_R_orbit_cached_ENTIRE_dictionary m j sig (markedTowerRefinedFFOrbitView cache) valid
  exact ⟨sim.1.symm ▸ counted.1,sim.2.1.symm ▸ counted.2,sim.2.2⟩

/-- The actual M orbit consumer counts ALL original physical graphs with their
full return, free-degree and child-target data, preserving every FF namespace. -/
theorem marked_tower_refined_FF_ENTIRE_M_orbit_original_physical_consumer
    {C K V : Type} {header returned : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec header marks children (some returned)) (cache : MarkedTowerRefinedFFOrbitContext K V)
    (valid : MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView cache))
    (observe : MarkedTowerRefinedMOrbitKey → Int) :
    let run := markedTowerRefinedFFMOrbitCached (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) (some returned)).elements.map
        (fun graph => observe (markedTowerOriginalRefinedMOrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView run.2) ∧
      markedTowerRefinedFFForeignView run.2.ff=markedTowerRefinedFFForeignView cache.ff := by
  have sim := marked_tower_refined_FF_ENTIRE_M_orbit_simulation (vertices.elements.length-1)
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache
  have counted := marked_tower_refined_M_orbit_cached_ENTIRE_physical_consumer vertices colors (markedTowerRefinedFFOrbitView cache) valid observe
  exact ⟨(congrArg (fun table => weightedTableObservation table observe) sim.1).trans counted.1,
    sim.2.1.symm ▸ counted.2,sim.2.2⟩

/-- Actual positive-root R output retains every original physical graph,
own free word and complete target multiset under direct FF/native execution. -/
theorem marked_tower_refined_FF_ENTIRE_R_orbit_original_physical_consumer
    {C K V : Type} {header : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec header marks children none) (cache : MarkedTowerRefinedFFOrbitContext K V)
    (valid : MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView cache))
    (observe : MarkedTowerRefinedROrbitKey → Int) :
    let run := markedTowerRefinedFFROrbitCached vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) none).elements.map
        (fun graph => observe (markedTowerOriginalRefinedROrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView run.2) ∧
      markedTowerRefinedFFForeignView run.2.ff=markedTowerRefinedFFForeignView cache.ff := by
  have sim := marked_tower_refined_FF_ENTIRE_R_orbit_simulation vertices.elements.length
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache
  have counted := marked_tower_refined_R_orbit_cached_ENTIRE_physical_consumer vertices colors (markedTowerRefinedFFOrbitView cache) valid observe
  exact ⟨(congrArg (fun table => weightedTableObservation table observe) sim.1).trans counted.1,
    sim.2.1.symm ▸ counted.2,sim.2.2⟩

def markedTowerRefinedFFOrbitColdContext (K V : Type) : MarkedTowerRefinedFFOrbitContext K V :=
  ⟨markedTowerRefinedFFColdContext K V,[],[]⟩

theorem marked_tower_refined_FF_ENTIRE_orbit_cold_models (K V : Type) :
    MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView (markedTowerRefinedFFOrbitColdContext K V)) :=
  marked_tower_refined_orbit_ENTIRE_cold_models

end ReducibleFlow.Formal


/-! FR586: entire original root/returned/public census through one direct actual FF/TT execution state. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Both ACTUAL heterogeneous dictionaries coexist. FF and TT foreign keys,
payloads, helper LRUs, proper-mark populations and refinement flags stay independent. -/
structure MarkedTowerRefinedFullContext (F G K V : Type) where
  orbits : MarkedTowerRefinedFFOrbitContext F G
  lift : MarkedTowerRefinedLiftCache
  options : List (MarkedTowerRefinedChildOptionsCacheKey×FiniteWeightedTable MarkedTowerRefinedSourceSignature)
  children : List (MarkedTowerRefinedChildrenCacheKey×FiniteWeightedTable MarkedTowerRefinedSourceSignature)
  tt : List (MarkedTowerRefinedDegreeTTEntry K V)

def markedTowerRefinedFullView {F G K V : Type} (cache : MarkedTowerRefinedFullContext F G K V) :
    MarkedTowerRefinedDegreeContext K V :=
  ⟨markedTowerRefinedFFOrbitView cache.orbits,cache.lift,cache.options,cache.children,cache.tt⟩

def MarkedTowerRefinedFullModels {F G K V : Type} (cache : MarkedTowerRefinedFullContext F G K V) : Prop :=
  MarkedTowerRefinedDegreeContextModels (markedTowerRefinedFullView cache)

def MarkedTowerRefinedFullSimulates {F G K V A : Type}
    (actual : MarkedTowerRefinedFullContext F G K V → A×MarkedTowerRefinedFullContext F G K V)
    (reference : MarkedTowerRefinedDegreeContext K V → A×MarkedTowerRefinedDegreeContext K V) : Prop :=
  ∀ cache,(actual cache).1=(reference (markedTowerRefinedFullView cache)).1 ∧
    markedTowerRefinedFullView (actual cache).2=(reference (markedTowerRefinedFullView cache)).2 ∧
    markedTowerRefinedFFForeignView (actual cache).2.orbits.ff=markedTowerRefinedFFForeignView cache.orbits.ff

abbrev MarkedTowerRefinedFullWQuery (F G K V : Type) := Nat → Nat → Bool → Nat →
  MarkedTowerRefinedFullContext F G K V → FiniteWeightedTable MarkedTowerRefinedSourceSignature×MarkedTowerRefinedFullContext F G K V

noncomputable def markedTowerRefinedFullStoreW {F G K V : Type} (key : MarkedTowerWCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature) (cache : MarkedTowerRefinedFullContext F G K V) :=
  {cache with tt := (markedTowerNamespaceStore markedTowerRefinedDegreeWSelect
    (fun entry => .wd entry.1 entry.2) key table cache.tt)}

/-- Orbit calls retain the ENTIRE actual FF state in the actual TT caller. -/
noncomputable def markedTowerRefinedFullMQuery {F G K V : Type} (m j sigma : Nat)
    (cache : MarkedTowerRefinedFullContext F G K V) :=
  let run := markedTowerRefinedFFMOrbitCached m j sigma cache.orbits
  (run.1,{cache with orbits := run.2})

noncomputable def markedTowerRefinedFullRQuery {F G K V : Type} (m j sigma : Nat)
    (cache : MarkedTowerRefinedFullContext F G K V) :=
  let run := markedTowerRefinedFFROrbitCached m j sigma cache.orbits
  (run.1,{cache with orbits := run.2})

noncomputable def markedTowerRefinedDegreeMQuery {K V : Type} (m j sigma : Nat)
    (cache : MarkedTowerRefinedDegreeContext K V) :=
  let run := markedTowerRefinedMOrbitCached m j sigma cache.orbits
  (run.1,{cache with orbits := run.2})

noncomputable def markedTowerRefinedDegreeRQuery {K V : Type} (m j sigma : Nat)
    (cache : MarkedTowerRefinedDegreeContext K V) :=
  let run := markedTowerRefinedROrbitCached m j sigma cache.orbits
  (run.1,{cache with orbits := run.2})


noncomputable def markedTowerRefinedFullChildOptionAt {F G K V : Type} (targets depth : Nat) (flag : Bool)
    (entry : MarkedTowerRefinedSourceSignature × Int) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedFullContext F G K V) :=
  let signature := entry.1
  let hp := signature.1.take depth
  let op := signature.2.1.take depth
  let ac := hp.sum+(op.map List.length).sum
  if decide (0<ac)=flag then
    let run := markedTowerRefinedLiftCached targets op
      (signature.1.getD depth 0) hp.sum (signature.2.1.getD depth []) cache.lift
    (weightedTableScale entry.2 (weightedTablePushforward
      (fun lifted => (hp,lifted.1,sortedMassList (signature.2.2++lifted.2)))
      (weightedTableRemoveZeros run.1)),{cache with lift := run.2})
  else ([],cache)

noncomputable def markedTowerRefinedFullChildOptions {F G K V : Type}
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (row : MarkedTowerNumericChildRow)
    (depth : Nat) (input : Nat×Bool) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedFullContext F G K V) :=
  let key := (row,depth,input)
  match markedTowerSourceMemoFind key cache.options with
  | some table => (table,cache)
  | none =>
    let sub := query row.1 row.2.1 row.2.2 (depth+1) cache
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedFullChildOptionAt input.1 depth input.2) sub.1 sub.2
    let table := weightedTableCoalesce run.1
    (table,{run.2 with options := markedTowerSourceMemoStore key table run.2.options})

noncomputable def markedTowerRefinedFullRow {F G K V : Type}
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow)
    (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedFullContext F G K V) :=
  if state.2.2.1<row.1-row.2.1 then ([],cache) else
    let run := markedTowerRefinedFullChildOptions query row depth input cache
    let labels := markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row
    (if labels=0 then [] else weightedTableScale (labels : Int)
      (weightedTablePushforward (markedTowerRefinedChildrenAdvance depth row state) run.1),run.2)

noncomputable def markedTowerRefinedFullTransition {F G K V : Type}
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) : (MarkedTowerRefinedFullContext F G K V) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedFullContext F G K V) :=
  markedTowerLevelStateFlatMap (fun size =>
    markedTowerLevelStateFlatMap (fun marks =>
      markedTowerLevelStateFlatMap (fun em => markedTowerRefinedFullRow query depth input state (size,marks,em))
        boolListing.elements) (List.range' 1 (min state.2.1 size))) (List.range' 2 (state.1-1))

noncomputable def markedTowerRefinedFullStatesStep {F G K V : Type}
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedFullContext F G K V) :=
  let run := markedTowerLevelStateFlatMap (fun entry current =>
    let next := markedTowerRefinedFullTransition query depth input entry.1 current
    (weightedTableScale entry.2 next.1,next.2)) states cache
  (weightedTableCoalesce run.1,run.2)

noncomputable def markedTowerRefinedFullChildrenDP {F G K V : Type}
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (depth : Nat) : List (Nat×Bool) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState → (MarkedTowerRefinedFullContext F G K V) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedFullContext F G K V)
  | [],states,cache => (states,cache)
  | input::inputs,states,cache =>
    let run := markedTowerRefinedFullStatesStep query depth input states cache
    markedTowerRefinedFullChildrenDP query depth inputs run.1 run.2

noncomputable def markedTowerRefinedFullChildren {F G K V : Type}
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (depth : Nat) (inputs : List (Nat×Bool))
    (size proper free : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedFullContext F G K V) :=
  let key := (size,proper,inputs.length,depth,free,inputs)
  match markedTowerSourceMemoFind key cache.children with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedFullChildrenDP query depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] cache
    let table := markedTowerRefinedChildrenFinal run.1
    (table,{run.2 with children := markedTowerSourceMemoStore key table run.2.children})

noncomputable def markedTowerRefinedFullMItem {F G K V : Type}
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (depth size proper free : Nat) (factor : Int)
    (entry : MarkedTowerRefinedMOrbitKey × Int) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedFullContext F G K V) :=
  let run := markedTowerRefinedFullChildren query depth entry.1.2.1 size proper free cache
  (weightedTableScale entry.2 (weightedTableScale factor
    (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
      (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own) run.1))),run.2)

noncomputable def markedTowerRefinedFullWTmp {F G K V : Type}
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedFullContext F G K V) :=
  if MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j then ([],cache) else
    let called := markedTowerRefinedFullMQuery (sing+sigma+j+1) j sigma cache
    let current := called.2
    let factor := markedTowerNumericWParentLabelFactor size marks em sigma sing
    if factor=0 then ([],current) else
      let run := markedTowerLevelStateFlatMap
        (markedTowerRefinedFullMItem query depth (size-1-sigma-sing)
          (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))) (factor : Int)) called.1 current
      (weightedTableCoalesce run.1,run.2)

noncomputable def markedTowerRefinedFullWDividedGroup {F G K V : Type}
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedFullContext F G K V) :=
  let run := markedTowerRefinedFullWTmp query size marks em sigma sing j depth cache
  (run.1.map (fun entry => (entry.1,entry.2/(Factorial j : Int))),run.2)

noncomputable def markedTowerRefinedFullWOut {F G K V : Type}
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (depth : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedFullContext F G K V) :=
  if marks≤size then
    if bitValue em≤marks then
      let run := markedTowerLevelStateFlatMap (fun sigma =>
        markedTowerLevelStateFlatMap (fun j =>
          markedTowerLevelStateFlatMap (fun sing =>
            markedTowerRefinedFullWDividedGroup query size marks em sigma sing j depth)
            (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1)) cache
      (weightedTableCoalesce run.1,run.2)
    else ([],cache)
  else ([],cache)

noncomputable def markedTowerRefinedFullWFuel {F G K V : Type} : Nat → (MarkedTowerRefinedFullWQuery F G K V)
  | 0,size,marks,em,depth,cache =>
    ((markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt).getD [],cache)
  | fuel+1,size,marks,em,depth,cache =>
    match markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table => (table,cache)
    | none =>
      let run := markedTowerRefinedFullWOut (markedTowerRefinedFullWFuel fuel) size marks em depth cache
      (run.1,markedTowerRefinedFullStoreW (size,marks,em,depth) run.1 run.2)

noncomputable def markedTowerRefinedFullW {F G K V : Type} : (MarkedTowerRefinedFullWQuery F G K V) :=
  fun size marks em depth => markedTowerRefinedFullWFuel (size+1) size marks em depth

noncomputable def markedTowerRefinedFullRItem {F G K V : Type} (size proper free : Nat) (factor : Int)
    (entry : MarkedTowerRefinedROrbitKey × Int) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedFullContext F G K V) :=
  let run := markedTowerRefinedFullChildren markedTowerRefinedFullW 0
    (entry.1.1.map (fun target => (target,false))) size proper free cache
  (weightedTableScale entry.2 (weightedTableScale factor
    (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2) run.1)),run.2)

noncomputable def markedTowerRefinedFullRChildrenNumerator {F G K V : Type}
    (m J sigma size proper free : Nat) (factor : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedFullContext F G K V) :=
  let called := markedTowerRefinedFullRQuery m J sigma cache
  let current := called.2
  if factor=0 then ([],current) else
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedFullRItem size proper free (factor : Int)) called.1 current
    (weightedTableCoalesce run.1,run.2)

noncomputable def markedTowerRootSourceFullGroupNumerator {F G K V : Type}
    (plain proper sigma j sing : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedFullContext F G K V) :=
  if proper-sigma<j then ([],cache) else
    if plain+proper-sigma-sing<2*j then ([],cache) else
      markedTowerRefinedFullRChildrenNumerator (1+sigma+sing+j) j sigma
        (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache

noncomputable def markedTowerRootSourceFullDividedGroup {F G K V : Type}
    (plain proper sigma j sing : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedFullContext F G K V) :=
  let run := markedTowerRootSourceFullGroupNumerator plain proper sigma j sing cache
  ((weightedTableCoalesce run.1).map (fun entry => (entry.1,entry.2/(Factorial j : Int))),run.2)

noncomputable def markedTowerRootSourceFullFlat {F G K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedFullContext F G K V) :=
  let run := markedTowerRefinedFullRQuery (plain+proper+1) 0 proper cache
  (weightedTablePushforward Prod.snd run.1,run.2)

noncomputable def markedTowerRootSourceFullPositive {F G K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedFullContext F G K V) :=
  markedTowerLevelStateFlatMap (fun row : Nat×Nat×Nat =>
    markedTowerRootSourceFullDividedGroup plain proper row.1 row.2.1 row.2.2)
    (markedTowerRootSourceGroups plain proper) cache

noncomputable def markedTowerRootSourceFullMiss {F G K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedFullContext F G K V) :=
  let flat := markedTowerRootSourceFullFlat plain proper cache
  let nonflat := markedTowerRootSourceFullPositive plain proper flat.2
  (weightedTableCompact (flat.1++nonflat.1),nonflat.2)

theorem marked_tower_refined_full_ENTIRE_flatMap_simulation
    {F G K V I A : Type}
    (actual : I → MarkedTowerRefinedFullContext F G K V → List A×MarkedTowerRefinedFullContext F G K V)
    (reference : I → MarkedTowerRefinedDegreeContext K V → List A×MarkedTowerRefinedDegreeContext K V)
    (correct : ∀ i,MarkedTowerRefinedFullSimulates (actual i) (reference i)) (indices : List I) :
    MarkedTowerRefinedFullSimulates (markedTowerLevelStateFlatMap actual indices)
      (markedTowerLevelStateFlatMap reference indices) := by
  intro cache
  induction indices generalizing cache with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i rest ih =>
    have first := correct i cache
    have later := ih (actual i cache).2
    refine ⟨?_,?_,later.2.2.trans first.2.2⟩
    · change (actual i cache).1++(markedTowerLevelStateFlatMap actual rest (actual i cache).2).1=_
      rw [first.1,later.1,first.2.1]
      rfl
    · change markedTowerRefinedFullView (markedTowerLevelStateFlatMap actual rest (actual i cache).2).2=_
      rw [later.2.1,first.2.1]
      rfl

theorem marked_tower_refined_full_ENTIRE_bind_simulation
    {F G K V A B : Type}
    (actual : MarkedTowerRefinedFullContext F G K V → A×MarkedTowerRefinedFullContext F G K V)
    (reference : MarkedTowerRefinedDegreeContext K V → A×MarkedTowerRefinedDegreeContext K V)
    (next : A → MarkedTowerRefinedFullContext F G K V → B×MarkedTowerRefinedFullContext F G K V)
    (referenceNext : A → MarkedTowerRefinedDegreeContext K V → B×MarkedTowerRefinedDegreeContext K V)
    (firstCorrect : MarkedTowerRefinedFullSimulates actual reference)
    (nextCorrect : ∀ value,MarkedTowerRefinedFullSimulates (next value) (referenceNext value)) :
    MarkedTowerRefinedFullSimulates
      (fun cache => let first := actual cache; next first.1 first.2)
      (fun cache => let first := reference cache; referenceNext first.1 first.2) := by
  intro cache
  have first := firstCorrect cache
  have later := nextCorrect (actual cache).1 (actual cache).2
  refine ⟨?_,?_,later.2.2.trans first.2.2⟩
  · simpa only [first.1,first.2.1] using later.1
  · simpa only [first.1,first.2.1] using later.2.1

theorem marked_tower_refined_full_ENTIRE_map_simulation
    {F G K V A B : Type}
    (actual : MarkedTowerRefinedFullContext F G K V → A×MarkedTowerRefinedFullContext F G K V)
    (reference : MarkedTowerRefinedDegreeContext K V → A×MarkedTowerRefinedDegreeContext K V)
    (mapping : A → B) (correct : MarkedTowerRefinedFullSimulates actual reference) :
    MarkedTowerRefinedFullSimulates (fun cache => let run := actual cache; (mapping run.1,run.2))
      (fun cache => let run := reference cache; (mapping run.1,run.2)) :=
  marked_tower_refined_full_ENTIRE_bind_simulation actual reference
    (fun value cache => (mapping value,cache)) (fun value cache => (mapping value,cache)) correct
    (by intro value cache; exact ⟨rfl,rfl,rfl⟩)


theorem marked_tower_refined_full_ENTIRE_child_option_simulation
    {F G K V : Type} (targets depth : Nat) (flag : Bool) (entry : MarkedTowerRefinedSourceSignature×Int) :
    MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      (markedTowerRefinedFullChildOptionAt targets depth flag entry)
      (markedTowerRefinedSharedChildOptionAt targets depth flag entry) := by
  intro cache
  unfold markedTowerRefinedFullChildOptionAt markedTowerRefinedSharedChildOptionAt
  dsimp only [markedTowerRefinedFullView]
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem marked_tower_refined_full_ENTIRE_child_options_simulation
    {F G K V : Type} (actual : MarkedTowerRefinedFullWQuery F G K V) (reference : MarkedTowerRefinedSharedWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerRefinedFullSimulates
      (actual size marks em depth) (reference size marks em depth))
    (row : MarkedTowerNumericChildRow) (depth : Nat) (input : Nat×Bool) :
    MarkedTowerRefinedFullSimulates (markedTowerRefinedFullChildOptions actual row depth input)
      (markedTowerRefinedSharedChildOptions reference row depth input) := by
  have miss := marked_tower_refined_full_ENTIRE_bind_simulation
    (actual row.1 row.2.1 row.2.2 (depth+1)) (reference row.1 row.2.1 row.2.2 (depth+1))
    (fun sub cache =>
      let run := markedTowerLevelStateFlatMap (markedTowerRefinedFullChildOptionAt input.1 depth input.2) sub cache
      let table := weightedTableCoalesce run.1
      (table,{run.2 with options := markedTowerSourceMemoStore (row,depth,input) table run.2.options}))
    (fun sub cache =>
      let run := markedTowerLevelStateFlatMap (markedTowerRefinedSharedChildOptionAt input.1 depth input.2) sub cache
      let table := weightedTableCoalesce run.1
      (table,{run.2 with options := markedTowerSourceMemoStore (row,depth,input) table run.2.options}))
    (callback _ _ _ _)
    (fun sub => marked_tower_refined_full_ENTIRE_bind_simulation _ _
      (fun rows cache => let table := weightedTableCoalesce rows
        (table,{cache with options := markedTowerSourceMemoStore (row,depth,input) table cache.options}))
      (fun rows cache => let table := weightedTableCoalesce rows
        (table,{cache with options := markedTowerSourceMemoStore (row,depth,input) table cache.options}))
      (marked_tower_refined_full_ENTIRE_flatMap_simulation _ _
        (fun entry => marked_tower_refined_full_ENTIRE_child_option_simulation input.1 depth input.2 entry) sub)
      (by intro rows cache; exact ⟨rfl,rfl,rfl⟩))
  intro cache
  unfold markedTowerRefinedFullChildOptions markedTowerRefinedSharedChildOptions
  change (match markedTowerSourceMemoFind (row,depth,input) cache.options with
      | some table => (table,cache) | none => _).1=_ ∧ _
  cases found : markedTowerSourceMemoFind (row,depth,input) cache.options with
  | some table => simp [markedTowerRefinedFullView,found]
  | none => simpa only [markedTowerRefinedFullView,found] using miss cache

theorem marked_tower_refined_full_ENTIRE_row_simulation
    {F G K V : Type} (actual : MarkedTowerRefinedFullWQuery F G K V) (reference : MarkedTowerRefinedSharedWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerRefinedFullSimulates
      (actual size marks em depth) (reference size marks em depth))
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow) :
    MarkedTowerRefinedFullSimulates (markedTowerRefinedFullRow actual depth input state row)
      (markedTowerRefinedSharedRow reference depth input state row) := by
  have accepted := marked_tower_refined_full_ENTIRE_bind_simulation _ _
    (fun table cache => (if markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row=0 then [] else
      weightedTableScale (markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row : Int)
        (weightedTablePushforward (markedTowerRefinedChildrenAdvance depth row state) table),cache))
    (fun table cache => (if markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row=0 then [] else
      weightedTableScale (markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row : Int)
        (weightedTablePushforward (markedTowerRefinedChildrenAdvance depth row state) table),cache))
    (marked_tower_refined_full_ENTIRE_child_options_simulation actual reference callback row depth input)
    (by intro table cache; exact ⟨rfl,rfl,rfl⟩)
  intro cache
  unfold markedTowerRefinedFullRow markedTowerRefinedSharedRow
  split
  · exact ⟨rfl,rfl,rfl⟩
  · exact accepted cache

theorem marked_tower_refined_full_ENTIRE_transition_simulation
    {F G K V : Type} (actual : MarkedTowerRefinedFullWQuery F G K V) (reference : MarkedTowerRefinedSharedWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerRefinedFullSimulates
      (actual size marks em depth) (reference size marks em depth))
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState) :
    MarkedTowerRefinedFullSimulates (markedTowerRefinedFullTransition actual depth input state)
      (markedTowerRefinedSharedTransition reference depth input state) := by
  unfold markedTowerRefinedFullTransition markedTowerRefinedSharedTransition
  apply marked_tower_refined_full_ENTIRE_flatMap_simulation
  intro size
  apply marked_tower_refined_full_ENTIRE_flatMap_simulation
  intro marks
  apply marked_tower_refined_full_ENTIRE_flatMap_simulation
  intro em
  exact marked_tower_refined_full_ENTIRE_row_simulation actual reference callback depth input state (size,marks,em)

theorem marked_tower_refined_full_ENTIRE_states_step_simulation
    {F G K V : Type} (actual : MarkedTowerRefinedFullWQuery F G K V) (reference : MarkedTowerRefinedSharedWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerRefinedFullSimulates
      (actual size marks em depth) (reference size marks em depth))
    (depth : Nat) (input : Nat×Bool) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState) :
    MarkedTowerRefinedFullSimulates (markedTowerRefinedFullStatesStep actual depth input states)
      (markedTowerRefinedSharedStatesStep reference depth input states) := by
  unfold markedTowerRefinedFullStatesStep markedTowerRefinedSharedStatesStep
  apply marked_tower_refined_full_ENTIRE_bind_simulation _ _
    (fun rows cache => (weightedTableCoalesce rows,cache))
    (fun rows cache => (weightedTableCoalesce rows,cache))
  · apply marked_tower_refined_full_ENTIRE_flatMap_simulation
    intro entry
    exact marked_tower_refined_full_ENTIRE_bind_simulation _ _
      (fun rows cache => (weightedTableScale entry.2 rows,cache))
      (fun rows cache => (weightedTableScale entry.2 rows,cache))
      (marked_tower_refined_full_ENTIRE_transition_simulation actual reference callback depth input entry.1)
      (by intro rows cache; exact ⟨rfl,rfl,rfl⟩)
  · intro rows cache; exact ⟨rfl,rfl,rfl⟩

theorem marked_tower_refined_full_ENTIRE_children_DP_simulation
    {F G K V : Type} (actual : MarkedTowerRefinedFullWQuery F G K V) (reference : MarkedTowerRefinedSharedWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerRefinedFullSimulates
      (actual size marks em depth) (reference size marks em depth))
    (depth : Nat) (inputs : List (Nat×Bool)) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState) :
    MarkedTowerRefinedFullSimulates (markedTowerRefinedFullChildrenDP actual depth inputs states)
      (markedTowerRefinedSharedChildrenDP reference depth inputs states) := by
  induction inputs generalizing states with
  | nil => intro cache; exact ⟨rfl,rfl,rfl⟩
  | cons input inputs ih =>
    exact marked_tower_refined_full_ENTIRE_bind_simulation _ _ _ _
      (marked_tower_refined_full_ENTIRE_states_step_simulation actual reference callback depth input states)
      (fun next => ih next)

theorem marked_tower_refined_full_ENTIRE_children_simulation
    {F G K V : Type} (actual : MarkedTowerRefinedFullWQuery F G K V) (reference : MarkedTowerRefinedSharedWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerRefinedFullSimulates
      (actual size marks em depth) (reference size marks em depth))
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat) :
    MarkedTowerRefinedFullSimulates (markedTowerRefinedFullChildren actual depth inputs size proper free)
      (markedTowerRefinedSharedChildren reference depth inputs size proper free) := by
  have miss := marked_tower_refined_full_ENTIRE_bind_simulation _ _
    (fun rows cache => let table := markedTowerRefinedChildrenFinal rows
      (table,{cache with children := markedTowerSourceMemoStore (size,proper,inputs.length,depth,free,inputs) table cache.children}))
    (fun rows cache => let table := markedTowerRefinedChildrenFinal rows
      (table,{cache with children := markedTowerSourceMemoStore (size,proper,inputs.length,depth,free,inputs) table cache.children}))
    (marked_tower_refined_full_ENTIRE_children_DP_simulation actual reference callback depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)])
    (by intro rows cache; exact ⟨rfl,rfl,rfl⟩)
  intro cache
  unfold markedTowerRefinedFullChildren markedTowerRefinedSharedChildren
  cases found : markedTowerSourceMemoFind (size,proper,inputs.length,depth,free,inputs) cache.children with
  | some table => simp [markedTowerRefinedFullView,found]
  | none => simpa only [markedTowerRefinedFullView,found] using miss cache

theorem marked_tower_refined_full_ENTIRE_M_item_simulation
    {F G K V : Type} (actual : MarkedTowerRefinedFullWQuery F G K V) (reference : MarkedTowerRefinedSharedWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerRefinedFullSimulates
      (actual size marks em depth) (reference size marks em depth))
    (depth size proper free : Nat) (factor : Int) (entry : MarkedTowerRefinedMOrbitKey×Int) :
    MarkedTowerRefinedFullSimulates (markedTowerRefinedFullMItem actual depth size proper free factor entry)
      (markedTowerRefinedSharedMItem reference depth size proper free factor entry) := by
  unfold markedTowerRefinedFullMItem markedTowerRefinedSharedMItem
  exact marked_tower_refined_full_ENTIRE_map_simulation _ _
    (fun table => weightedTableScale entry.2 (weightedTableScale factor
      (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
        (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own) table))))
    (marked_tower_refined_full_ENTIRE_children_simulation actual reference callback depth entry.1.2.1 size proper free)


/-- The actual M FF call is retained inside the entire active TT caller. -/
theorem marked_tower_refined_full_ENTIRE_M_query_simulation
    {F G K V : Type} (m j sigma : Nat) :
    MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      (markedTowerRefinedFullMQuery m j sigma) (markedTowerRefinedDegreeMQuery m j sigma) := by
  intro cache
  have sim := marked_tower_refined_FF_ENTIRE_M_orbit_simulation m j sigma cache.orbits
  unfold markedTowerRefinedFullMQuery markedTowerRefinedDegreeMQuery
  refine ⟨sim.1,?_,sim.2.2⟩
  dsimp only [markedTowerRefinedFullView]
  rw [sim.2.1]

/-- The actual R FF call is retained inside the entire active TT caller. -/
theorem marked_tower_refined_full_ENTIRE_R_query_simulation
    {F G K V : Type} (m j sigma : Nat) :
    MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      (markedTowerRefinedFullRQuery m j sigma) (markedTowerRefinedDegreeRQuery m j sigma) := by
  intro cache
  have sim := marked_tower_refined_FF_ENTIRE_R_orbit_simulation m j sigma cache.orbits
  unfold markedTowerRefinedFullRQuery markedTowerRefinedDegreeRQuery
  refine ⟨sim.1,?_,sim.2.2⟩
  dsimp only [markedTowerRefinedFullView]
  rw [sim.2.1]

/-- The actual FF M query and complete child convolution retain the full two-
dictionary state, including calls before the source's label-factor zero skip. -/
theorem marked_tower_refined_full_ENTIRE_W_tmp_simulation
    {F G K V : Type} (actual : MarkedTowerRefinedFullWQuery F G K V) (reference : MarkedTowerRefinedSharedWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerRefinedFullSimulates
      (actual size marks em depth) (reference size marks em depth))
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerRefinedFullSimulates (markedTowerRefinedFullWTmp actual size marks em sigma sing j depth)
      (markedTowerRefinedSharedWTmp reference size marks em sigma sing j depth) := by
  have accepted := marked_tower_refined_full_ENTIRE_bind_simulation (F:=F) (G:=G) (K:=K) (V:=V)
    (markedTowerRefinedFullMQuery (sing+sigma+j+1) j sigma)
    (markedTowerRefinedDegreeMQuery (sing+sigma+j+1) j sigma)
    (fun table cache =>
      if markedTowerNumericWParentLabelFactor size marks em sigma sing=0 then ([],cache) else
        let run := markedTowerLevelStateFlatMap
          (markedTowerRefinedFullMItem actual depth (size-1-sigma-sing) (marks-bitValue em-sigma)
            (size-marks-(sing+bitValue (!em))) (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)) table cache
        (weightedTableCoalesce run.1,run.2))
    (fun table cache =>
      if markedTowerNumericWParentLabelFactor size marks em sigma sing=0 then ([],cache) else
        let run := markedTowerLevelStateFlatMap
          (markedTowerRefinedSharedMItem reference depth (size-1-sigma-sing) (marks-bitValue em-sigma)
            (size-marks-(sing+bitValue (!em))) (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)) table cache
        (weightedTableCoalesce run.1,run.2))
    (marked_tower_refined_full_ENTIRE_M_query_simulation _ _ _)
    (by
      intro table
      by_cases zero : markedTowerNumericWParentLabelFactor size marks em sigma sing=0
      · intro cache; simp only [ite_eq_left zero]; exact ⟨trivial,trivial,trivial⟩
      · simpa only [ite_eq_right zero] using
          marked_tower_refined_full_ENTIRE_map_simulation _ _ weightedTableCoalesce
            (marked_tower_refined_full_ENTIRE_flatMap_simulation _ _
              (fun entry => marked_tower_refined_full_ENTIRE_M_item_simulation actual reference callback depth
                (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
                (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int) entry) table))
  intro cache
  unfold markedTowerRefinedFullWTmp markedTowerRefinedSharedWTmp
  split
  · exact ⟨rfl,rfl,rfl⟩
  · exact accepted cache


theorem marked_tower_refined_full_ENTIRE_W_group_simulation
    {F G K V : Type} (actual : MarkedTowerRefinedFullWQuery F G K V) (reference : MarkedTowerRefinedSharedWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerRefinedFullSimulates
      (actual size marks em depth) (reference size marks em depth))
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerRefinedFullSimulates (markedTowerRefinedFullWDividedGroup actual size marks em sigma sing j depth)
      (markedTowerRefinedSharedWDividedGroup reference size marks em sigma sing j depth) := by
  unfold markedTowerRefinedFullWDividedGroup markedTowerRefinedSharedWDividedGroup
  exact marked_tower_refined_full_ENTIRE_map_simulation _ _
    (fun rows => rows.map (fun entry => (entry.1,entry.2/(Factorial j : Int))))
    (marked_tower_refined_full_ENTIRE_W_tmp_simulation actual reference callback size marks em sigma sing j depth)

theorem marked_tower_refined_full_ENTIRE_W_out_simulation
    {F G K V : Type} (actual : MarkedTowerRefinedFullWQuery F G K V) (reference : MarkedTowerRefinedSharedWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerRefinedFullSimulates
      (actual size marks em depth) (reference size marks em depth))
    (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerRefinedFullSimulates (markedTowerRefinedFullWOut actual size marks em depth)
      (markedTowerRefinedSharedWOut reference size marks em depth) := by
  have loop := marked_tower_refined_full_ENTIRE_flatMap_simulation _ _
    (fun sigma => marked_tower_refined_full_ENTIRE_flatMap_simulation _ _
      (fun j => marked_tower_refined_full_ENTIRE_flatMap_simulation _ _
        (fun sing => marked_tower_refined_full_ENTIRE_W_group_simulation actual reference callback size marks em sigma sing j depth)
        (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1))
  have accepted := marked_tower_refined_full_ENTIRE_bind_simulation _ _
    (fun rows cache => (weightedTableCoalesce rows,cache))
    (fun rows cache => (weightedTableCoalesce rows,cache)) loop
    (by intro rows cache; exact ⟨rfl,rfl,rfl⟩)
  intro cache
  unfold markedTowerRefinedFullWOut markedTowerRefinedSharedWOut
  split
  · split
    · exact accepted cache
    · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩

/-- Exact full-state fuel recursion executes BOTH real dictionaries. Every
nested FF update and every TT Wd store survives; no oracle/cache-model/grammar
or fuel-adequacy premise is used by this operation simulation. -/
theorem marked_tower_refined_full_ENTIRE_W_fuel_simulation
    {F G K V : Type} (fuel size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      (markedTowerRefinedFullWFuel fuel size marks em depth)
      (markedTowerRefinedSharedWFuel fuel size marks em depth) := by
  induction fuel generalizing size marks em depth with
  | zero => intro cache; exact ⟨rfl,rfl,rfl⟩
  | succ fuel ih =>
    have miss := marked_tower_refined_full_ENTIRE_bind_simulation _ _
      (fun table cache => (table,markedTowerRefinedFullStoreW (size,marks,em,depth) table cache))
      (fun table cache => (table,markedTowerRefinedDegreeStoreW (size,marks,em,depth) table cache))
      (marked_tower_refined_full_ENTIRE_W_out_simulation _ _ (fun a b c d => ih a b c d) size marks em depth)
      (by intro table cache; exact ⟨rfl,rfl,rfl⟩)
    intro cache
    unfold markedTowerRefinedFullWFuel markedTowerRefinedSharedWFuel
    cases found : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table => simp [markedTowerRefinedFullView,found]
    | none => simpa only [markedTowerRefinedFullView,found] using miss cache

/-- Whole W execution retains direct TT and complete actual FF state. -/
theorem marked_tower_refined_full_ENTIRE_W_simulation
    {F G K V : Type} (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      (markedTowerRefinedFullW size marks em depth) (markedTowerRefinedSharedW size marks em depth) :=
  marked_tower_refined_full_ENTIRE_W_fuel_simulation (size+1) size marks em depth


theorem marked_tower_refined_full_ENTIRE_R_item_simulation
    {F G K V : Type} (size proper free : Nat) (factor : Int) (entry : MarkedTowerRefinedROrbitKey×Int) :
    MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      (markedTowerRefinedFullRItem size proper free factor entry)
      (markedTowerRefinedSharedRItem size proper free factor entry) := by
  unfold markedTowerRefinedFullRItem markedTowerRefinedSharedRItem
  exact marked_tower_refined_full_ENTIRE_map_simulation _ _
    (fun table => weightedTableScale entry.2 (weightedTableScale factor
      (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2) table)))
    (marked_tower_refined_full_ENTIRE_children_simulation _ _
      (fun a b c d => marked_tower_refined_full_ENTIRE_W_simulation a b c d)
      0 (entry.1.1.map (fun target => (target,false))) size proper free)

/-- Complete actual FF R queries and whole child DP updates retain BOTH source
dictionaries, including R-before-factor skips and every subsequent R-row call. -/
theorem marked_tower_refined_full_ENTIRE_R_numerator_simulation
    {F G K V : Type} (m j sigma size proper free factor : Nat) :
    MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      (markedTowerRefinedFullRChildrenNumerator m j sigma size proper free factor)
      (markedTowerRefinedSharedRChildrenNumerator m j sigma size proper free factor) := by
  have called := marked_tower_refined_full_ENTIRE_bind_simulation (F:=F) (G:=G) (K:=K) (V:=V)
    (markedTowerRefinedFullRQuery m j sigma) (markedTowerRefinedDegreeRQuery m j sigma)
    (fun table cache => if factor=0 then ([],cache) else
      let run := markedTowerLevelStateFlatMap (markedTowerRefinedFullRItem size proper free (factor : Int)) table cache
      (weightedTableCoalesce run.1,run.2))
    (fun table cache => if factor=0 then ([],cache) else
      let run := markedTowerLevelStateFlatMap (markedTowerRefinedSharedRItem size proper free (factor : Int)) table cache
      (weightedTableCoalesce run.1,run.2))
    (marked_tower_refined_full_ENTIRE_R_query_simulation m j sigma)
    (by
      intro table
      by_cases zero : factor=0
      · intro cache; simp only [ite_eq_left zero]; exact ⟨trivial,trivial,trivial⟩
      · simpa only [ite_eq_right zero] using
          marked_tower_refined_full_ENTIRE_map_simulation _ _ weightedTableCoalesce
            (marked_tower_refined_full_ENTIRE_flatMap_simulation _ _
              (fun entry => marked_tower_refined_full_ENTIRE_R_item_simulation size proper free (factor : Int) entry) table))
  exact called

/-- Flat R executes through the actual FF orbit/level/native-table chain. -/
theorem marked_tower_refined_full_ENTIRE_root_flat_simulation
    {F G K V : Type} (plain proper : Nat) :
    MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      (markedTowerRootSourceFullFlat plain proper) (markedTowerRootSourceSharedFlat plain proper) := by
  unfold markedTowerRootSourceFullFlat markedTowerRootSourceSharedFlat markedTowerRefinedRootFlatDegreeBoundary
  exact marked_tower_refined_full_ENTIRE_map_simulation _ _ (weightedTablePushforward Prod.snd)
    (marked_tower_refined_full_ENTIRE_R_query_simulation (plain+proper+1) 0 proper)


theorem marked_tower_refined_full_ENTIRE_root_group_simulation
    {F G K V : Type} (plain proper sigma j sing : Nat) :
    MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      (markedTowerRootSourceFullGroupNumerator plain proper sigma j sing)
      (markedTowerRootSourceSharedGroupNumerator plain proper sigma j sing) := by
  intro cache
  unfold markedTowerRootSourceFullGroupNumerator markedTowerRootSourceSharedGroupNumerator
  split
  · exact ⟨rfl,rfl,rfl⟩
  · split
    · exact ⟨rfl,rfl,rfl⟩
    · exact marked_tower_refined_full_ENTIRE_R_numerator_simulation _ _ _ _ _ _ _ cache

theorem marked_tower_refined_full_ENTIRE_root_divided_group_simulation
    {F G K V : Type} (plain proper sigma j sing : Nat) :
    MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      (markedTowerRootSourceFullDividedGroup plain proper sigma j sing)
      (markedTowerRootSourceSharedDividedGroup plain proper sigma j sing) := by
  unfold markedTowerRootSourceFullDividedGroup markedTowerRootSourceSharedDividedGroup
  exact marked_tower_refined_full_ENTIRE_map_simulation _ _
    (fun table => (weightedTableCoalesce table).map (fun entry => (entry.1,entry.2/(Factorial j : Int))))
    (marked_tower_refined_full_ENTIRE_root_group_simulation plain proper sigma j sing)

theorem marked_tower_refined_full_ENTIRE_root_positive_simulation
    {F G K V : Type} (plain proper : Nat) :
    MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      (markedTowerRootSourceFullPositive plain proper) (markedTowerRootSourceSharedPositive plain proper) := by
  unfold markedTowerRootSourceFullPositive markedTowerRootSourceSharedPositive
  apply marked_tower_refined_full_ENTIRE_flatMap_simulation
  intro row
  exact marked_tower_refined_full_ENTIRE_root_divided_group_simulation plain proper row.1 row.2.1 row.2.2

theorem marked_tower_refined_full_ENTIRE_root_miss_simulation
    {F G K V : Type} (plain proper : Nat) :
    MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      (markedTowerRootSourceFullMiss plain proper) (markedTowerRootSourceSharedMiss plain proper) := by
  unfold markedTowerRootSourceFullMiss markedTowerRootSourceSharedMiss
  apply marked_tower_refined_full_ENTIRE_bind_simulation _ _
    (fun flat cache => let run := markedTowerRootSourceFullPositive plain proper cache
      (weightedTableCompact (flat++run.1),run.2))
    (fun flat cache => let run := markedTowerRootSourceSharedPositive plain proper cache
      (weightedTableCompact (flat++run.1),run.2))
    (marked_tower_refined_full_ENTIRE_root_flat_simulation plain proper)
  intro flat
  exact marked_tower_refined_full_ENTIRE_map_simulation _ _
    (fun rows => weightedTableCompact (flat++rows))
    (marked_tower_refined_full_ENTIRE_root_positive_simulation plain proper)


noncomputable def markedTowerRefinedFullStoreClosed {F G K V : Type}
    (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedFullContext F G K V) :
    MarkedTowerRefinedFullContext F G K V :=
  {cache with tt := (markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect
    (fun entry => .closed entry.1 entry.2) key table cache.tt)}

noncomputable def markedTowerRefinedFullDiskLoad {F G K V : Type} (cache : MarkedTowerRefinedFullContext F G K V) :
    MarkedTowerDegreeDisk×MarkedTowerRefinedFullContext F G K V :=
  match markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt with
  | some disk => (disk,cache)
  | none => ([],{cache with tt := (markedTowerNamespaceStore markedTowerRefinedDegreeDiskSelect
      (fun entry => .disk entry.2) () [] cache.tt)})

noncomputable def markedTowerRefinedFullPublicDegreeMiss {F G K V : Type} (n s : Int)
    (cache : MarkedTowerRefinedFullContext F G K V) :
    FiniteWeightedTable (List Int)×MarkedTowerRefinedFullContext F G K V :=
  let run := markedTowerRootSourceFullMiss (n-s).toNat (s-1).toNat cache
  (weightedTablePushforward (fun word => word.map Int.ofNat) run.1,run.2)

noncomputable def markedTowerRefinedFullPublicDegreeQuery {F G K V : Type} (n s : Int)
    (cache : MarkedTowerRefinedFullContext F G K V) :
    Except (Int×Int) (FiniteWeightedTable (List Int))×MarkedTowerRefinedFullContext F G K V :=
  if s-1<1 ∨ n<s then (.error (n,s),cache) else
    match markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
    | some table => (.ok (markedTowerRefinedDegreeTableCopy table),cache)
    | none =>
      let loaded := markedTowerRefinedFullDiskLoad cache
      match markedTowerSourceMemoFind (n,s) loaded.1 with
      | some table => (.ok (markedTowerRefinedDegreeTableCopy table),{loaded.2 with tt := (
          markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect (fun entry => .closed entry.1 entry.2)
            (n,s) table loaded.2.tt)})
      | none =>
        let run := markedTowerRefinedFullPublicDegreeMiss n s loaded.2
        (.ok (markedTowerRefinedDegreeTableCopy run.1),{run.2 with tt := (
          markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect (fun entry => .closed entry.1 entry.2)
            (n,s) run.1 run.2.tt)})

/-- Full public degree-disk routing changes TT alone and retains all actual FF
state. Archive parsing/getter I/O is still a distinct representation boundary. -/
theorem marked_tower_refined_full_ENTIRE_disk_load_simulation
    {F G K V : Type} :
    MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      markedTowerRefinedFullDiskLoad markedTowerRefinedDegreeDiskLoad := by
  intro cache
  unfold markedTowerRefinedFullDiskLoad markedTowerRefinedDegreeDiskLoad
  dsimp only [markedTowerRefinedFullView]
  cases markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt <;> exact ⟨rfl,rfl,rfl⟩

/-- The complete signed public miss retains both actual dictionaries. -/
theorem marked_tower_refined_full_ENTIRE_public_miss_simulation
    {F G K V : Type} (n s : Int) :
    MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      (markedTowerRefinedFullPublicDegreeMiss n s) (markedTowerRefinedSharedPublicDegreeMiss n s) := by
  unfold markedTowerRefinedFullPublicDegreeMiss markedTowerRefinedSharedPublicDegreeMiss
  exact marked_tower_refined_full_ENTIRE_map_simulation _ _ (weightedTablePushforward (fun word => word.map Int.ofNat))
    (marked_tower_refined_full_ENTIRE_root_miss_simulation (n-s).toNat (s-1).toNat)

/-- The ENTIRE signed public caller has exact result and complete two-
dictionary state simulation, including invalid input, closed hit, disk hit,
post-loader recursive miss, actual store and immutable result-copy contents. -/
theorem marked_tower_refined_full_ENTIRE_public_query_simulation
    {F G K V : Type} (n s : Int) :
    MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      (markedTowerRefinedFullPublicDegreeQuery n s) (markedTowerRefinedSharedPublicDegreeQuery n s) := by
  have store (table : FiniteWeightedTable (List Int)) :
      MarkedTowerRefinedFullSimulates (F:=F) (G:=G) (K:=K) (V:=V)
        (fun cache => ((.ok (markedTowerRefinedDegreeTableCopy table) : Except (Int×Int) (FiniteWeightedTable (List Int))),
          markedTowerRefinedFullStoreClosed (n,s) table cache))
        (fun cache => (.ok (markedTowerRefinedDegreeTableCopy table),markedTowerRefinedDegreeStoreClosed (n,s) table cache)) := by
    intro cache; exact ⟨rfl,rfl,rfl⟩
  have missing := marked_tower_refined_full_ENTIRE_bind_simulation (F:=F) (G:=G) (K:=K) (V:=V)
    (B:=Except (Int×Int) (FiniteWeightedTable (List Int)))
    markedTowerRefinedFullDiskLoad markedTowerRefinedDegreeDiskLoad
    (fun disk cache => match markedTowerSourceMemoFind (n,s) disk with
      | some table => (.ok (markedTowerRefinedDegreeTableCopy table),markedTowerRefinedFullStoreClosed (n,s) table cache)
      | none =>
        let run := markedTowerRefinedFullPublicDegreeMiss n s cache
        (.ok (markedTowerRefinedDegreeTableCopy run.1),markedTowerRefinedFullStoreClosed (n,s) run.1 run.2))
    (fun disk cache => match markedTowerSourceMemoFind (n,s) disk with
      | some table => (.ok (markedTowerRefinedDegreeTableCopy table),markedTowerRefinedDegreeStoreClosed (n,s) table cache)
      | none =>
        let run := markedTowerRefinedSharedPublicDegreeMiss n s cache
        (.ok (markedTowerRefinedDegreeTableCopy run.1),markedTowerRefinedDegreeStoreClosed (n,s) run.1 run.2))
    marked_tower_refined_full_ENTIRE_disk_load_simulation
    (by
      intro disk
      cases markedTowerSourceMemoFind (n,s) disk with
      | some table => exact store table
      | none => exact (marked_tower_refined_full_ENTIRE_bind_simulation _ _ _ _
          (marked_tower_refined_full_ENTIRE_public_miss_simulation n s) store))
  intro cache
  unfold markedTowerRefinedFullPublicDegreeQuery markedTowerRefinedSharedPublicDegreeQuery
  split
  · exact ⟨rfl,rfl,rfl⟩
  · cases found : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
    | some table => simp [markedTowerRefinedFullView,found]
    | none =>
      have closed : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) (markedTowerRefinedFullView cache).tt=none := found
      simp only [closed]
      exact missing cache

/-- Exact complete state simulation transports every active cache model. -/
theorem marked_tower_refined_full_ENTIRE_models_transport
    {F G K V A : Type}
    (actual : MarkedTowerRefinedFullContext F G K V → A×MarkedTowerRefinedFullContext F G K V)
    (reference : MarkedTowerRefinedDegreeContext K V → A×MarkedTowerRefinedDegreeContext K V)
    (correct : MarkedTowerRefinedFullSimulates actual reference) (cache : MarkedTowerRefinedFullContext F G K V)
    (valid : MarkedTowerRefinedDegreeContextModels (reference (markedTowerRefinedFullView cache)).2) :
    MarkedTowerRefinedFullModels (actual cache).2 := by
  unfold MarkedTowerRefinedFullModels
  rw [(correct cache).2.1]
  exact valid

/-- The entire original root graph/output census uses actual FF and TT
execution, preserving every other FF refinement flag and arbitrary FF row. -/
theorem marked_tower_refined_full_ENTIRE_root_original_graph_census
    {C F G K V : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceFullMiss plain proper cache
    weightedTableObservation run.1 consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum ∧
      MarkedTowerRefinedFullModels run.2 ∧
      markedTowerRefinedFFForeignView run.2.orbits.ff=markedTowerRefinedFFForeignView cache.orbits.ff := by
  have sim := marked_tower_refined_full_ENTIRE_root_miss_simulation
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length cache
  have counted := marked_tower_refined_shared_ENTIRE_root_original_graph_census vertices header marks
    (markedTowerRefinedFullView cache) valid consume
  exact ⟨(congrArg (fun table => weightedTableObservation table consume) sim.1).trans counted.1,
    (by unfold MarkedTowerRefinedFullModels; rw [sim.2.1]; exact counted.2),sim.2.2⟩

/-- The helper path also retains every non-W TT row in its original order,
independently of the FF key and payload populations. -/
theorem marked_tower_refined_full_ENTIRE_root_nonW_TT_retention
    {F G K V : Type} (plain proper : Nat) (cache : MarkedTowerRefinedFullContext F G K V) :
    markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect (markedTowerRootSourceFullMiss plain proper cache).2.tt=
      markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect cache.tt := by
  have sim := marked_tower_refined_full_ENTIRE_root_miss_simulation plain proper cache
  have original := marked_tower_refined_shared_ENTIRE_root_miss_simulation plain proper (markedTowerRefinedFullView cache)
  have tt := congrArg MarkedTowerRefinedDegreeContext.tt sim.2.1
  change (markedTowerRootSourceFullMiss plain proper cache).2.tt=_ at tt
  rw [tt]
  exact original.2.2

/-- EVERY valid public query returns the exact original-graph-correct signed
table, with both actual dictionary states and cache reuse retained. -/
theorem marked_tower_refined_full_ENTIRE_public_valid_execution
    {F G K V : Type} (n s : Int) (guard : ¬(s-1<1 ∨ n<s))
    (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache) :
    let run := markedTowerRefinedFullPublicDegreeQuery n s cache
    ∃ table,run.1=.ok table ∧ MarkedTowerRefinedPublicDegreeTableCorrect (n,s) table ∧
      MarkedTowerRefinedFullModels run.2 ∧
      markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) run.2.tt=some table ∧
      markedTowerRefinedFFForeignView run.2.orbits.ff=markedTowerRefinedFFForeignView cache.orbits.ff := by
  have sim := marked_tower_refined_full_ENTIRE_public_query_simulation n s cache
  obtain ⟨table,result,correct,models,stored⟩ := marked_tower_refined_shared_ENTIRE_public_valid_execution n s guard
    (markedTowerRefinedFullView cache) valid
  refine ⟨table,sim.1.trans result,correct,(by unfold MarkedTowerRefinedFullModels; rw [sim.2.1]; exact models),?_,sim.2.2⟩
  have tt := congrArg MarkedTowerRefinedDegreeContext.tt sim.2.1
  change (markedTowerRefinedFullPublicDegreeQuery n s cache).2.tt=_ at tt
  rw [tt]; exact stored

/-- ENTIRE original physical root census through the single complete actual
FF/TT caller, retaining all selected hierarchy-inflatable degrees and labels. -/
theorem marked_tower_refined_full_ENTIRE_public_original_graph_census
    {C F G K V : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache)
    (consume : List Int → Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedFullPublicDegreeQuery vertices.elements.length (proper+1) cache
    ∃ table,run.1=.ok table ∧ (table.map Prod.fst).Nodup ∧ weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum ∧
      MarkedTowerRefinedFullModels run.2 ∧
      markedTowerRefinedFFForeignView run.2.orbits.ff=markedTowerRefinedFFForeignView cache.orbits.ff := by
  have sim := marked_tower_refined_full_ENTIRE_public_query_simulation vertices.elements.length
    ((markedTowerNumericProperColorPool vertices header marks true).elements.length+1) cache
  obtain ⟨table,result,unique,counted,models⟩ := marked_tower_refined_shared_ENTIRE_public_original_graph_census
    vertices header marks positive (markedTowerRefinedFullView cache) valid consume
  exact ⟨table,sim.1.trans result,unique,counted,(by unfold MarkedTowerRefinedFullModels; rw [sim.2.1]; exact models),sim.2.2⟩

/-- Every absent/present signed output word has its actual original graph
cardinality through complete direct two-dictionary execution. -/
theorem marked_tower_refined_full_ENTIRE_public_original_output_fiber
    {C F G K V : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache)
    (wanted : List Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedFullPublicDegreeQuery vertices.elements.length (proper+1) cache
    ∃ table,run.1=.ok table ∧ weightedTableLookup table wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat=wanted)⟩ : Int) ∧
      MarkedTowerRefinedFullModels run.2 ∧
      markedTowerRefinedFFForeignView run.2.orbits.ff=markedTowerRefinedFFForeignView cache.orbits.ff := by
  obtain ⟨table,result,_,counted,models,foreign⟩ := marked_tower_refined_full_ENTIRE_public_original_graph_census
    vertices header marks positive cache valid (fun word => if word=wanted then 1 else 0)
  exact ⟨table,result,counted.trans (finite_listing_indicator_count_integer _ _),models,foreign⟩

/-- Both actual dictionaries, all helper LRUs and all orbit caches start empty. -/
def markedTowerRefinedFullColdContext (F G K V : Type) : MarkedTowerRefinedFullContext F G K V :=
  ⟨markedTowerRefinedFFOrbitColdContext F G,markedTowerRefinedRuntimeColdCache.lift,[],[],[]⟩

theorem marked_tower_refined_full_ENTIRE_cold_models (F G K V : Type) :
    MarkedTowerRefinedFullModels (markedTowerRefinedFullColdContext F G K V) :=
  marked_tower_refined_public_degree_ENTIRE_cold_models K V

/-- Cold whole-source graph count requires no warm cache or grammar premise;
external archive/getter effects and the native row schedule remain separate gates. -/
theorem marked_tower_refined_full_ENTIRE_cold_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (consume : List Int → Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedFullPublicDegreeQuery vertices.elements.length (proper+1)
      (markedTowerRefinedFullColdContext Unit Unit Unit Unit)
    ∃ table,run.1=.ok table ∧ (table.map Prod.fst).Nodup ∧ weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum ∧
      MarkedTowerRefinedFullModels run.2 ∧ markedTowerRefinedFFForeignView run.2.orbits.ff=[] :=
  marked_tower_refined_full_ENTIRE_public_original_graph_census vertices header marks positive
    (markedTowerRefinedFullColdContext Unit Unit Unit Unit) (marked_tower_refined_full_ENTIRE_cold_models Unit Unit Unit Unit) consume

/-- Invalid public inputs leave the ENTIRE actual two-dictionary state intact. -/
theorem marked_tower_refined_full_ENTIRE_public_invalid
    {F G K V : Type} (n s : Int) (invalid : s-1<1 ∨ n<s) (cache : MarkedTowerRefinedFullContext F G K V) :
    markedTowerRefinedFullPublicDegreeQuery n s cache=(.error (n,s),cache) := by
  simp only [markedTowerRefinedFullPublicDegreeQuery,ite_eq_left invalid]

/-- A full degclosed hit skips every loader/helper call and preserves both dictionaries. -/
theorem marked_tower_refined_full_ENTIRE_public_closed_hit
    {F G K V : Type} (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedFullContext F G K V)
    (table : FiniteWeightedTable (List Int))
    (found : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=some table) :
    markedTowerRefinedFullPublicDegreeQuery n s cache=(.ok table,cache) := by
  simp only [markedTowerRefinedFullPublicDegreeQuery,ite_eq_right guard,found,
    marked_tower_refined_public_degree_ENTIRE_copy_content]

/-- A returned table is immediately reused through degclosed; every actual
FF/TT/cache component is unchanged by the repeated public call. -/
theorem marked_tower_refined_full_ENTIRE_public_query_repeat
    {F G K V : Type} (n s : Int) (guard : ¬(s-1<1 ∨ n<s))
    (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache) :
    let run := markedTowerRefinedFullPublicDegreeQuery n s cache
    ∃ table,run.1=.ok table ∧ markedTowerRefinedFullPublicDegreeQuery n s run.2=(.ok table,run.2) := by
  obtain ⟨table,result,_,_,found,_⟩ := marked_tower_refined_full_ENTIRE_public_valid_execution n s guard cache valid
  exact ⟨table,result,marked_tower_refined_full_ENTIRE_public_closed_hit n s guard _ table found⟩

/-- Returned original graph/tag fibers and every real ancestor coordinate
are counted through direct FF/native and direct TT recursion together. -/
theorem marked_tower_refined_full_ENTIRE_W_original_output_fiber
    {F G K V : Type} (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    let run := markedTowerRefinedFullW size marks em depth cache
    weightedTableLookup run.1 wanted=
      (if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
        ((if em then 1 else size-marks : Nat) : Int)*
          (finiteCardinality ⟨subtypeListing
            (markedTowerNumericHierarchyGraphDataListing (size,marks,em) depth)
            (fun data => markedTowerNumericHierarchyGraphDataSignature (size,marks,em) depth data=wanted)⟩ : Int)
      else 0) ∧ MarkedTowerRefinedFullModels run.2 ∧
      markedTowerRefinedFFForeignView run.2.orbits.ff=markedTowerRefinedFFForeignView cache.orbits.ff := by
  have sim := marked_tower_refined_full_ENTIRE_W_simulation size marks em depth cache
  have counted := marked_tower_refined_shared_ENTIRE_W_original_output_fiber size marks em depth positive
    (markedTowerRefinedFullView cache) valid wanted
  exact ⟨(congrArg (fun table => weightedTableLookup table wanted) sim.1).trans counted.1,
    (by unfold MarkedTowerRefinedFullModels; rw [sim.2.1]; exact counted.2),sim.2.2⟩

/-- Every literal complete-group divmod assertion holds in the single actual
two-dictionary path, retaining absent/rejected/zero-factor outputs. -/
theorem marked_tower_refined_full_ENTIRE_root_group_divmod
    {C F G K V : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache) (wanted : List Nat) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let numerator := weightedTableLookup (markedTowerRootSourceFullGroupNumerator plain proper sigma j sing cache).1 wanted
    (Factorial j : Int)*weightedTableLookup
      (markedTowerRootSourceFullDividedGroup plain proper sigma j sing cache).1 wanted=numerator ∧ numerator%(Factorial j : Int)=0 := by
  dsimp only
  rw [(marked_tower_refined_full_ENTIRE_root_group_simulation _ _ sigma j sing cache).1,
    (marked_tower_refined_full_ENTIRE_root_divided_group_simulation _ _ sigma j sing cache).1]
  exact marked_tower_refined_shared_ENTIRE_root_group_divmod vertices header marks sigma j sing sigmaBound arityBound
    (markedTowerRefinedFullView cache) valid wanted

/-- Arbitrary TT foreign key/payload types are independent of the FF types. -/
def markedTowerRefinedFullTTForeignSelect {K V : Type} : MarkedTowerRefinedDegreeTTEntry K V → Option (K×V)
  | .foreign key value => some (key,value) | _ => none

def markedTowerRefinedFullTTForeignView {F G K V : Type} (cache : MarkedTowerRefinedFullContext F G K V) :=
  markedTowerNamespaceView markedTowerRefinedFullTTForeignSelect cache.tt

theorem marked_tower_refined_full_ENTIRE_closed_store_TT_foreign
    {F G K V : Type} (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedFullContext F G K V) :
    markedTowerRefinedFullTTForeignView (markedTowerRefinedFullStoreClosed key table cache)=markedTowerRefinedFullTTForeignView cache :=
  marked_tower_namespace_ENTIRE_other_assignment markedTowerRefinedDegreeClosedSelect
    (fun entry => .closed entry.1 entry.2) markedTowerRefinedFullTTForeignSelect
    (by intro entry hit; cases entry <;> simp_all [markedTowerRefinedDegreeClosedSelect,markedTowerRefinedFullTTForeignSelect])
    (fun _ => rfl) key table cache.tt

theorem marked_tower_refined_full_ENTIRE_disk_load_TT_foreign
    {F G K V : Type} (cache : MarkedTowerRefinedFullContext F G K V) :
    markedTowerRefinedFullTTForeignView (markedTowerRefinedFullDiskLoad cache).2=markedTowerRefinedFullTTForeignView cache := by
  unfold markedTowerRefinedFullDiskLoad
  cases markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt with
  | some disk => rfl
  | none => exact (marked_tower_namespace_ENTIRE_other_assignment markedTowerRefinedDegreeDiskSelect
      (fun entry => .disk entry.2) markedTowerRefinedFullTTForeignSelect
      (by intro entry hit; cases entry <;> simp_all [markedTowerRefinedDegreeDiskSelect,markedTowerRefinedFullTTForeignSelect])
      (fun _ => rfl) () [] cache.tt)

theorem marked_tower_refined_full_ENTIRE_root_TT_foreign
    {F G K V : Type} (plain proper : Nat) (cache : MarkedTowerRefinedFullContext F G K V) :
    markedTowerRefinedFullTTForeignView (markedTowerRootSourceFullMiss plain proper cache).2=markedTowerRefinedFullTTForeignView cache := by
  unfold markedTowerRefinedFullTTForeignView
  rw [←marked_tower_refined_public_degree_ENTIRE_nonW_projection markedTowerRefinedFullTTForeignSelect (fun _ _ => rfl),
    marked_tower_refined_full_ENTIRE_root_nonW_TT_retention,
    marked_tower_refined_public_degree_ENTIRE_nonW_projection markedTowerRefinedFullTTForeignSelect (fun _ _ => rfl)]

/-- ENTIRE public execution preserves both independent foreign populations,
including every other FF refinement flag and every unrelated TT row in order.
This assertion requires NO correctness or grammar premise. -/
theorem marked_tower_refined_full_ENTIRE_public_TT_foreign
    {F G K V : Type} (n s : Int) (cache : MarkedTowerRefinedFullContext F G K V) :
    markedTowerRefinedFullTTForeignView (markedTowerRefinedFullPublicDegreeQuery n s cache).2=markedTowerRefinedFullTTForeignView cache := by
  unfold markedTowerRefinedFullPublicDegreeQuery
  split
  · rfl
  · cases markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
    | some table => rfl
    | none =>
      dsimp only
      cases markedTowerSourceMemoFind (n,s) (markedTowerRefinedFullDiskLoad cache).1 with
      | some table =>
        exact (marked_tower_refined_full_ENTIRE_closed_store_TT_foreign (n,s) table (markedTowerRefinedFullDiskLoad cache).2).trans
          (marked_tower_refined_full_ENTIRE_disk_load_TT_foreign cache)
      | none =>
        have stored := marked_tower_refined_full_ENTIRE_closed_store_TT_foreign (n,s)
          (markedTowerRefinedFullPublicDegreeMiss n s (markedTowerRefinedFullDiskLoad cache).2).1
          (markedTowerRefinedFullPublicDegreeMiss n s (markedTowerRefinedFullDiskLoad cache).2).2
        exact stored.trans ((marked_tower_refined_full_ENTIRE_root_TT_foreign (n-s).toNat (s-1).toNat
          (markedTowerRefinedFullDiskLoad cache).2).trans (marked_tower_refined_full_ENTIRE_disk_load_TT_foreign cache))

end ReducibleFlow.Formal


-- FR587: entire native signed grouped shape/mask/raw-word source execution.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Physical degree words retain every histogram class, including repeated
classes and the one optional virtual-return deletion. -/
theorem marked_tower_refined_native_ENTIRE_physical_word_histogram_ext
    (present : Bool) (first second : LayerRefinedProductionClasses)
    (same : layerRefinedProductionClassHistogram first=layerRefinedProductionClassHistogram second) :
    markedTowerRefinedPhysicalOutputWord present first=markedTowerRefinedPhysicalOutputWord present second := by
  have perm : (markedTowerRefinedExpandClasses first).Perm (markedTowerRefinedExpandClasses second) := by
    apply List.perm_iff_count.mpr
    intro tag
    rw [marked_tower_refined_expand_ENTIRE_histogram,marked_tower_refined_expand_ENTIRE_histogram]
    exact congrFun same tag
  unfold markedTowerRefinedPhysicalOutputWord
  cases present with
  | false => exact (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr perm
  | true => exact (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr (perm.erase (1,false))

/-- This quotient is used ONLY in the proof of observation extensionality;
programs still enumerate actual native classes/rows and physical degree words. -/
def markedTowerRefinedNativeRowSetoid : Setoid LayerRefinedProductionOutputKey where
  r a b := a.1=b.1 ∧ layerRefinedProductionClassHistogram a.2=layerRefinedProductionClassHistogram b.2
  iseqv := ⟨fun _ => ⟨rfl,rfl⟩,fun h => ⟨h.1.symm,h.2.symm⟩,
    fun h k => ⟨h.1.trans k.1,h.2.trans k.2⟩⟩

/-- Equality of ALL full native queries transports EVERY signed histogram-
respecting output consumer. Neither finite-prefix equality nor row positivity,
uniqueness, an output bound or a grammar is assumed. -/
theorem marked_tower_refined_native_ENTIRE_full_query_observation_ext
    (first second : FiniteWeightedTable LayerRefinedProductionOutputKey)
    (same : ∀ key classes,weightedTableObservation first (layerRefinedProductionEncodedOutputTest key classes)=
      weightedTableObservation second (layerRefinedProductionEncodedOutputTest key classes))
    (observe : LayerRefinedProductionOutputKey → Int)
    (respects : ∀ a b,a.1=b.1 → layerRefinedProductionClassHistogram a.2=layerRefinedProductionClassHistogram b.2 →
      observe a=observe b) : weightedTableObservation first observe=weightedTableObservation second observe := by
  let tag : LayerRefinedProductionOutputKey → Quotient markedTowerRefinedNativeRowSetoid := Quotient.mk _
  let lifted : Quotient markedTowerRefinedNativeRowSetoid → Int :=
    Quotient.lift observe (fun a b related => respects a b related.1 related.2)
  have indicator (a b : LayerRefinedProductionOutputKey) :
      (if tag a=tag b then (1 : Int) else 0)=layerRefinedProductionEncodedOutputTest b.1 b.2 a := by
    have equal : tag a=tag b ↔ a.1=b.1 ∧ layerRefinedProductionClassHistogram a.2=layerRefinedProductionClassHistogram b.2 :=
      ⟨Quotient.exact,fun h => Quotient.sound (s:=markedTowerRefinedNativeRowSetoid) h⟩
    unfold layerRefinedProductionEncodedOutputTest
    by_cases plain : a.1=b.1
    · rw [ite_eq_left plain]
      by_cases hist : layerRefinedProductionClassHistogram a.2=layerRefinedProductionClassHistogram b.2
      · rw [ite_eq_left (equal.mpr ⟨plain,hist⟩),
          ite_eq_left ((layer_refined_production_histogram_equal_iff _ _).mpr hist)]
      · rw [ite_eq_right (fun h => hist (equal.mp h).2),
          ite_eq_right (fun h => hist ((layer_refined_production_histogram_equal_iff _ _).mp h))]
    · rw [ite_eq_right plain,ite_eq_right (fun h => plain (equal.mp h).1)]
  have lookups : ∀ key,weightedTableLookup (weightedTablePushforward tag first) key=
      weightedTableLookup (weightedTablePushforward tag second) key := by
    intro key
    induction key using Quotient.inductionOn with
    | h key =>
      unfold weightedTableLookup
      rw [weighted_table_pushforward_observation,weighted_table_pushforward_observation]
      calc
        _=weightedTableObservation first (layerRefinedProductionEncodedOutputTest key.1 key.2) :=
          weighted_table_observation_congr _ _ _ (fun a => indicator a key)
        _=weightedTableObservation second (layerRefinedProductionEncodedOutputTest key.1 key.2) := same _ _
        _=_ := (weighted_table_observation_congr _ _ _ (fun a => indicator a key)).symm
  have result := weighted_table_lookup_observation_ext _ _ lookups lifted
  rw [weighted_table_pushforward_observation,weighted_table_pushforward_observation] at result
  exact result

/-- A canonical focus-tree memo table is independent of its cone labels for
EVERY complete output histogram, with no portal-mask or exit-mask premise. -/
theorem marked_tower_refined_native_ENTIRE_full_memo_query_relabel
    {c : Nat} (labels : LabelIso (Fin c) (Fin c)) (first second : RootedFocusForest (Fin c))
    (carried : transportForest labels first=second) (physical : Nat) (present : Bool)
    (key : Nat×Nat×Bool) (classes : LayerRefinedProductionClasses) :
    weightedTableObservation (layerRefinedProductionPrunedMemoRootTable (finListing c) first.val physical present)
      (layerRefinedProductionEncodedOutputTest key classes)=
    weightedTableObservation (layerRefinedProductionPrunedMemoRootTable (finListing c) second.val physical present)
      (layerRefinedProductionEncodedOutputTest key classes) := by
  change layerRefinedProductionPrunedMemoRootQuery _ _ _ _ _ _=layerRefinedProductionPrunedMemoRootQuery _ _ _ _ _ _
  cases present with
  | false =>
    have firstSpec := layer_refined_production_encoded_full_fixed_focus (finListing c) (finListing physical) first
      (fun _ => True) (none : Option (Fin physical)) (by intro _ h; exact False.elim (h trivial)) key classes
    have secondSpec := layer_refined_production_encoded_full_fixed_focus (finListing c) (finListing physical) second
      (fun _ => True) (none : Option (Fin physical)) (by intro _ h; exact False.elim (h trivial)) key classes
    have moved := layer_refined_production_full_table_relabel (finListing c) (finListing physical) labels first second carried
      (fun _ => True) (none : Option (Fin physical)) (by intro _ h; exact False.elim (h trivial))
      (by intro _ h; exact False.elim (h trivial)) key (layerRefinedProductionClassHistogram classes)
    simpa only [fin_listing_length,Option.isSome_none,bitValue,Nat.sub_zero] using firstSpec.trans (moved.trans secondSpec.symm)
  | true =>
    let frees := optionVertexListing (finListing physical)
    let returned : Option (Option (Fin physical)) := some none
    have firstSpec := layer_refined_production_encoded_full_fixed_focus (finListing c) frees first
      (fun _ => True) returned (by intro _ h; exact False.elim (h trivial)) key classes
    have secondSpec := layer_refined_production_encoded_full_fixed_focus (finListing c) frees second
      (fun _ => True) returned (by intro _ h; exact False.elim (h trivial)) key classes
    have moved := layer_refined_production_full_table_relabel (finListing c) frees labels first second carried
      (fun _ => True) returned (by intro _ h; exact False.elim (h trivial))
      (by intro _ h; exact False.elim (h trivial)) key (layerRefinedProductionClassHistogram classes)
    have size : frees.elements.length-bitValue true=physical := by
      simp only [frees,option_vertex_listing_length,fin_listing_length,bitValue]
      omega
    simpa only [returned,Option.isSome_some,size] using firstSpec.trans (moved.trans secondSpec.symm)

/-- Full literal per-shape DP row dictionary, retaining complete physical free
words, before shape grouping, exit-mask labeling or any binomial multiplicity. -/
def markedTowerRefinedSourceFocusDPTable {c : Nat} (focus : RootedFocusForest (Fin c)) (physical : Nat) (present : Bool) :
    FiniteWeightedTable ((Nat×Nat×Bool)×List (Nat×Bool)) :=
  weightedTableCoalesce (weightedTablePushforward
    (fun output => (output.1,markedTowerRefinedPhysicalOutputWord present output.2))
    (layerRefinedProductionPrunedMemoRootTable (finListing c) focus.val physical present))

/-- The ENTIRE physical-word dictionary, including arbitrary signed consumers
and every collision, is invariant under an actual focus-tree isomorphism. -/
theorem marked_tower_refined_native_ENTIRE_focus_DP_table_relabel
    {c : Nat} (labels : LabelIso (Fin c) (Fin c)) (first second : RootedFocusForest (Fin c))
    (carried : transportForest labels first=second) (physical : Nat) (present : Bool)
    (consume : ((Nat×Nat×Bool)×List (Nat×Bool)) → Int) :
    weightedTableObservation (markedTowerRefinedSourceFocusDPTable first physical present) consume=
      weightedTableObservation (markedTowerRefinedSourceFocusDPTable second physical present) consume := by
  unfold markedTowerRefinedSourceFocusDPTable
  rw [weighted_table_coalesce_observation,weighted_table_coalesce_observation,
    weighted_table_pushforward_observation,weighted_table_pushforward_observation]
  apply marked_tower_refined_native_ENTIRE_full_query_observation_ext
  · intro key classes
    exact marked_tower_refined_native_ENTIRE_full_memo_query_relabel labels first second carried physical present key classes
  · intro a b plain hist
    exact congrArg consume (Prod.ext plain (marked_tower_refined_native_ENTIRE_physical_word_histogram_ext present _ _ hist))

/-- A generated rooted code has its actual complete nonexit cone population. -/
theorem marked_tower_refined_native_ENTIRE_shape_cone_population
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈layerFocusShapeCodes (c+1)) :
    (layerFocusShapeVertexListing code).elements.length=c := by
  rw [layer_focus_shape_vertex_listing_length,layer_focus_shape_codes_size (c+1) code generated]
  omega

/-- Canonical native cone coordinates are selected ONCE from the actual code
vertex listing. They depend on no allowed, portal, target or exit mask. -/
noncomputable def markedTowerRefinedSourceShapeLabels {c : Nat} (code : LayerFocusShapeCode)
    (generated : code∈layerFocusShapeCodes (c+1)) : LabelIso (LayerFocusShapeVertex code) (Fin c) :=
  equalSizeLabelIso (layerFocusShapeVertexListing code) (finListing c)
    ((marked_tower_refined_native_ENTIRE_shape_cone_population code generated).trans (fin_listing_length c).symm)

noncomputable def markedTowerRefinedSourceShapeFocus {c : Nat} (code : LayerFocusShapeCode)
    (generated : code∈layerFocusShapeCodes (c+1)) : RootedFocusForest (Fin c) :=
  transportForest (markedTowerRefinedSourceShapeLabels code generated) (layerFocusShapeForest code)

/-- Literal per-shape cell key ((d,rin,rd),ms), computed independently of all
later mask allocations. Every repeated physical degree and return bit is kept. -/
noncomputable def markedTowerRefinedSourceShapeDPTable {c : Nat} (code : LayerFocusShapeCode)
    (generated : code∈layerFocusShapeCodes (c+1)) (physical : Nat) (present : Bool) :
    FiniteWeightedTable ((Nat×Nat×Bool)×List (Nat×Bool)) :=
  markedTowerRefinedSourceFocusDPTable (markedTowerRefinedSourceShapeFocus code generated) physical present

/-- Any actual labeling of this code has its whole canonical shape DP table,
including ALL complete words and all signed collisions; no uniformity premise. -/
theorem marked_tower_refined_native_ENTIRE_source_shape_DP_uniform
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈layerFocusShapeCodes (c+1))
    (focus : LayerFocusShapeRepresentedForest code (Fin c)) (physical : Nat) (present : Bool)
    (consume : ((Nat×Nat×Bool)×List (Nat×Bool)) → Int) :
    weightedTableObservation (markedTowerRefinedSourceFocusDPTable focus.val physical present) consume=
      weightedTableObservation (markedTowerRefinedSourceShapeDPTable code generated physical present) consume := by
  obtain ⟨labels,carried⟩ := focus.property
  let canonical := markedTowerRefinedSourceShapeLabels code generated
  have moved : transportForest (labels.symm.trans canonical) focus.val=markedTowerRefinedSourceShapeFocus code generated := by
    rw [transport_forest_composition,←carried,transport_forest_roundtrip]
    rfl
  exact marked_tower_refined_native_ENTIRE_focus_DP_table_relabel (labels.symm.trans canonical) _ _ moved physical present consume

/-- The actual native representative passes BOTH whole-graph portal/exit
checks. This is derived from its own native four-class coordinate construction. -/
theorem marked_tower_refined_native_ENTIRE_allocated_shape_masks
    {c : Nat} (code : LayerFocusShapeCode) (allowed up : Fin c → Bool) (inside outside : Nat)
    (checked : layerFocusShapeAllocationCheck code (finListing c)
      (nativePortalTargetTag (finListing c) allowed up inside outside)=true) :
    let shape := layerFocusShapeAllocatedMarkedShape code (finListing c)
      (nativePortalTargetTag (finListing c) allowed up inside outside)
      ((layer_focus_shape_allocation_check_iff _ _ _).mp checked)
    layerRefinedProductionPortalCheck (finListing c) shape.val.val allowed=true ∧
      layerRefinedProductionExitCheck (finListing c) shape.val.val up=true := by
  dsimp only
  let shape := layerFocusShapeAllocatedMarkedShape code (finListing c)
    (nativePortalTargetTag (finListing c) allowed up inside outside)
    ((layer_focus_shape_allocation_check_iff _ _ _).mp checked)
  constructor
  · apply (layer_refined_production_portal_check_iff _ _ _).mpr
    intro vertex forbidden
    have bits := congrArg Prod.snd (shape.property.2 vertex)
    have targeted : FocusHasChild shape.val vertex ↔ nativePortalTargetMask (finListing c) allowed up inside outside vertex=true := by
      simpa only [focusChartTag,nativePortalTargetTag,decide_eq_true_eq] using (Bool.eq_iff_iff.mp bits)
    exact targeted.mpr (native_portal_target_mask_forced (finListing c) allowed up inside outside vertex forbidden)
  · apply (layer_refined_production_exit_check_iff _ _ _).mpr
    funext vertex
    apply propext
    have bits := congrArg Prod.fst (shape.property.2 vertex)
    have relation := Bool.eq_iff_iff.mp bits
    constructor
    · intro root
      exact relation.mp (@decide_eq_true (FocusIsUp shape.val vertex) (Classical.propDecidable _) root)
    · intro yes
      exact @of_decide_eq_true (FocusIsUp shape.val vertex) (Classical.propDecidable _) (relation.mpr yes)

/-- A complete allocated native row table has the single source shape-cell
value times its exact factorial/automorphism weight. All masks have already
been checked from actual coordinates; no desired source grammar is assumed. -/
theorem marked_tower_refined_native_ENTIRE_allocated_shape_rows_canonical
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈layerFocusShapeCodes (c+1))
    (allowed up : Fin c → Bool) (inside outside physical : Nat) (present : Bool)
    (checked : layerFocusShapeAllocationCheck code (finListing c)
      (nativePortalTargetTag (finListing c) allowed up inside outside)=true)
    (consume : ((Nat×Nat×Bool)×List (Nat×Bool)) → Int) :
    weightedTableObservation (markedTowerRefinedAllocatedShapeOutputTable code
      (nativePortalTargetTag (finListing c) allowed up inside outside) allowed up physical present)
      (fun output => consume (output.1,markedTowerRefinedPhysicalOutputWord present output.2))=
      (layerFocusShapeNativeLabelMultiplicity code : Int)*
        weightedTableObservation (markedTowerRefinedSourceShapeDPTable code generated physical present) consume := by
  let shape := layerFocusShapeAllocatedMarkedShape code (finListing c)
    (nativePortalTargetTag (finListing c) allowed up inside outside)
    ((layer_focus_shape_allocation_check_iff _ _ _).mp checked)
  have masks := marked_tower_refined_native_ENTIRE_allocated_shape_masks code allowed up inside outside checked
  have uniform := marked_tower_refined_native_ENTIRE_source_shape_DP_uniform code generated
    ⟨shape.val,shape.property.1⟩ physical present consume
  unfold markedTowerRefinedAllocatedShapeOutputTable
  rw [layer_focus_shape_checked_representative_some code (finListing c) _ checked,
    weighted_table_scale_observation]
  unfold markedTowerRefinedMaskedOutputTable
  rw [ite_eq_left masks.1,ite_eq_left masks.2]
  apply congrArg (fun value : Int => (layerFocusShapeNativeLabelMultiplicity code : Int)*value)
  simpa only [markedTowerRefinedSourceFocusDPTable,weighted_table_coalesce_observation,
    weighted_table_pushforward_observation] using uniform

/-- Four literal source categories partition every actual label exactly once. -/
theorem marked_tower_refined_native_ENTIRE_four_category_populations
    {A : Type} (xs : List A) (tag : A → Bool×Bool) :
    (xs.filter (fun a => decide (tag a=(false,false)))).length+
      (xs.filter (fun a => decide (tag a=(false,true)))).length+
      (xs.filter (fun a => decide (tag a=(true,false)))).length+
      (xs.filter (fun a => decide (tag a=(true,true)))).length=xs.length ∧
    (xs.filter (fun a => decide (tag a=(true,false)))).length+
      (xs.filter (fun a => decide (tag a=(true,true)))).length=(xs.filter (fun a => (tag a).1)).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases value : tag a with
    | mk p q => cases p <;> cases q <;> simp_all <;> omega

abbrev MarkedTowerRefinedSourceFourCounts := Nat×Nat×Nat×Nat

def markedTowerRefinedSourceShapeCounts (code : LayerFocusShapeCode) : MarkedTowerRefinedSourceFourCounts :=
  (layerFocusShapeClassPopulation code (false,false),layerFocusShapeClassPopulation code (false,true),
    layerFocusShapeClassPopulation code (true,false),layerFocusShapeClassPopulation code (true,true))

theorem marked_tower_refined_native_ENTIRE_generated_four_counts_total
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈layerFocusShapeCodes (c+1)) :
    let counts := markedTowerRefinedSourceShapeCounts code
    counts.1+counts.2.1+counts.2.2.1+counts.2.2.2=c := by
  exact (marked_tower_refined_native_ENTIRE_four_category_populations (layerFocusShapeVertexListing code).elements
    (layerFocusShapeClassTag code)).1.trans (marked_tower_refined_native_ENTIRE_shape_cone_population code generated)

/-- The actual class-allocation check is exactly the source's prescribed exit
population, once the genuine portal bounds pass. No profile equation is supplied. -/
theorem marked_tower_refined_native_ENTIRE_class_guard_source_exit_population
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈layerFocusShapeCodes (c+1)) (allowed up : Fin c → Bool)
    (checked : nativePortalAllocationCheck (finListing c) allowed up
      (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code)=true) :
    layerFocusShapeAllocationCheck code (finListing c) (nativePortalTargetTag (finListing c) allowed up
      (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code))=true ↔
      ((finListing c).elements.filter up).length=
        layerFocusShapeClassPopulation code (true,false)+layerFocusShapeClassPopulation code (true,true) := by
  constructor
  · intro allocated
    have populations := (layer_focus_shape_allocation_check_iff _ _ _).mp allocated
    have split := (marked_tower_refined_native_ENTIRE_four_category_populations (finListing c).elements
      (nativePortalTargetTag (finListing c) allowed up (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code))).2
    calc
      _=_ := split.symm
      _=_ := by rw [←populations (true,false),←populations (true,true)]
  · intro exits
    apply native_portal_shape_allocation_check code (finListing c) allowed up _ _ checked
    intro color
    have total := marked_tower_refined_native_ENTIRE_generated_four_counts_total code generated
    dsimp only [markedTowerRefinedSourceShapeCounts] at total
    rcases color with ⟨p,q⟩
    cases p <;> cases q <;>
      simp only [portalTargetClassPopulation,fin_listing_length,layerFocusShapeInsideTargetCount,layerFocusShapeOutsideTargetCount] <;> omega

/-- Literal source per-category mask factor. The exit population is tested
before the actual portal bounds; every signed binomial/memo row is retained. -/
noncomputable def markedTowerRefinedSourceMaskFactor {c : Nat}
    (allowed up : Fin c → Bool) (counts : MarkedTowerRefinedSourceFourCounts) : Int :=
  if ((finListing c).elements.filter up).length=counts.2.2.1+counts.2.2.2 then
    if nativePortalAllocationCheck (finListing c) allowed up counts.2.2.2 counts.2.1=true then
      (layerRefinedProductionPortalMultiplicity (finListing c) allowed up counts.2.2.2 counts.2.1 : Int)
    else 0
  else 0

/-- ENTIRE native portal/shape row execution is the source's exit/portal
mask factor times the ONCE-computed canonical shape cell and native exact label
quotient. Every complete physical degree word remains an output coordinate. -/
theorem marked_tower_refined_native_ENTIRE_portal_rows_source_cell
    {c : Nat} (code : LayerFocusShapeCode) (generated : code∈layerFocusShapeCodes (c+1))
    (allowed up : Fin c → Bool) (physical : Nat) (present : Bool)
    (consume : ((Nat×Nat×Bool)×List (Nat×Bool)) → Int) :
    weightedTableObservation (markedTowerRefinedAllocatedPortalOutputTable code allowed up physical present)
      (fun output => consume (output.1,markedTowerRefinedPhysicalOutputWord present output.2))=
      markedTowerRefinedSourceMaskFactor allowed up (markedTowerRefinedSourceShapeCounts code)*
        ((layerFocusShapeNativeLabelMultiplicity code : Int)*
          weightedTableObservation (markedTowerRefinedSourceShapeDPTable code generated physical present) consume) := by
  unfold markedTowerRefinedAllocatedPortalOutputTable markedTowerRefinedSourceMaskFactor
  change _ = (if ((finListing c).elements.filter up).length=
      layerFocusShapeClassPopulation code (true,false)+layerFocusShapeClassPopulation code (true,true) then
    if nativePortalAllocationCheck (finListing c) allowed up (layerFocusShapeInsideTargetCount code)
        (layerFocusShapeOutsideTargetCount code)=true then
      (layerRefinedProductionPortalMultiplicity (finListing c) allowed up (layerFocusShapeInsideTargetCount code)
        (layerFocusShapeOutsideTargetCount code) : Int) else 0 else 0)*_
  by_cases portal : nativePortalAllocationCheck (finListing c) allowed up
      (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code)=true
  · rw [ite_eq_left portal,weighted_table_scale_observation]
    have equivalence := marked_tower_refined_native_ENTIRE_class_guard_source_exit_population code generated allowed up portal
    by_cases exits : ((finListing c).elements.filter up).length=
        layerFocusShapeClassPopulation code (true,false)+layerFocusShapeClassPopulation code (true,true)
    · rw [ite_eq_left exits]
      change _=(if nativePortalAllocationCheck (finListing c) allowed up (layerFocusShapeInsideTargetCount code)
        (layerFocusShapeOutsideTargetCount code)=true then _ else 0)*_
      rw [ite_eq_left portal,marked_tower_refined_native_ENTIRE_allocated_shape_rows_canonical code generated allowed up
        (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code) physical present (equivalence.mpr exits) consume]
    · rw [ite_eq_right exits,Int.zero_mul]
      unfold markedTowerRefinedAllocatedShapeOutputTable
      rw [layer_focus_shape_checked_representative_none code (finListing c) _ (fun h => exits (equivalence.mp h))]
      simp [weightedTableObservation]
  · rw [ite_eq_right portal]
    by_cases exits : ((finListing c).elements.filter up).length=
        layerFocusShapeClassPopulation code (true,false)+layerFocusShapeClassPopulation code (true,true)
    · rw [ite_eq_left exits]
      change _=(if nativePortalAllocationCheck (finListing c) allowed up (layerFocusShapeInsideTargetCount code)
        (layerFocusShapeOutsideTargetCount code)=true then _ else 0)*_
      rw [ite_eq_right portal,Int.zero_mul]
      rfl
    · rw [ite_eq_right exits,Int.zero_mul]
      rfl

/-- Actual generated codes, grouped ONLY by their four literal category counts.
No forest, output word, or signed DP row is replaced by a counting grammar. -/
noncomputable def markedTowerRefinedSourceCountListing (c : Nat) :=
  finiteTagImageListing (layerFocusShapeGeneratedCodeListing (c+1))
    (fun code => markedTowerRefinedSourceShapeCounts code.val)

/-- Source `groups[counts]`: every native shape contributes its complete signed
canonical DP table times its proved factorial/automorphism labeling quotient. -/
noncomputable def markedTowerRefinedSourceGroupCell (c physical : Nat) (present : Bool)
    (counts : MarkedTowerRefinedSourceFourCounts) :
    FiniteWeightedTable ((Nat×Nat×Bool)×List (Nat×Bool)) :=
  weightedTableCoalesce ((layerFocusShapeGeneratedCodeListing (c+1)).elements.flatMap (fun code =>
    if markedTowerRefinedSourceShapeCounts code.val=counts then
      weightedTableScale (layerFocusShapeNativeLabelMultiplicity code.val : Int)
        (markedTowerRefinedSourceShapeDPTable code.val code.property physical present)
    else []))

/-- Value semantics of the actual signed grouped cell, including every collision
and zero row. No positivity or uniqueness assumption is needed. -/
theorem marked_tower_refined_native_ENTIRE_group_cell_observation
    (c physical : Nat) (present : Bool) (counts : MarkedTowerRefinedSourceFourCounts)
    (consume : ((Nat×Nat×Bool)×List (Nat×Bool)) → Int) :
    weightedTableObservation (markedTowerRefinedSourceGroupCell c physical present counts) consume=
      ((layerFocusShapeGeneratedCodeListing (c+1)).elements.map (fun code =>
        if markedTowerRefinedSourceShapeCounts code.val=counts then
          (layerFocusShapeNativeLabelMultiplicity code.val : Int)*
            weightedTableObservation (markedTowerRefinedSourceShapeDPTable code.val code.property physical present) consume
        else 0)).sum := by
  rw [markedTowerRefinedSourceGroupCell,weighted_table_coalesce_observation,
    marked_tower_source_table_ENTIRE_flatMap_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro code _
  by_cases same : markedTowerRefinedSourceShapeCounts code.val=counts
  · rw [ite_eq_left same,ite_eq_left same,weighted_table_scale_observation]
  · rw [ite_eq_right same,ite_eq_right same]
    rfl

/-- All generated physical rows, at one actual exit mask, equal the source's
entire four-count dictionary loop with its canonical DP cells. -/
theorem marked_tower_refined_native_ENTIRE_generated_rows_grouped
    {c : Nat} (allowed up : Fin c → Bool) (physical : Nat) (present : Bool)
    (consume : ((Nat×Nat×Bool)×List (Nat×Bool)) → Int) :
    weightedTableObservation (markedTowerRefinedGeneratedOutputTable allowed up physical present)
      (fun output => consume (output.1,markedTowerRefinedPhysicalOutputWord present output.2))=
      ((markedTowerRefinedSourceCountListing c).elements.map (fun counts =>
        markedTowerRefinedSourceMaskFactor allowed up counts.val*
          weightedTableObservation (markedTowerRefinedSourceGroupCell c physical present counts.val) consume)).sum := by
  rw [markedTowerRefinedGeneratedOutputTable,marked_tower_source_table_ENTIRE_flatMap_observation]
  have attached := List.attach_map_subtype_val (layerFocusShapeCodes (c+1))
  have attachSum : ((layerFocusShapeCodes (c+1)).map (fun code =>
      weightedTableObservation (markedTowerRefinedAllocatedPortalOutputTable code allowed up physical present)
        (fun output => consume (output.1,markedTowerRefinedPhysicalOutputWord present output.2)))).sum=
    ((layerFocusShapeGeneratedCodeListing (c+1)).elements.map (fun code =>
      weightedTableObservation (markedTowerRefinedAllocatedPortalOutputTable code.val allowed up physical present)
        (fun output => consume (output.1,markedTowerRefinedPhysicalOutputWord present output.2)))).sum := by
    change _=((layerFocusShapeCodes (c+1)).attach.map _).sum
    simpa only [List.map_map,Function.comp_def] using (congrArg (fun codes => (codes.map (fun code =>
      weightedTableObservation (markedTowerRefinedAllocatedPortalOutputTable code allowed up physical present)
        (fun output => consume (output.1,markedTowerRefinedPhysicalOutputWord present output.2)))).sum) attached).symm
  refine attachSum.trans ?_
  have pointwise := congrArg List.sum (List.map_congr_left
    (l := (layerFocusShapeGeneratedCodeListing (c+1)).elements) (fun code _ =>
      (marked_tower_refined_native_ENTIRE_portal_rows_source_cell code.val code.property allowed up physical present consume).trans
        (Int.mul_comm _ _)))
  refine pointwise.trans ?_
  let tag := fun code : LayerFocusShapeGeneratedCode (c+1) => markedTowerRefinedSourceShapeCounts code.val
  let weight := fun code : LayerFocusShapeGeneratedCode (c+1) =>
    (layerFocusShapeNativeLabelMultiplicity code.val : Int)*
      weightedTableObservation (markedTowerRefinedSourceShapeDPTable code.val code.property physical present) consume
  have grouped := weighted_tag_grouping_integer (layerFocusShapeGeneratedCodeListing (c+1)).elements
    (markedTowerRefinedSourceCountListing c) (finiteTagImageTag tag) weight
    (fun counts => markedTowerRefinedSourceMaskFactor allowed up counts.val)
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  rw [marked_tower_refined_native_ENTIRE_group_cell_observation,Int.mul_comm]
  apply congrArg (fun value : Int => markedTowerRefinedSourceMaskFactor allowed up counts.val*value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro code _
  have equal : finiteTagImageTag tag code=counts ↔ tag code=counts.val :=
    ⟨fun same => congrArg Subtype.val same,fun same => Subtype.ext same⟩
  by_cases same : tag code=counts.val
  · rw [ite_eq_left (equal.mpr same),ite_eq_left same]
  · rw [ite_eq_right (fun h => same (equal.mp h)),ite_eq_right same]

/-- Source solve-loop rows for one actual exit mask. The cell is computed
before this loop and retains every complete physical degree word. -/
noncomputable def markedTowerRefinedSourceMaskRows {c : Nat} (physical : Nat) (present : Bool)
    (allowed up : Fin c → Bool) : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey :=
  (markedTowerRefinedSourceCountListing c).elements.flatMap (fun counts =>
    weightedTableScale (markedTowerRefinedSourceMaskFactor allowed up counts.val)
      (weightedTablePushforward (fun output =>
        (output.1.1,markedTowerLevelLiteralPackedMask (List.ofFn up),output.1.2.1,output.1.2.2,output.2))
        (markedTowerRefinedSourceGroupCell c physical present counts.val)))

theorem marked_tower_refined_native_ENTIRE_mask_rows_execution
    {c : Nat} (allowed up : Fin c → Bool) (physical : Nat) (present : Bool)
    (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerRefinedSourceMaskRows physical present allowed up) observe=
      weightedTableObservation (markedTowerRefinedGeneratedOutputTable allowed up physical present)
        (fun output => observe (markedTowerRefinedAssemblyOutputRawKey present up output)) := by
  rw [markedTowerRefinedSourceMaskRows,marked_tower_source_table_ENTIRE_flatMap_observation]
  have result := marked_tower_refined_native_ENTIRE_generated_rows_grouped allowed up physical present
    (fun output => observe (output.1.1,markedTowerLevelLiteralPackedMask (List.ofFn up),
      output.1.2.1,output.1.2.2,output.2))
  refine Eq.trans ?_ result.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  rw [weighted_table_scale_observation,weighted_table_pushforward_observation]

/-- The native portal bounds use precisely the literal source's `pin,pout`
populations, rather than clipping a negative signed choice count to zero. -/
theorem marked_tower_refined_native_ENTIRE_portal_bounds_boolean
    {C : Type} (cones : FiniteListing C) (allowed up : C → Bool) (inside outside : Nat) :
    nativePortalAllocationCheck cones allowed up inside outside=true ↔
      (cones.elements.filter (fun a => up a && !allowed a)).length≤inside ∧
      inside≤(cones.elements.filter up).length ∧
      (cones.elements.filter (fun a => !up a && !allowed a)).length≤outside ∧
      outside≤cones.elements.length-(cones.elements.filter up).length := by
  have forced : ∀ side : C → Bool,
      nativeForcedPopulation (nativeTagFiberListing cones side true) (fun a => allowed a.val)=
        (cones.elements.filter (fun a => side a && !allowed a)).length := by
    intro side
    have moved := selection_size_marked_relabel
      (nativeTagFiberListing cones side true) (subtypeListing cones (fun a => side a=true))
      (LabelIso.identity {a : C // side a=true}) (fun a => ¬allowed a.val=true) (fun a => ¬allowed a.val=true)
      (fun _ => Iff.rfl)
    exact (native_forced_population_semantic _ _).symm.trans
      (moved.trans (layer_refined_production_boolean_portal_population cones allowed side))
  have otherForced : nativeForcedPopulation (nativeTagFiberListing cones up false) (fun a => allowed a.val)=
      (cones.elements.filter (fun a => !up a && !allowed a)).length := by
    have moved := selection_size_marked_relabel (nativeTagFiberListing cones up false)
      (nativeTagFiberListing cones (fun a => !up a) true)
      { forward := fun a => ⟨a.val,by simp [a.property]⟩
        backward := fun a => ⟨a.val,by simpa using a.property⟩
        left_inverse := fun _ => rfl
        right_inverse := fun _ => rfl }
      (fun a => ¬allowed a.val=true) (fun a => ¬allowed a.val=true) (fun _ => Iff.rfl)
    exact (native_forced_population_semantic _ _).symm.trans
      (moved.trans ((native_forced_population_semantic _ _).trans (forced (fun a => !up a))))
  have yesLength : (nativeTagFiberListing cones up true).elements.length=(cones.elements.filter up).length := by
    simpa using native_tag_fiber_listing_length cones up true
  have noLength : (nativeTagFiberListing cones up false).elements.length=
      cones.elements.length-(cones.elements.filter up).length := by
    have no := native_tag_fiber_listing_length cones up false
    have partition : ∀ xs : List C,
        (xs.filter up).length+(xs.filter (fun a => !up a)).length=xs.length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a xs ih => cases value : up a <;> simp_all <;> omega
    have split := partition cones.elements
    simp only [Bool.decide_eq_false] at no
    omega
  unfold nativePortalAllocationCheck
  rw [decide_eq_true_eq,forced up,otherForced,yesLength,noLength]

/-- Exactly the Python signed `cin,cout` inequalities and the two source
binomials, before multiplying the signed DP cell weight. -/
noncomputable def markedTowerRefinedSourceSignedMaskFactor {c : Nat}
    (allowed up : Fin c → Bool) (counts : MarkedTowerRefinedSourceFourCounts) : Int :=
  let nexit := counts.2.2.1+counts.2.2.2
  let pin := ((finListing c).elements.filter (fun a => up a && !allowed a)).length
  let pout := ((finListing c).elements.filter (fun a => !up a && !allowed a)).length
  let cin : Int := (counts.2.2.2 : Int)-(pin : Int)
  let cout : Int := (counts.2.1 : Int)-(pout : Int)
  if ((finListing c).elements.filter up).length=nexit then
    if 0≤cin ∧ cin≤(nexit : Int)-(pin : Int) ∧ 0≤cout ∧ cout≤(c : Int)-(nexit : Int)-(pout : Int) then
      ((Binomial (nexit-pin) cin.toNat * Binomial (c-nexit-pout) cout.toNat : Nat) : Int)
    else 0
  else 0

theorem marked_tower_refined_native_ENTIRE_signed_source_mask_factor
    {c : Nat} (allowed up : Fin c → Bool) (counts : MarkedTowerRefinedSourceFourCounts) :
    markedTowerRefinedSourceSignedMaskFactor allowed up counts=
      markedTowerRefinedSourceMaskFactor allowed up counts := by
  unfold markedTowerRefinedSourceSignedMaskFactor markedTowerRefinedSourceMaskFactor
  dsimp only
  by_cases exits : ((finListing c).elements.filter up).length=counts.2.2.1+counts.2.2.2
  · rw [ite_eq_left exits,ite_eq_left exits]
    have bounds := marked_tower_refined_native_ENTIRE_portal_bounds_boolean (finListing c) allowed up counts.2.2.2 counts.2.1
    rw [fin_listing_length,exits] at bounds
    have nexitBound : counts.2.2.1+counts.2.2.2≤c := by
      have bound := List.length_filter_le up (finListing c).elements
      rw [exits,fin_listing_length] at bound
      exact bound
    have guards : (0≤(counts.2.2.2 : Int)-(((finListing c).elements.filter (fun a => up a && !allowed a)).length : Int) ∧
        (counts.2.2.2 : Int)-(((finListing c).elements.filter (fun a => up a && !allowed a)).length : Int)≤
          ((counts.2.2.1+counts.2.2.2 : Nat) : Int)-(((finListing c).elements.filter (fun a => up a && !allowed a)).length : Int) ∧
        0≤(counts.2.1 : Int)-(((finListing c).elements.filter (fun a => !up a && !allowed a)).length : Int) ∧
        (counts.2.1 : Int)-(((finListing c).elements.filter (fun a => !up a && !allowed a)).length : Int)≤
          (c : Int)-((counts.2.2.1+counts.2.2.2 : Nat) : Int)-(((finListing c).elements.filter (fun a => !up a && !allowed a)).length : Int)) ↔
        nativePortalAllocationCheck (finListing c) allowed up counts.2.2.2 counts.2.1=true := by
      rw [bounds]
      omega
    by_cases portal : nativePortalAllocationCheck (finListing c) allowed up counts.2.2.2 counts.2.1=true
    · rw [ite_eq_left (guards.mpr portal),ite_eq_left portal]
      have valid := bounds.mp portal
      simp only [layerRefinedProductionPortalMultiplicity,exits,fin_listing_length,
        valid.1,valid.2.2.1,ite_true,Int.toNat_sub]
    · rw [ite_eq_right (fun h => portal (guards.mp h)),ite_eq_right portal]
  · rw [ite_eq_right exits,ite_eq_right exits]

/-- Literal source order: category groups, then every exit mask of the required
population, then every signed cell row. Distinct masks remain physical masks. -/
noncomputable def markedTowerRefinedSourceSolveRows (c physical allowed : Nat) (present : Bool) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey :=
  (markedTowerRefinedSourceCountListing c).elements.flatMap (fun counts =>
    (((computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)).elements.filter
      (fun up => decide (((finListing c).elements.filter up).length=counts.val.2.2.1+counts.val.2.2.2))).flatMap
        (fun up => if markedTowerRefinedSourceSignedMaskFactor (fun i => allowed.testBit i.val) up counts.val=0 then []
          else weightedTableScale
          (markedTowerRefinedSourceSignedMaskFactor (fun i => allowed.testBit i.val) up counts.val)
          (weightedTablePushforward (fun output =>
            (output.1.1,markedTowerLevelLiteralPackedMask (List.ofFn up),output.1.2.1,output.1.2.2,output.2))
            (markedTowerRefinedSourceGroupCell c physical present counts.val)))))

/-- Whole raw row stream before dictionary coalescing, using the existing
independent native representative/portal/output execution. -/
def markedTowerRefinedGeneratedSolveRows (c physical allowed : Nat) (present : Bool) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey :=
  (computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)).elements.flatMap
    (fun up => weightedTablePushforward (markedTowerRefinedAssemblyOutputRawKey present up)
      (markedTowerRefinedGeneratedOutputTable (fun i => allowed.testBit i.val) up physical present))

/-- Reordering every actual mask/shape row into the literal source's
four-count/mask/cell schedule preserves ALL signed raw observations, at all
orders. This is a complete row-stream equality, not a finite-prefix check. -/
theorem marked_tower_refined_native_ENTIRE_solve_row_execution
    (c physical allowed : Nat) (present : Bool) (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerRefinedSourceSolveRows c physical allowed present) observe=
      weightedTableObservation (markedTowerRefinedGeneratedSolveRows c physical allowed present) observe := by
  rw [markedTowerRefinedGeneratedSolveRows,marked_tower_source_table_ENTIRE_flatMap_observation]
  have masks := congrArg List.sum (List.map_congr_left
    (l := (computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)).elements)
    (fun up _ => (weighted_table_pushforward_observation _ _ observe).trans
      (marked_tower_refined_native_ENTIRE_mask_rows_execution (fun i => allowed.testBit i.val) up physical present observe).symm))
  refine Eq.trans ?_ masks.symm
  rw [markedTowerRefinedSourceSolveRows,marked_tower_source_table_ENTIRE_flatMap_observation]
  simp only [marked_tower_refined_native_ENTIRE_signed_source_mask_factor]
  have swapped := sum_map_exchange_integer
    (computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)).elements
    (markedTowerRefinedSourceCountListing c).elements
    (fun up counts => markedTowerRefinedSourceMaskFactor (fun i => allowed.testBit i.val) up counts.val*
      weightedTableObservation (markedTowerRefinedSourceGroupCell c physical present counts.val)
        (fun output => observe (output.1.1,markedTowerLevelLiteralPackedMask (List.ofFn up),
          output.1.2.1,output.1.2.2,output.2)))
  have expandMasks : ∀ up : Fin c → Bool,
      weightedTableObservation (markedTowerRefinedSourceMaskRows physical present (fun i => allowed.testBit i.val) up) observe=
        ((markedTowerRefinedSourceCountListing c).elements.map (fun counts =>
          markedTowerRefinedSourceMaskFactor (fun i => allowed.testBit i.val) up counts.val*
            weightedTableObservation (markedTowerRefinedSourceGroupCell c physical present counts.val)
              (fun output => observe (output.1.1,markedTowerLevelLiteralPackedMask (List.ofFn up),
                output.1.2.1,output.1.2.2,output.2)))).sum := by
    intro up
    rw [markedTowerRefinedSourceMaskRows,marked_tower_source_table_ENTIRE_flatMap_observation]
    apply congrArg List.sum
    apply List.map_congr_left
    intro counts _
    rw [weighted_table_scale_observation,weighted_table_pushforward_observation]
  refine Eq.trans ?_ (swapped.symm.trans (congrArg List.sum (List.map_congr_left (fun up _ => (expandMasks up).symm))))
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  rw [marked_tower_source_table_ENTIRE_flatMap_observation]
  rw [filtered_weighted_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro up _
  by_cases exits : ((finListing c).elements.filter up).length=counts.val.2.2.1+counts.val.2.2.2
  · rw [ite_eq_left exits]
    by_cases zero : markedTowerRefinedSourceMaskFactor (fun i : Fin c => allowed.testBit i.val) up counts.val=0
    · rw [ite_eq_left zero]
      change 0=_
      rw [zero,Int.zero_mul]
    · rw [ite_eq_right zero,weighted_table_scale_observation,weighted_table_pushforward_observation]
  · rw [ite_eq_right exits]
    rw [markedTowerRefinedSourceMaskFactor,ite_eq_right exits,Int.zero_mul]


/-- The literal per-shape divmod assertion follows from the free action on
actual four-colored labelings; the recursive native denominator is positive. -/
theorem marked_tower_refined_native_ENTIRE_shape_label_divmod
    (size : Nat) (code : LayerFocusShapeCode) (generated : code∈layerFocusShapeCodes size) :
    0<layerFocusShapeAutomorphismWeight code ∧
      layerFocusShapeFactorialNumerator code % layerFocusShapeAutomorphismWeight code=0 ∧
      layerFocusShapeFactorialNumerator code / layerFocusShapeAutomorphismWeight code=
        layerFocusShapeNativeLabelMultiplicity code := by
  have divides := colored_subgroup_factorial_divisibility (layerFocusShapeVertexListing code)
    focusChartClassListing (focusChartTag (layerFocusShapeForest code)) (focusChartTag (layerFocusShapeForest code))
    ⟨LabelIso.identity _,fun _ => rfl⟩ (focusForestAutomorphismSubgroup (layerFocusShapeForest code))
  rw [focus_grafted_automorphism_count,←layer_focus_shape_native_grafted_automorphism_count size code generated,
    ←layer_focus_shape_factorial_numerator] at divides
  exact ⟨layer_focus_shape_automorphism_weight_positive size code generated,Nat.mod_eq_zero_of_dvd divides,rfl⟩

/-- Source dictionary value semantics: merge every row collision after the
literal zero-allocation-factor skip. Emitted cell weights remain signed. -/
noncomputable def markedTowerRefinedSourceSolveTable (c physical allowed : Nat) (present : Bool) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey :=
  weightedTableCoalesce (markedTowerRefinedSourceSolveRows c physical allowed present)

/-- Both the grouped cell dictionary and whole source output have unique keys.
The observation proof above does not rely on this representation property. -/
theorem marked_tower_refined_native_ENTIRE_source_dictionary_unique
    (c physical allowed : Nat) (present : Bool) (counts : MarkedTowerRefinedSourceFourCounts) :
    ((markedTowerRefinedSourceGroupCell c physical present counts).map Prod.fst).Nodup ∧
      ((markedTowerRefinedSourceSolveTable c physical allowed present).map Prod.fst).Nodup :=
  ⟨marked_tower_source_table_coalesce_ENTIRE_unique _,marked_tower_source_table_coalesce_ENTIRE_unique _⟩

/-- ENTIRE literal signed grouped source execution versus all actual native
physical row streams, after genuine collision-merging dictionary writes. -/
theorem marked_tower_refined_native_ENTIRE_source_dictionary_execution
    (c physical allowed : Nat) (present : Bool) (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerRefinedSourceSolveTable c physical allowed present) observe=
      weightedTableObservation (markedTowerRefinedGeneratedSolveRows c physical allowed present) observe :=
  (weighted_table_coalesce_observation _ observe).trans
    (marked_tower_refined_native_ENTIRE_solve_row_execution c physical allowed present observe)

theorem marked_tower_refined_native_ENTIRE_source_dictionary_each_raw_key
    (c physical allowed : Nat) (present : Bool) (wanted : MarkedTowerRefinedAssemblyRawKey) :
    weightedTableLookup (markedTowerRefinedSourceSolveTable c physical allowed present) wanted=
      weightedTableLookup (markedTowerRefinedGeneratedSolveRows c physical allowed present) wanted :=
  marked_tower_refined_native_ENTIRE_source_dictionary_execution c physical allowed present _

/-- Independent actual fixed-focus physical assemblies and escape choices,
encoded with the single real virtual-return contribution restored. -/
noncomputable def markedTowerRefinedNativeFullPhysicalFocusTable {c f : Nat}
    (forest : RootedFocusForest (Fin c)) (ret : Option (Fin f)) :
    FiniteWeightedTable LayerRefinedProductionOutputKey :=
  (fixedFocusLevelAssemblyListing (finListing c) (finListing f) forest (fun _ => True) ret).elements.flatMap
    (fun assembly => (levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val.val ret).elements.map
      (fun escape => ((levelAssemblyPlainKey (finListing c) (finListing f) assembly.val.val ret,
        layerRefinedProductionFullTerminalClasses
          (layerRefinedProductionRootCache (Fin c) (f-bitValue ret.isSome) ret.isSome)
          (markedTowerRefinedWordClasses (markedTowerAssemblyPhysicalRefinedWord
            (finListing c) (finListing f) assembly.val.val ret escape))),1)))

theorem marked_tower_refined_native_ENTIRE_full_physical_focus_queries
    {c f : Nat} (forest : RootedFocusForest (Fin c)) (ret : Option (Fin f))
    (key : Nat×Nat×Bool) (histogram : LayerRefinedProductionClasses) :
    weightedTableObservation (layerRefinedProductionPrunedMemoRootTable (finListing c) forest.val
      (f-bitValue ret.isSome) ret.isSome) (layerRefinedProductionEncodedOutputTest key histogram)=
      weightedTableObservation (markedTowerRefinedNativeFullPhysicalFocusTable forest ret)
        (layerRefinedProductionEncodedOutputTest key histogram) := by
  have actual := layer_refined_production_encoded_full_fixed_focus (finListing c) (finListing f) forest
    (fun _ => True) ret (fun _ absent => False.elim (absent True.intro)) key histogram
  rw [fin_listing_length] at actual
  refine actual.trans ?_
  rw [markedTowerRefinedNativeFullPhysicalFocusTable,marked_tower_source_table_ENTIRE_flatMap_observation]
  unfold fixedFocusAssemblyFullRefinedTable fixedFocusAssemblyFullRefinedWeight
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  have hist : ∀ escape : LevelFreeEscapeBits (finListing c) (finListing f) assembly.val.val ret,
      layerRefinedProductionClassHistogram (layerRefinedProductionFullTerminalClasses
        (layerRefinedProductionRootCache (Fin c) (f-bitValue ret.isSome) ret.isSome)
        (markedTowerRefinedWordClasses (markedTowerAssemblyPhysicalRefinedWord
          (finListing c) (finListing f) assembly.val.val ret escape)))=
        levelAssemblyFullHistogram (finListing c) (finListing f) assembly.val.val ret escape := by
    intro escape
    rw [layer_refined_production_full_terminal_histogram,layer_refined_production_root_return_histogram]
    funext tag
    rw [marked_tower_refined_word_ENTIRE_histogram,marked_tower_assembly_refined_word_ENTIRE_histogram]
    exact (congrFun (level_assembly_full_physical_histogram (finListing c) (finListing f) (fun _ => True)
      ret assembly.val escape) tag).symm
  unfold weightedTableObservation
  rw [List.map_map]
  simp only [Function.comp_def,Int.one_mul,layer_refined_production_encoded_output_test,
    layerRefinedProductionOutputTest,hist]
  by_cases plain : levelAssemblyPlainKey (finListing c) (finListing f) assembly.val.val ret=key
  · simp only [plain,ite_true,levelAssemblyFullRefinedWeight]
  · rw [ite_eq_right plain]
    simp only [plain,ite_false]
    exact (sum_map_zero_integer _).symm

/-- Physical-word consumers of the actual memo table have the independent
fixed-focus graph/escape census, without assuming virtual-return row support. -/
theorem marked_tower_refined_native_ENTIRE_physical_focus_observation
    {c f : Nat} (forest : RootedFocusForest (Fin c)) (ret : Option (Fin f))
    (consume : ((Nat×Nat×Bool)×List (Nat×Bool)) → Int) :
    weightedTableObservation (layerRefinedProductionPrunedMemoRootTable (finListing c) forest.val
      (f-bitValue ret.isSome) ret.isSome)
      (fun output => consume (output.1,markedTowerRefinedPhysicalOutputWord ret.isSome output.2))=
      ((fixedFocusLevelAssemblyListing (finListing c) (finListing f) forest (fun _ => True) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val.val ret).elements.map
          (fun escape => consume (levelAssemblyPlainKey (finListing c) (finListing f) assembly.val.val ret,
            markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) assembly.val.val ret escape))).sum)).sum := by
  have whole := marked_tower_refined_native_ENTIRE_full_query_observation_ext _ _
    (marked_tower_refined_native_ENTIRE_full_physical_focus_queries forest ret)
    (fun output => consume (output.1,markedTowerRefinedPhysicalOutputWord ret.isSome output.2))
    (fun a b plain hist => congrArg consume (Prod.ext plain
      (marked_tower_refined_native_ENTIRE_physical_word_histogram_ext ret.isSome a.2 b.2 hist)))
  refine whole.trans ?_
  rw [markedTowerRefinedNativeFullPhysicalFocusTable,marked_tower_source_table_ENTIRE_flatMap_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  unfold weightedTableObservation
  rw [List.map_map]
  simp only [Function.comp_def,Int.one_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro escape _
  apply congrArg (fun word => consume (levelAssemblyPlainKey (finListing c) (finListing f) assembly.val.val ret,word))
  exact marked_tower_refined_output_ENTIRE_physical_word (f-bitValue ret.isSome) ret.isSome _ _
    (marked_tower_assembly_refined_word_ENTIRE_sorted _ _ _ _ _) rfl

/-- Restoration/removal of the actual single virtual return is exact for
EVERY sorted physical word query. Unsorted raw tuples have zero coefficient. -/
theorem marked_tower_refined_native_ENTIRE_physical_focus_word_query
    {c f : Nat} (forest : RootedFocusForest (Fin c)) (ret : Option (Fin f))
    (key : Nat×Nat×Bool) (word : List (Nat×Bool)) :
    weightedTableObservation (layerRefinedProductionPrunedMemoRootTable (finListing c) forest.val
      (f-bitValue ret.isSome) ret.isSome)
      (fun output => if output.1=key ∧ markedTowerRefinedPhysicalOutputWord ret.isSome output.2=word then 1 else 0)=
    if word.mergeSort markedTowerLevelRawChildLE=word then
      weightedTableObservation (layerRefinedProductionPrunedMemoRootTable (finListing c) forest.val
        (f-bitValue ret.isSome) ret.isSome)
        (layerRefinedProductionEncodedOutputTest key (layerRefinedProductionFullTerminalClasses
          (layerRefinedProductionRootCache (Fin c) (f-bitValue ret.isSome) ret.isSome) (markedTowerRefinedWordClasses word)))
    else 0 := by
  have observation := marked_tower_refined_native_ENTIRE_physical_focus_observation forest ret
    (fun output => if output.1=key ∧ output.2=word then 1 else 0)
  refine observation.trans ?_
  by_cases sorted : word.mergeSort markedTowerLevelRawChildLE=word
  · rw [ite_eq_left sorted]
    rw [marked_tower_refined_native_ENTIRE_full_physical_focus_queries forest ret key
      (layerRefinedProductionFullTerminalClasses
        (layerRefinedProductionRootCache (Fin c) (f-bitValue ret.isSome) ret.isSome) (markedTowerRefinedWordClasses word))]
    rw [markedTowerRefinedNativeFullPhysicalFocusTable,marked_tower_source_table_ENTIRE_flatMap_observation]
    apply congrArg List.sum
    apply List.map_congr_left
    intro assembly _
    unfold weightedTableObservation
    rw [List.map_map]
    simp only [Function.comp_def,Int.one_mul]
    apply congrArg List.sum
    apply List.map_congr_left
    intro escape _
    let actual := markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) assembly.val.val ret escape
    have hist : layerRefinedProductionHistogramEqual
        (layerRefinedProductionFullTerminalClasses
          (layerRefinedProductionRootCache (Fin c) (f-bitValue ret.isSome) ret.isSome) (markedTowerRefinedWordClasses actual))
        (layerRefinedProductionFullTerminalClasses
          (layerRefinedProductionRootCache (Fin c) (f-bitValue ret.isSome) ret.isSome) (markedTowerRefinedWordClasses word))=true ↔ actual=word := by
      constructor
      · intro equal
        have full := (layer_refined_production_histogram_equal_iff _ _).mp equal
        have decode := marked_tower_refined_output_ENTIRE_physical_word (f-bitValue ret.isSome) ret.isSome _ word sorted full
        have own := marked_tower_refined_output_ENTIRE_physical_word (f-bitValue ret.isSome) ret.isSome _ actual
          (marked_tower_assembly_refined_word_ENTIRE_sorted _ _ _ _ _) rfl
        exact own.symm.trans decode
      · intro same
        subst word
        exact (layer_refined_production_histogram_equal_iff _ _).mpr rfl
    dsimp only [actual] at hist
    simp only [layerRefinedProductionEncodedOutputTest]
    by_cases plain : levelAssemblyPlainKey (finListing c) (finListing f) assembly.val.val ret=key <;> simp [plain,hist]
  · rw [ite_eq_right sorted]
    refine Eq.trans ?_ (sum_map_zero_integer
      (fixedFocusLevelAssemblyListing (finListing c) (finListing f) forest (fun _ => True) ret).elements)
    apply congrArg List.sum
    apply List.map_congr_left
    intro assembly _
    refine Eq.trans ?_ (sum_map_zero_integer
      (levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val.val ret).elements)
    apply congrArg List.sum
    apply List.map_congr_left
    intro escape _
    have different : markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) assembly.val.val ret escape≠word := by
      intro equal
      exact sorted (equal ▸ marked_tower_assembly_refined_word_ENTIRE_sorted _ _ _ _ _)
    simp only [different,and_false,ite_false]

/-- Full-word coefficient representation, with no supplied row-support or
virtual-return premise. -/
def MarkedTowerRefinedPhysicalWordQueries (c physical : Nat) (present : Bool)
    (table : FiniteWeightedTable LayerRefinedProductionOutputKey) : Prop :=
  ∀ (key : Nat×Nat×Bool) (word : List (Nat×Bool)),
    weightedTableObservation table (fun output =>
      if output.1=key ∧ markedTowerRefinedPhysicalOutputWord present output.2=word then 1 else 0)=
    if word.mergeSort markedTowerLevelRawChildLE=word then
      weightedTableObservation table (layerRefinedProductionEncodedOutputTest key
        (layerRefinedProductionFullTerminalClasses
          (layerRefinedProductionRootCache (Fin c) physical present) (markedTowerRefinedWordClasses word))) else 0

theorem marked_tower_refined_native_ENTIRE_empty_word_queries (c physical : Nat) (present : Bool) :
    MarkedTowerRefinedPhysicalWordQueries c physical present [] := by
  intro key word
  simp only [weightedTableObservation,List.map_nil,List.sum_nil,ite_self]

theorem marked_tower_refined_native_ENTIRE_scale_word_queries
    (c physical : Nat) (present : Bool) (coefficient : Int)
    (table : FiniteWeightedTable LayerRefinedProductionOutputKey)
    (correct : MarkedTowerRefinedPhysicalWordQueries c physical present table) :
    MarkedTowerRefinedPhysicalWordQueries c physical present (weightedTableScale coefficient table) := by
  intro key word
  simp only [weighted_table_scale_observation]
  rw [correct key word]
  by_cases sorted : word.mergeSort markedTowerLevelRawChildLE=word <;>
    simp only [sorted,ite_true,ite_false,Int.mul_zero]

theorem marked_tower_refined_native_ENTIRE_root_word_queries
    {c : Nat} (forest : RootedFocusForest (Fin c)) (physical : Nat) (present : Bool) :
    MarkedTowerRefinedPhysicalWordQueries c physical present
      (layerRefinedProductionPrunedMemoRootTable (finListing c) forest.val physical present) := by
  intro key word
  cases present with
  | false =>
    simpa only [Option.isSome_none,bitValue,Nat.sub_zero] using
      (marked_tower_refined_native_ENTIRE_physical_focus_word_query (f := physical) forest none key word)
  | true =>
    simpa only [Option.isSome_some,bitValue,Nat.add_sub_cancel] using
      (marked_tower_refined_native_ENTIRE_physical_focus_word_query (f := physical+1) forest
        (some (0 : Fin (physical+1))) key word)

theorem marked_tower_refined_native_ENTIRE_masked_word_queries
    {c : Nat} (forest : RootedFocusForest (Fin c)) (allowed up : Fin c → Bool)
    (physical : Nat) (present : Bool) :
    MarkedTowerRefinedPhysicalWordQueries c physical present
      (markedTowerRefinedMaskedOutputTable forest.val allowed up physical present) := by
  unfold markedTowerRefinedMaskedOutputTable
  split
  · split
    · exact marked_tower_refined_native_ENTIRE_root_word_queries forest physical present
    · exact marked_tower_refined_native_ENTIRE_empty_word_queries c physical present
  · exact marked_tower_refined_native_ENTIRE_empty_word_queries c physical present

theorem marked_tower_refined_native_ENTIRE_allocated_shape_word_queries
    {c : Nat} (code : LayerFocusShapeCode) (tag : Fin c → Bool×Bool) (allowed up : Fin c → Bool)
    (physical : Nat) (present : Bool) :
    MarkedTowerRefinedPhysicalWordQueries c physical present
      (markedTowerRefinedAllocatedShapeOutputTable code tag allowed up physical present) := by
  unfold markedTowerRefinedAllocatedShapeOutputTable
  split
  · exact marked_tower_refined_native_ENTIRE_empty_word_queries c physical present
  · rename_i representative _
    exact marked_tower_refined_native_ENTIRE_scale_word_queries c physical present _ _
      (marked_tower_refined_native_ENTIRE_masked_word_queries representative.val allowed up physical present)

theorem marked_tower_refined_native_ENTIRE_allocated_portal_word_queries
    {c : Nat} (code : LayerFocusShapeCode) (allowed up : Fin c → Bool) (physical : Nat) (present : Bool) :
    MarkedTowerRefinedPhysicalWordQueries c physical present
      (markedTowerRefinedAllocatedPortalOutputTable code allowed up physical present) := by
  unfold markedTowerRefinedAllocatedPortalOutputTable
  dsimp only
  split
  · exact marked_tower_refined_native_ENTIRE_scale_word_queries c physical present _ _
      (marked_tower_refined_native_ENTIRE_allocated_shape_word_queries code _ allowed up physical present)
  · exact marked_tower_refined_native_ENTIRE_empty_word_queries c physical present

/-- The entire actual generated forest/portal/memo stream has the physical
raw-key representation, including every sorted word and absent unsorted key. -/
theorem marked_tower_refined_native_ENTIRE_generated_word_queries
    {c : Nat} (allowed up : Fin c → Bool) (physical : Nat) (present : Bool) :
    MarkedTowerRefinedPhysicalWordQueries c physical present
      (markedTowerRefinedGeneratedOutputTable allowed up physical present) := by
  intro key word
  rw [markedTowerRefinedGeneratedOutputTable,marked_tower_source_table_ENTIRE_flatMap_observation]
  by_cases sorted : word.mergeSort markedTowerLevelRawChildLE=word
  · rw [ite_eq_left sorted,marked_tower_source_table_ENTIRE_flatMap_observation]
    apply congrArg List.sum
    apply List.map_congr_left
    intro code _
    have correct := marked_tower_refined_native_ENTIRE_allocated_portal_word_queries code allowed up physical present key word
    rw [ite_eq_left sorted] at correct
    exact correct
  · rw [ite_eq_right sorted]
    refine Eq.trans ?_ (sum_map_zero_integer (layerFocusShapeCodes (c+1)))
    apply congrArg List.sum
    apply List.map_congr_left
    intro code _
    have correct := marked_tower_refined_native_ENTIRE_allocated_portal_word_queries code allowed up physical present key word
    rw [ite_eq_right sorted] at correct
    exact correct

/-- All native row-stream coefficients equal the protected genuine raw query,
including unsorted keys, repeated word classes and every physical exit mask. -/
theorem marked_tower_refined_native_ENTIRE_generated_solve_raw_query
    (c f allowed : Nat) (present : Bool) (wanted : MarkedTowerRefinedAssemblyRawKey) :
    weightedTableLookup (markedTowerRefinedGeneratedSolveRows c (f-bitValue present) allowed present) wanted=
      markedTowerRefinedAssemblyDPRawQuery c f allowed present wanted := by
  rw [weightedTableLookup,markedTowerRefinedGeneratedSolveRows,marked_tower_source_table_ENTIRE_flatMap_observation]
  unfold markedTowerRefinedAssemblyDPRawQuery
  apply congrArg List.sum
  apply List.map_congr_left
  intro up _
  rw [weighted_table_pushforward_observation]
  by_cases mask : markedTowerLevelLiteralPackedMask (List.ofFn up)=wanted.2.1
  · rw [ite_eq_left mask,Int.mul_one]
    have tests : ∀ output : LayerRefinedProductionOutputKey,
        (@ite Int (markedTowerRefinedAssemblyOutputRawKey present up output=wanted)
          (Classical.propDecidable _) 1 0)=
          (if output.1=(wanted.1,wanted.2.2.1,wanted.2.2.2.1) ∧
            markedTowerRefinedPhysicalOutputWord present output.2=wanted.2.2.2.2 then 1 else 0) := by
      intro output
      simp only [markedTowerRefinedAssemblyOutputRawKey,Prod.ext_iff,mask,true_and,and_assoc]
    have words := marked_tower_refined_native_ENTIRE_generated_word_queries
      (fun i : Fin c => allowed.testBit i.val) up (f-bitValue present) present
      (wanted.1,wanted.2.2.1,wanted.2.2.2.1) wanted.2.2.2.2
    refine (weighted_table_observation_congr
      (markedTowerRefinedGeneratedOutputTable (fun i : Fin c => allowed.testBit i.val) up (f-bitValue present) present)
      _ _ tests).trans (words.trans ?_)
    unfold markedTowerRefinedAssemblyDPWordQuery
    by_cases sorted : wanted.2.2.2.2.mergeSort markedTowerLevelRawChildLE=wanted.2.2.2.2
    · rw [ite_eq_left sorted,ite_eq_left sorted,marked_tower_refined_generated_output_ENTIRE_query]
    · rw [ite_eq_right sorted,ite_eq_right sorted]
  · rw [ite_eq_right mask,Int.mul_zero]
    refine (weighted_table_observation_congr _ _ (fun _ => 0) ?_).trans ?_
    · intro output
      have different : markedTowerRefinedAssemblyOutputRawKey present up output≠wanted := by
        intro equal
        exact mask (congrArg (fun key => key.2.1) equal)
      rw [ite_eq_right different]
    · unfold weightedTableObservation
      simp only [Int.mul_zero]
      exact sum_map_zero_integer _

/-- ENTIRE literal source grouped DP/exit-mask/binomial/raw-word dictionary
joins the actual native AssemblyNativeRawTable at EVERY key and arbitrary
signed observation. No graph population supplies the source evaluator. -/
theorem marked_tower_refined_native_ENTIRE_source_native_dictionary
    (c f allowed : Nat) (present : Bool) (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerRefinedSourceSolveTable c (f-bitValue present) allowed present) observe=
      weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable c f allowed present) observe := by
  apply weighted_table_lookup_observation_ext
  intro wanted
  rw [marked_tower_refined_native_ENTIRE_source_dictionary_each_raw_key,
    marked_tower_refined_native_ENTIRE_generated_solve_raw_query,
    marked_tower_refined_assembly_native_raw_ENTIRE_lookup]

/-- Every original physical assembly and free-escape choice is counted by the
literal source row execution, retaining its ENTIRE physical output word. -/
theorem marked_tower_refined_native_ENTIRE_source_original_physical_census
    (c f allowed : Nat) (ret : Option (Fin f)) (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerRefinedSourceSolveTable c (f-bitValue ret.isSome) allowed ret.isSome) observe=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => observe (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape))).sum)).sum :=
  (marked_tower_refined_native_ENTIRE_source_native_dictionary c f allowed ret.isSome observe).trans
    (marked_tower_refined_assembly_native_raw_ENTIRE_original_observation c f allowed ret observe)

end ReducibleFlow.Formal


-- FR588: direct grouped-source FF level/M/R execution in the actual FF/TT caller.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual exact-multiset DP miss executes the grouped shape/mask/word rows.
A hit returns the stored dictionary verbatim; no native query materialization
or reconstruction supplies the miss evaluator. -/
noncomputable def markedTowerRefinedSourceFFDPCached {K V : Type} (key : MarkedTowerAssemblyCacheKey)
    (cache : MarkedTowerRefinedFFContext K V) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedFFContext K V :=
  match markedTowerNamespaceFind markedTowerRefinedFFDPSelect key cache.dictionary with
  | some table => (table,cache)
  | none =>
    let table := markedTowerRefinedSourceSolveTable key.1 (key.2.1-bitValue key.2.2.2) key.2.2.1 key.2.2.2
    (table,markedTowerRefinedFFStoreDP key table cache)

theorem marked_tower_refined_source_FF_ENTIRE_DP_dictionary
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedFFContext K V)
    (valid : MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView cache)) :
    let run := markedTowerRefinedSourceFFDPCached key cache
    MarkedTowerRefinedAssemblyTableCorrect key run.1 ∧
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView run.2) ∧
      markedTowerRefinedFFForeignView run.2=markedTowerRefinedFFForeignView cache := by
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedFFDPSelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerRefinedFFDPSelect key cache.dictionary with
  | some table =>
    have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.2.2.2 table (lookup.symm.trans found)
    simp only [markedTowerRefinedSourceFFDPCached,found]
    exact ⟨hit,valid,trivial⟩
  | none =>
    let table := markedTowerRefinedSourceSolveTable key.1 (key.2.1-bitValue key.2.2.2) key.2.2.1 key.2.2.2
    have correct : MarkedTowerRefinedAssemblyTableCorrect key table :=
      marked_tower_refined_native_ENTIRE_source_native_dictionary key.1 key.2.1 key.2.2.1 key.2.2.2
    have assigned := marked_tower_refined_FF_ENTIRE_dp_assignment key table cache
    simp only [markedTowerRefinedSourceFFDPCached,found]
    refine ⟨correct,?_,assigned.2⟩
    rw [assigned.1]
    exact ⟨valid.1,valid.2.1,valid.2.2.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.2.2.2 correct⟩

/-- dasm uses the same complete FF state as source dptree. The explicit
external table is a separate input; decoding/getter/I/O are not presumed. -/
noncomputable def markedTowerRefinedSourceFFAssemblyRawCached {K V : Type}
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedFFContext K V) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedFFContext K V :=
  match markedTowerNamespaceFind markedTowerRefinedFFAssemblySelect key cache.dictionary with
  | some table => (table,cache)
  | none =>
    match disk key with
    | some table => (table,markedTowerRefinedFFStoreAssembly key table cache)
    | none =>
      let run := markedTowerRefinedSourceFFDPCached key cache
      let table := weightedTableRemoveZeros run.1
      (table,markedTowerRefinedFFStoreAssembly key table run.2)

theorem marked_tower_refined_source_FF_ENTIRE_assembly_dictionary
    {K V : Type}
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (diskCorrect : ∀ key table,disk key=some table → MarkedTowerRefinedAssemblyTableCorrect key table)
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedFFContext K V)
    (valid : MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView cache)) :
    let run := markedTowerRefinedSourceFFAssemblyRawCached disk key cache
    MarkedTowerRefinedAssemblyTableCorrect key run.1 ∧
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView run.2) ∧
      markedTowerRefinedFFForeignView run.2=markedTowerRefinedFFForeignView cache := by
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedFFAssemblySelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerRefinedFFAssemblySelect key cache.dictionary with
  | some table =>
    have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.2.2.1 table (lookup.symm.trans found)
    simp only [markedTowerRefinedSourceFFAssemblyRawCached,found]
    exact ⟨hit,valid,trivial⟩
  | none =>
    cases external : disk key with
    | some table =>
      have correct := diskCorrect key table external
      have assigned := marked_tower_refined_FF_ENTIRE_assembly_assignment key table cache
      simp only [markedTowerRefinedSourceFFAssemblyRawCached,found,external]
      refine ⟨correct,?_,assigned.2⟩
      rw [assigned.1]
      exact ⟨valid.1,valid.2.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.2.2.1 correct,valid.2.2.2⟩
    | none =>
      have run := marked_tower_refined_source_FF_ENTIRE_DP_dictionary key cache valid
      let rows := weightedTableRemoveZeros (markedTowerRefinedSourceFFDPCached key cache).1
      have correct : MarkedTowerRefinedAssemblyTableCorrect key rows := by
        intro observe
        rw [weighted_table_remove_zeros_observation]
        exact run.1 observe
      have assigned := marked_tower_refined_FF_ENTIRE_assembly_assignment key rows (markedTowerRefinedSourceFFDPCached key cache).2
      simp only [markedTowerRefinedSourceFFAssemblyRawCached,found,external]
      refine ⟨correct,?_,assigned.2.trans run.2.2⟩
      rw [assigned.1]
      exact ⟨run.2.1.1,run.2.1.2.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ run.2.1.2.2.1 correct,run.2.1.2.2.2⟩

noncomputable def markedTowerRefinedSourceFFLevelAssemblyCached {K V : Type}
    (rows : List LevelSlotSignature) (size : Nat) (present : Bool) :
    MarkedTowerRefinedFFContext K V → FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedFFContext K V :=
  markedTowerRefinedSourceFFAssemblyRawCached (fun _ => none) (rows.length,size,(markedTowerLevelLiteralMaskPair rows).1,present)

theorem marked_tower_refined_source_FF_ENTIRE_level_assembly_dictionary
    {K V : Type} (rows : List LevelSlotSignature) (size : Nat) (present : Bool)
    (cache : MarkedTowerRefinedFFContext K V)
    (valid : MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView cache)) :
    let run := markedTowerRefinedSourceFFLevelAssemblyCached rows size present cache
    (∀ observe,weightedTableObservation run.1 observe=
      weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable rows.length size
        (markedTowerLevelLiteralMaskPair rows).1 present) observe) ∧
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView run.2) ∧
      markedTowerRefinedFFForeignView run.2=markedTowerRefinedFFForeignView cache :=
  marked_tower_refined_source_FF_ENTIRE_assembly_dictionary (fun _ => none)
    (by intro _ _ absent; cases absent) _ cache valid

/-- Mapped LRU is shared with the actual FF state and recurses through the
supplied actual child query; it never reconstructs a native assembly table. -/
theorem marked_tower_refined_source_FF_ENTIRE_mapped_dictionary
    {K V : Type} (bound : Nat) (query : MarkedTowerRefinedFFLevelQuery K V)
    (childCorrect : ∀ size,size<bound → ∀ mu chi present cache,
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView cache) →
      MarkedTowerRefinedLevelTableCorrect (size,mu,chi,present) (query size mu chi present cache).1 ∧
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView (query size mu chi present cache).2) ∧
      markedTowerRefinedFFForeignView (query size mu chi present cache).2=markedTowerRefinedFFForeignView cache)
    (signature : LevelSlotSignature) (smaller : signature.size-1<bound)
    (cache : MarkedTowerRefinedFFContext K V)
    (valid : MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView cache)) :
    let run := markedTowerRefinedFFMappedCached query signature cache
    MarkedTowerRefinedMappedTableCorrect signature run.1 ∧
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView run.2) ∧
      markedTowerRefinedFFForeignView run.2=markedTowerRefinedFFForeignView cache := by
  cases found : markedTowerSourceMemoFind signature cache.mapped with
  | some table =>
    have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.2.1 table found
    simp only [markedTowerRefinedFFMappedCached,found]
    exact ⟨hit,valid,trivial⟩
  | none =>
    have child := childCorrect (signature.size-1) smaller (levelSlotRecursiveMarkBudget signature)
      (levelSlotRecursiveChildBudget signature) signature.absorbed cache valid
    have correct : MarkedTowerRefinedMappedTableCorrect signature
        (markedTowerRefinedMappedSlotRun signature.rootColor
          (query (signature.size-1) (levelSlotRecursiveMarkBudget signature)
            (levelSlotRecursiveChildBudget signature) signature.absorbed cache).1) :=
      marked_tower_source_table_coalesce_ENTIRE_permutation _ _ (child.1.flatMap_right _)
    simp only [markedTowerRefinedFFMappedCached,found]
    refine ⟨correct,?_,child.2.2⟩
    exact ⟨child.2.1.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ child.2.1.2.1 correct,child.2.1.2.2⟩

/-- Direct dlvl recursion executes grouped signed source DP rows on every
assembly miss at every child level, retaining the complete actual FF state. -/
noncomputable def markedTowerRefinedSourceFFLevelFuel {K V : Type} : Nat → MarkedTowerRefinedFFLevelQuery K V
  | 0,size,mu,chi,present,cache =>
    ((markedTowerNamespaceFind markedTowerRefinedFFLevelSelect (size,mu,chi,present) cache.dictionary).getD [],cache)
  | fuel+1,size,mu,chi,present,cache =>
    match markedTowerNamespaceFind markedTowerRefinedFFLevelSelect (size,mu,chi,present) cache.dictionary with
    | some table => (table,cache)
    | none =>
      let run := markedTowerRefinedCachedMiss
        (markedTowerRefinedFFMappedCached (markedTowerRefinedSourceFFLevelFuel fuel))
        markedTowerRefinedSourceFFLevelAssemblyCached size mu chi present cache
      (run.1,markedTowerRefinedFFStoreLevel (size,mu,chi,present) run.1 run.2)

theorem marked_tower_refined_source_FF_ENTIRE_level_fuel_dictionary
    {K V : Type} (fuel size mu chi : Nat) (present : Bool) (enough : size<fuel)
    (cache : MarkedTowerRefinedFFContext K V)
    (valid : MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView cache)) :
    let run := markedTowerRefinedSourceFFLevelFuel fuel size mu chi present cache
    MarkedTowerRefinedLevelTableCorrect (size,mu,chi,present) run.1 ∧
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView run.2) ∧
      markedTowerRefinedFFForeignView run.2=markedTowerRefinedFFForeignView cache := by
  induction fuel generalizing size mu chi present cache with
  | zero => omega
  | succ fuel ih =>
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedFFLevelSelect (size,mu,chi,present) cache.dictionary
    cases found : markedTowerNamespaceFind markedTowerRefinedFFLevelSelect (size,mu,chi,present) cache.dictionary with
    | some table =>
      have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.1 table (lookup.symm.trans found)
      simp only [markedTowerRefinedSourceFFLevelFuel,found]
      exact ⟨hit,valid,trivial⟩
    | none =>
      have smaller : ∀ child,child<size → ∀ m x returned (current : MarkedTowerRefinedFFContext K V),
          MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView current) →
          MarkedTowerRefinedLevelTableCorrect (child,m,x,returned)
            (markedTowerRefinedSourceFFLevelFuel fuel child m x returned current).1 ∧
          MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView
            (markedTowerRefinedSourceFFLevelFuel fuel child m x returned current).2) ∧
          markedTowerRefinedFFForeignView (markedTowerRefinedSourceFFLevelFuel fuel child m x returned current).2=
            markedTowerRefinedFFForeignView current := by
        intro child small m x returned current models
        exact ih child m x returned (by omega) current models
      let models := fun current : MarkedTowerRefinedFFContext K V =>
        MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView current) ∧
          markedTowerRefinedFFForeignView current=markedTowerRefinedFFForeignView cache
      have slots : ∀ signature,0<signature.size → signature.size-1<size → ∀ current,models current →
          (∀ observe,weightedTableObservation
            (markedTowerRefinedFFMappedCached (markedTowerRefinedSourceFFLevelFuel fuel) signature current).1 observe=
            weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature) observe) ∧
          ((markedTowerRefinedFFMappedCached (markedTowerRefinedSourceFFLevelFuel fuel) signature current).1=[] ↔
            markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧
          models (markedTowerRefinedFFMappedCached (markedTowerRefinedSourceFFLevelFuel fuel) signature current).2 := by
        intro signature _ small current good
        have run := marked_tower_refined_source_FF_ENTIRE_mapped_dictionary size
          (markedTowerRefinedSourceFFLevelFuel fuel) smaller signature small current good.1
        have callback := marked_tower_refined_mapped_dictionary_ENTIRE_callback signature _ run.1
        exact ⟨callback.1,callback.2,run.2.1,run.2.2.trans good.2⟩
      have assembly : ∀ rows n returned current,models current →
          (∀ observe,weightedTableObservation (markedTowerRefinedSourceFFLevelAssemblyCached rows n returned current).1 observe=
            weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable rows.length n
              (markedTowerLevelLiteralMaskPair rows).1 returned) observe) ∧
          models (markedTowerRefinedSourceFFLevelAssemblyCached rows n returned current).2 := by
        intro rows n returned current good
        have run := marked_tower_refined_source_FF_ENTIRE_level_assembly_dictionary rows n returned current good.1
        exact ⟨run.1,run.2.1,run.2.2.trans good.2⟩
      have miss := marked_tower_refined_cached_miss_ENTIRE_original_dictionary size models
        (markedTowerRefinedFFMappedCached (markedTowerRefinedSourceFFLevelFuel fuel))
        markedTowerRefinedSourceFFLevelAssemblyCached slots assembly mu chi present cache ⟨valid,rfl⟩
      have assigned := marked_tower_refined_FF_ENTIRE_level_assignment (size,mu,chi,present)
        (markedTowerRefinedCachedMiss (markedTowerRefinedFFMappedCached (markedTowerRefinedSourceFFLevelFuel fuel))
          markedTowerRefinedSourceFFLevelAssemblyCached size mu chi present cache).1
        (markedTowerRefinedCachedMiss (markedTowerRefinedFFMappedCached (markedTowerRefinedSourceFFLevelFuel fuel))
          markedTowerRefinedSourceFFLevelAssemblyCached size mu chi present cache).2
      simp only [markedTowerRefinedSourceFFLevelFuel,found]
      refine ⟨miss.1,?_,assigned.2.trans miss.2.2⟩
      rw [assigned.1]
      exact ⟨marked_tower_source_memo_ENTIRE_store _ _ _ _ miss.2.1.1 miss.1,miss.2.1.2⟩

noncomputable def markedTowerRefinedSourceFFLevelSource {K V : Type} (size mu chi : Nat) (present : Bool) :
    MarkedTowerRefinedFFContext K V → FiniteWeightedTable MarkedTowerRefinedLevelRawKey×MarkedTowerRefinedFFContext K V :=
  markedTowerRefinedSourceFFLevelFuel (size+1) size mu chi present

theorem marked_tower_refined_source_FF_ENTIRE_level_dictionary
    {K V : Type} (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedFFContext K V)
    (valid : MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView cache)) :
    let run := markedTowerRefinedSourceFFLevelSource size mu chi present cache
    MarkedTowerRefinedLevelTableCorrect (size,mu,chi,present) run.1 ∧
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView run.2) ∧
      markedTowerRefinedFFForeignView run.2=markedTowerRefinedFFForeignView cache :=
  marked_tower_refined_source_FF_ENTIRE_level_fuel_dictionary (size+1) size mu chi present
    (Nat.lt_succ_self size) cache valid

universe sourceFFu
/-- All original physical graph fibers now use direct FF cache operations and
actual source shape/mask/binomial rows at EVERY recursive assembly miss. -/
theorem marked_tower_refined_source_FF_ENTIRE_level_original_physical_graph_count
    {C : Type sourceFFu} {K V : Type} {header : C} (vertices : FiniteListing C)
    {marks children : C → Prop} {ret : Option C} (colors : LevelSlotColorSpec header marks children ret)
    (cache : MarkedTowerRefinedFFContext K V)
    (valid : MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView cache)) (wanted : MarkedTowerRefinedLevelRawKey) :
    let run := markedTowerRefinedSourceFFLevelSource (vertices.elements.length-1)
      (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome cache
    weightedTableLookup run.1 wanted=
      (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) ret)
        (fun graph => markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=wanted)⟩ : Int) ∧
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView run.2) ∧
      markedTowerRefinedFFForeignView run.2=markedTowerRefinedFFForeignView cache := by
  have run := marked_tower_refined_source_FF_ENTIRE_level_dictionary (vertices.elements.length-1)
    (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome cache valid
  refine ⟨?_,run.2⟩
  have lookup : weightedTableLookup
      (markedTowerRefinedSourceFFLevelSource (vertices.elements.length-1)
        (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome cache).1 wanted=
      weightedTableLookup (markedTowerRefinedPrunedColdValue (vertices.elements.length-1)
        (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome) wanted := by
    unfold weightedTableLookup
    exact marked_tower_source_table_ENTIRE_permutation_observation _ _ run.1 _
  exact lookup.trans (marked_tower_refined_pruned_cold_value_ENTIRE_physical_graph_count vertices colors wanted)

/-- Source-row recursion retains positive unique final level dictionary rows;
no positivity is imposed on temporary signed assembly tables. -/
theorem marked_tower_refined_source_FF_ENTIRE_level_payload
    {K V : Type} (size mu chi : Nat) (present : Bool) (guard : mu+chi+bitValue present≤size)
    (cache : MarkedTowerRefinedFFContext K V)
    (valid : MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView cache)) :
    let run := markedTowerRefinedSourceFFLevelSource size mu chi present cache
    (∀ entry∈run.1,0<entry.2) ∧ (run.1.map Prod.fst).Nodup ∧
      (∀ key,weightedTableLookup run.1 key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock size mu chi present) key) ∧
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView run.2) ∧
      markedTowerRefinedFFForeignView run.2=markedTowerRefinedFFForeignView cache := by
  have run := marked_tower_refined_source_FF_ENTIRE_level_dictionary size mu chi present cache valid
  have cold := marked_tower_refined_pruned_cold_value_ENTIRE_dictionary size mu chi present guard
  refine ⟨?_,(run.1.map Prod.fst).nodup_iff.mpr cold.2.1,?_,run.2⟩
  · intro entry member
    exact cold.1 entry (run.1.mem_iff.mp member)
  · intro key
    have same : weightedTableLookup (markedTowerRefinedSourceFFLevelSource size mu chi present cache).1 key=
        weightedTableLookup (markedTowerRefinedPrunedColdValue size mu chi present) key := by
      unfold weightedTableLookup
      exact marked_tower_source_table_ENTIRE_permutation_observation _ _ run.1 _
    exact same.trans (cold.2.2 key)

/-- M's mapped-orbit lookup/store retains its FF updates; its miss now descends
through the actual source-row level execution. -/
noncomputable def markedTowerRefinedSourceFFMOrbitCached {K V : Type} (m j sig : Nat)
    (cache : MarkedTowerRefinedFFOrbitContext K V) :
    FiniteWeightedTable MarkedTowerRefinedMOrbitKey×MarkedTowerRefinedFFOrbitContext K V :=
  match markedTowerSourceMemoFind (m,j,sig) cache.dM with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedSourceFFLevelSource m sig j true cache.ff
    let table := markedTowerRefinedOrbitAggregate markedTowerRefinedMOrbitKey run.1
    (table,{cache with ff := run.2,dM := markedTowerSourceMemoStore (m,j,sig) table cache.dM})

/-- Positive physical R adapter; signed raw m=0/level-size -1 is still a
separate required port. Every real assembly miss executes source rows. -/
noncomputable def markedTowerRefinedSourceFFROrbitCached {K V : Type} (m j sig : Nat)
    (cache : MarkedTowerRefinedFFOrbitContext K V) :
    FiniteWeightedTable MarkedTowerRefinedROrbitKey×MarkedTowerRefinedFFOrbitContext K V :=
  match markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedSourceFFLevelSource (m-1) sig j false cache.ff
    let table := markedTowerRefinedOrbitAggregate markedTowerRefinedROrbitKey run.1
    (table,{cache with ff := run.2,dR := markedTowerSourceMemoStore (m,j,sig) table cache.dR})

theorem marked_tower_refined_source_FF_ENTIRE_M_orbit_dictionary
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedFFOrbitContext K V)
    (valid : MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView cache)) :
    let run := markedTowerRefinedSourceFFMOrbitCached m j sig cache
    MarkedTowerRefinedMOrbitTableCorrect (m,j,sig) run.1 ∧
      MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView run.2) ∧
      markedTowerRefinedFFForeignView run.2.ff=markedTowerRefinedFFForeignView cache.ff := by
  cases found : markedTowerSourceMemoFind (m,j,sig) cache.dM with
  | some table =>
    have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.1 table found
    simp only [markedTowerRefinedSourceFFMOrbitCached,found]
    exact ⟨hit,valid,trivial⟩
  | none =>
    have run := marked_tower_refined_source_FF_ENTIRE_level_dictionary m sig j true cache.ff valid.2.2
    have correct := marked_tower_refined_orbit_aggregate_ENTIRE_permutation markedTowerRefinedMOrbitKey _ _ run.1
    simp only [markedTowerRefinedSourceFFMOrbitCached,found]
    refine ⟨correct,?_,run.2.2⟩
    exact ⟨marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.1 correct,valid.2.1,run.2.1⟩

theorem marked_tower_refined_source_FF_ENTIRE_R_orbit_dictionary
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedFFOrbitContext K V)
    (valid : MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView cache)) :
    let run := markedTowerRefinedSourceFFROrbitCached m j sig cache
    MarkedTowerRefinedROrbitTableCorrect (m,j,sig) run.1 ∧
      MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView run.2) ∧
      markedTowerRefinedFFForeignView run.2.ff=markedTowerRefinedFFForeignView cache.ff := by
  cases found : markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table =>
    have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.2.1 table found
    simp only [markedTowerRefinedSourceFFROrbitCached,found]
    exact ⟨hit,valid,trivial⟩
  | none =>
    have run := marked_tower_refined_source_FF_ENTIRE_level_dictionary (m-1) sig j false cache.ff valid.2.2
    have correct := marked_tower_refined_orbit_aggregate_ENTIRE_permutation markedTowerRefinedROrbitKey _ _ run.1
    simp only [markedTowerRefinedSourceFFROrbitCached,found]
    refine ⟨correct,?_,run.2.2⟩
    exact ⟨valid.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.2.1 correct,run.2.1⟩

/-- ALL original marked-return physical graphs, with their entire M orbit
key/physical degree multiset, use direct source-row FF recursion and caches. -/
theorem marked_tower_refined_source_FF_ENTIRE_M_original_physical_consumer
    {C : Type sourceFFu} {K V : Type} {header returned : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec header marks children (some returned)) (cache : MarkedTowerRefinedFFOrbitContext K V)
    (valid : MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView cache))
    (observe : MarkedTowerRefinedMOrbitKey → Int) :
    let run := markedTowerRefinedSourceFFMOrbitCached (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) (some returned)).elements.map
        (fun graph => observe (markedTowerOriginalRefinedMOrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView run.2) ∧
      markedTowerRefinedFFForeignView run.2.ff=markedTowerRefinedFFForeignView cache.ff := by
  have source := marked_tower_refined_source_FF_ENTIRE_M_orbit_dictionary (vertices.elements.length-1)
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache valid
  have native := marked_tower_refined_M_orbit_cached_ENTIRE_dictionary (vertices.elements.length-1)
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) (markedTowerRefinedFFOrbitView cache) valid
  have counted := marked_tower_refined_M_orbit_cached_ENTIRE_physical_consumer vertices colors
    (markedTowerRefinedFFOrbitView cache) valid observe
  exact ⟨(marked_tower_source_table_ENTIRE_permutation_observation _ _ (source.1.trans native.1.symm) observe).trans counted.1,source.2⟩

/-- ALL original root-level physical graphs retain their entire R output
multiset under the actual grouped-source FF execution. -/
theorem marked_tower_refined_source_FF_ENTIRE_R_original_physical_consumer
    {C : Type sourceFFu} {K V : Type} {header : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec header marks children none) (cache : MarkedTowerRefinedFFOrbitContext K V)
    (valid : MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView cache))
    (observe : MarkedTowerRefinedROrbitKey → Int) :
    let run := markedTowerRefinedSourceFFROrbitCached vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) none).elements.map
        (fun graph => observe (markedTowerOriginalRefinedROrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedFFOrbitView run.2) ∧
      markedTowerRefinedFFForeignView run.2.ff=markedTowerRefinedFFForeignView cache.ff := by
  have source := marked_tower_refined_source_FF_ENTIRE_R_orbit_dictionary vertices.elements.length
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache valid
  have native := marked_tower_refined_R_orbit_cached_ENTIRE_dictionary vertices.elements.length
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) (markedTowerRefinedFFOrbitView cache) valid
  have counted := marked_tower_refined_R_orbit_cached_ENTIRE_physical_consumer vertices colors
    (markedTowerRefinedFFOrbitView cache) valid observe
  exact ⟨(marked_tower_source_table_ENTIRE_permutation_observation _ _ (source.1.trans native.1.symm) observe).trans counted.1,source.2⟩

/-- Cold execution derives every cache-correctness premise from the empty
actual state; no warm DP/level dictionary or external archive is assumed. -/
theorem marked_tower_refined_source_FF_ENTIRE_cold_original_physical_graph_count
    {C : Type sourceFFu} (K V : Type) {header : C} (vertices : FiniteListing C)
    {marks children : C → Prop} {ret : Option C} (colors : LevelSlotColorSpec header marks children ret)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    let run := markedTowerRefinedSourceFFLevelSource (vertices.elements.length-1)
      (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome
      (markedTowerRefinedFFColdContext K V)
    weightedTableLookup run.1 wanted=
      (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) ret)
        (fun graph => markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=wanted)⟩ : Int) ∧
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedFFView run.2) ∧
      markedTowerRefinedFFForeignView run.2=[] :=
  marked_tower_refined_source_FF_ENTIRE_level_original_physical_graph_count vertices colors
    (markedTowerRefinedFFColdContext K V) (marked_tower_refined_FF_ENTIRE_cold_models K V) wanted

/-- A real source-DP hit returns the stored copy and skips all row work. -/
theorem marked_tower_refined_source_FF_ENTIRE_DP_hit
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedFFContext K V)
    (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (hit : markedTowerNamespaceFind markedTowerRefinedFFDPSelect key cache.dictionary=some table) :
    markedTowerRefinedSourceFFDPCached key cache=(table,cache) := by
  unfold markedTowerRefinedSourceFFDPCached
  rw [hit]

theorem marked_tower_refined_source_FF_ENTIRE_DP_stored
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedFFContext K V) :
    let run := markedTowerRefinedSourceFFDPCached key cache
    markedTowerNamespaceFind markedTowerRefinedFFDPSelect key run.2.dictionary=some run.1 := by
  cases hit : markedTowerNamespaceFind markedTowerRefinedFFDPSelect key cache.dictionary with
  | some table => simp only [markedTowerRefinedSourceFFDPCached,hit]
  | none =>
    simp only [markedTowerRefinedSourceFFDPCached,hit]
    let table := markedTowerRefinedSourceSolveTable key.1 (key.2.1-bitValue key.2.2.2) key.2.2.1 key.2.2.2
    have assigned := marked_tower_refined_FF_ENTIRE_dp_assignment key table cache
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedFFDPSelect key
      (markedTowerRefinedFFStoreDP key table cache).dictionary
    exact lookup.trans ((congrArg (fun state : MarkedTowerRefinedLevelCache => markedTowerSourceMemoFind key state.assembly.dptree)
      assigned.1).trans (marked_tower_source_memo_ENTIRE_stored_find _ _ _))

theorem marked_tower_refined_source_FF_ENTIRE_DP_repeat
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedFFContext K V) :
    let run := markedTowerRefinedSourceFFDPCached key cache
    markedTowerRefinedSourceFFDPCached key run.2=(run.1,run.2) :=
  marked_tower_refined_source_FF_ENTIRE_DP_hit key _ _
    (marked_tower_refined_source_FF_ENTIRE_DP_stored key cache)

/-- Every level hit skips the complete recursive source-row computation,
including when the recursion fuel is zero. -/
theorem marked_tower_refined_source_FF_ENTIRE_level_fuel_hit
    {K V : Type} (fuel size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedFFContext K V)
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (hit : markedTowerNamespaceFind markedTowerRefinedFFLevelSelect (size,mu,chi,present) cache.dictionary=some table) :
    markedTowerRefinedSourceFFLevelFuel fuel size mu chi present cache=(table,cache) := by
  cases fuel <;> simp only [markedTowerRefinedSourceFFLevelFuel,hit,Option.getD_some]

theorem marked_tower_refined_source_FF_ENTIRE_level_stored
    {K V : Type} (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedFFContext K V) :
    let run := markedTowerRefinedSourceFFLevelSource size mu chi present cache
    markedTowerNamespaceFind markedTowerRefinedFFLevelSelect (size,mu,chi,present) run.2.dictionary=some run.1 := by
  cases hit : markedTowerNamespaceFind markedTowerRefinedFFLevelSelect (size,mu,chi,present) cache.dictionary with
  | some table => simp only [markedTowerRefinedSourceFFLevelSource,markedTowerRefinedSourceFFLevelFuel,hit]
  | none =>
    simp only [markedTowerRefinedSourceFFLevelSource,markedTowerRefinedSourceFFLevelFuel,hit]
    let run := markedTowerRefinedCachedMiss
      (markedTowerRefinedFFMappedCached (markedTowerRefinedSourceFFLevelFuel size))
      markedTowerRefinedSourceFFLevelAssemblyCached size mu chi present cache
    have assigned := marked_tower_refined_FF_ENTIRE_level_assignment (size,mu,chi,present) run.1 run.2
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedFFLevelSelect (size,mu,chi,present)
      (markedTowerRefinedFFStoreLevel (size,mu,chi,present) run.1 run.2).dictionary
    exact lookup.trans ((congrArg (fun state : MarkedTowerRefinedLevelCache => markedTowerSourceMemoFind (size,mu,chi,present) state.dlevelG)
      assigned.1).trans (marked_tower_source_memo_ENTIRE_stored_find _ _ _))

theorem marked_tower_refined_source_FF_ENTIRE_level_repeat
    {K V : Type} (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedFFContext K V) :
    let run := markedTowerRefinedSourceFFLevelSource size mu chi present cache
    markedTowerRefinedSourceFFLevelSource size mu chi present run.2=(run.1,run.2) :=
  marked_tower_refined_source_FF_ENTIRE_level_fuel_hit (size+1) size mu chi present _ _
    (marked_tower_refined_source_FF_ENTIRE_level_stored size mu chi present cache)

theorem marked_tower_refined_source_FF_ENTIRE_M_orbit_stored
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedFFOrbitContext K V) :
    let run := markedTowerRefinedSourceFFMOrbitCached m j sig cache
    markedTowerSourceMemoFind (m,j,sig) run.2.dM=some run.1 := by
  cases hit : markedTowerSourceMemoFind (m,j,sig) cache.dM with
  | some table => simp only [markedTowerRefinedSourceFFMOrbitCached,hit]
  | none =>
    simp only [markedTowerRefinedSourceFFMOrbitCached,hit]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_refined_source_FF_ENTIRE_R_orbit_stored
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedFFOrbitContext K V) :
    let run := markedTowerRefinedSourceFFROrbitCached m j sig cache
    markedTowerSourceMemoFind (m,j,sig) run.2.dR=some run.1 := by
  cases hit : markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table => simp only [markedTowerRefinedSourceFFROrbitCached,hit]
  | none =>
    simp only [markedTowerRefinedSourceFFROrbitCached,hit]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_refined_source_FF_ENTIRE_M_orbit_repeat
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedFFOrbitContext K V) :
    let run := markedTowerRefinedSourceFFMOrbitCached m j sig cache
    markedTowerRefinedSourceFFMOrbitCached m j sig run.2=(run.1,run.2) := by
  have stored := marked_tower_refined_source_FF_ENTIRE_M_orbit_stored m j sig cache
  have hit : ∀ (current : MarkedTowerRefinedFFOrbitContext K V) table,
      markedTowerSourceMemoFind (m,j,sig) current.dM=some table →
        markedTowerRefinedSourceFFMOrbitCached m j sig current=(table,current) := by
    intro current table found
    simp only [markedTowerRefinedSourceFFMOrbitCached,found]
  exact hit _ _ stored

theorem marked_tower_refined_source_FF_ENTIRE_R_orbit_repeat
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedFFOrbitContext K V) :
    let run := markedTowerRefinedSourceFFROrbitCached m j sig cache
    markedTowerRefinedSourceFFROrbitCached m j sig run.2=(run.1,run.2) := by
  have stored := marked_tower_refined_source_FF_ENTIRE_R_orbit_stored m j sig cache
  have hit : ∀ (current : MarkedTowerRefinedFFOrbitContext K V) table,
      markedTowerSourceMemoFind (m,j,sig) current.dR=some table →
        markedTowerRefinedSourceFFROrbitCached m j sig current=(table,current) := by
    intro current table found
    simp only [markedTowerRefinedSourceFFROrbitCached,found]
  exact hit _ _ stored

/-- Source-row M execution returns its actual FF state to the complete TT
caller, retaining every TT row and every independent helper namespace. -/
noncomputable def markedTowerRefinedSourceFullMQuery {F G K V : Type} (m j sigma : Nat)
    (cache : MarkedTowerRefinedFullContext F G K V) :=
  let run := markedTowerRefinedSourceFFMOrbitCached m j sigma cache.orbits
  (run.1,{cache with orbits := run.2})

noncomputable def markedTowerRefinedSourceFullRQuery {F G K V : Type} (m j sigma : Nat)
    (cache : MarkedTowerRefinedFullContext F G K V) :=
  let run := markedTowerRefinedSourceFFROrbitCached m j sigma cache.orbits
  (run.1,{cache with orbits := run.2})

theorem marked_tower_refined_source_full_ENTIRE_M_dictionary
    {F G K V : Type} (m j sigma : Nat) (cache : MarkedTowerRefinedFullContext F G K V)
    (valid : MarkedTowerRefinedFullModels cache) :
    let run := markedTowerRefinedSourceFullMQuery m j sigma cache
    MarkedTowerRefinedMOrbitTableCorrect (m,j,sigma) run.1 ∧
      MarkedTowerRefinedFullModels run.2 ∧
      markedTowerRefinedFFForeignView run.2.orbits.ff=markedTowerRefinedFFForeignView cache.orbits.ff ∧
      run.2.tt=cache.tt := by
  have run := marked_tower_refined_source_FF_ENTIRE_M_orbit_dictionary m j sigma cache.orbits valid.runtime.orbits
  refine ⟨run.1,?_,run.2.2,rfl⟩
  exact ⟨⟨run.2.1,valid.runtime.lift,valid.runtime.w,valid.runtime.options,valid.runtime.children⟩,valid.closed,valid.disk⟩

theorem marked_tower_refined_source_full_ENTIRE_R_dictionary
    {F G K V : Type} (m j sigma : Nat) (cache : MarkedTowerRefinedFullContext F G K V)
    (valid : MarkedTowerRefinedFullModels cache) :
    let run := markedTowerRefinedSourceFullRQuery m j sigma cache
    MarkedTowerRefinedROrbitTableCorrect (m,j,sigma) run.1 ∧
      MarkedTowerRefinedFullModels run.2 ∧
      markedTowerRefinedFFForeignView run.2.orbits.ff=markedTowerRefinedFFForeignView cache.orbits.ff ∧
      run.2.tt=cache.tt := by
  have run := marked_tower_refined_source_FF_ENTIRE_R_orbit_dictionary m j sigma cache.orbits valid.runtime.orbits
  refine ⟨run.1,?_,run.2.2,rfl⟩
  exact ⟨⟨run.2.1,valid.runtime.lift,valid.runtime.w,valid.runtime.options,valid.runtime.children⟩,valid.closed,valid.disk⟩

/-- All original returned physical graphs and complete M observations feed
the real FF/TT caller through grouped source rows at every assembly depth. -/
theorem marked_tower_refined_source_full_ENTIRE_M_original_physical_consumer
    {C : Type sourceFFu} {F G K V : Type} {header returned : C} (vertices : FiniteListing C)
    {marks children : C → Prop} (colors : LevelSlotColorSpec header marks children (some returned))
    (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache)
    (observe : MarkedTowerRefinedMOrbitKey → Int) :
    let run := markedTowerRefinedSourceFullMQuery (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) (some returned)).elements.map
        (fun graph => observe (markedTowerOriginalRefinedMOrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedFullModels run.2 ∧
      markedTowerRefinedFFForeignView run.2.orbits.ff=markedTowerRefinedFFForeignView cache.orbits.ff ∧
      run.2.tt=cache.tt := by
  have counted := marked_tower_refined_source_FF_ENTIRE_M_original_physical_consumer vertices colors
    cache.orbits valid.runtime.orbits observe
  have run := marked_tower_refined_source_full_ENTIRE_M_dictionary (vertices.elements.length-1)
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache valid
  exact ⟨counted.1,run.2⟩

/-- All original root physical graphs and complete R observations retain
the same actual source-row FF updates and every independent TT entry. -/
theorem marked_tower_refined_source_full_ENTIRE_R_original_physical_consumer
    {C : Type sourceFFu} {F G K V : Type} {header : C} (vertices : FiniteListing C)
    {marks children : C → Prop} (colors : LevelSlotColorSpec header marks children none)
    (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache)
    (observe : MarkedTowerRefinedROrbitKey → Int) :
    let run := markedTowerRefinedSourceFullRQuery vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) none).elements.map
        (fun graph => observe (markedTowerOriginalRefinedROrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedFullModels run.2 ∧
      markedTowerRefinedFFForeignView run.2.orbits.ff=markedTowerRefinedFFForeignView cache.orbits.ff ∧
      run.2.tt=cache.tt := by
  have counted := marked_tower_refined_source_FF_ENTIRE_R_original_physical_consumer vertices colors
    cache.orbits valid.runtime.orbits observe
  have run := marked_tower_refined_source_full_ENTIRE_R_dictionary vertices.elements.length
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache valid
  exact ⟨counted.1,run.2⟩

end ReducibleFlow.Formal


-- FR589: actual source-row recursive W and root R-child numerator graph/source censuses.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
variable {F G K V : Type}

def MarkedTowerRefinedSourceFullWQueryModels (parent : Nat) (query : (MarkedTowerRefinedFullWQuery F G K V)) : Prop :=
  ∀ size,size<parent → ∀ marks em depth,0<depth → ∀ cache,MarkedTowerRefinedFullModels cache →
    (∀ consume,weightedTableObservation (query size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
    MarkedTowerRefinedFullModels (query size marks em depth cache).2


theorem marked_tower_refined_source_full_child_option_ENTIRE_lift_cache
    (targets depth : Nat) (flag : Bool) (entry : MarkedTowerRefinedSourceSignature × Int)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedFullChildOptionAt targets depth flag entry cache).1 consume=
      entry.2*weightedTableObservation (markedTowerRefinedChildOptionAt targets depth flag entry.1) consume ∧
    MarkedTowerRefinedFullModels (markedTowerRefinedFullChildOptionAt targets depth flag entry cache).2 := by
  unfold markedTowerRefinedFullChildOptionAt markedTowerRefinedChildOptionAt
  dsimp only
  split
  · have lifted := marked_tower_refined_lift_cached_ENTIRE_payload targets (entry.1.2.1.take depth)
      (entry.1.1.getD depth 0) (entry.1.1.take depth).sum (entry.1.2.1.getD depth []) cache.lift valid.runtime.lift
    exact ⟨by rw [weighted_table_scale_observation,lifted.1],
      ⟨⟨valid.runtime.orbits,lifted.2,valid.runtime.w,valid.runtime.options,valid.runtime.children⟩,valid.closed,valid.disk⟩⟩
  · exact ⟨(Int.mul_zero _).symm,valid⟩


theorem marked_tower_refined_source_full_child_options_ENTIRE_execution
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceFullWQueryModels parent query)
    (row : MarkedTowerNumericChildRow) (smaller : row.1<parent) (depth : Nat) (input : Nat×Bool)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedFullChildOptions query row depth input cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenRowOptions markedTowerNumericMixedEntryHierarchyGraphW depth row input) consume) ∧
    MarkedTowerRefinedFullModels (markedTowerRefinedFullChildOptions query row depth input cache).2 := by
  cases found : markedTowerSourceMemoFind (row,depth,input) cache.options with
  | some table =>
    simp only [markedTowerRefinedFullChildOptions,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.runtime.options table found,valid⟩
  | none =>
    let sub := query row.1 row.2.1 row.2.2 (depth+1) cache
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedFullChildOptionAt input.1 depth input.2) sub.1 sub.2
    have called := callback row.1 smaller row.2.1 row.2.2 (depth+1) (by omega) cache valid
    have executed : ∀ consume,weightedTableObservation run.1 consume=
        weightedTableObservation
          (markedTowerRefinedChildrenRowOptions markedTowerNumericMixedEntryHierarchyGraphW depth row input) consume ∧
        MarkedTowerRefinedFullModels run.2 := by
      intro consume
      have loop := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedFullModels
        (markedTowerRefinedFullChildOptionAt input.1 depth input.2)
        (fun entry => weightedTableScale entry.2 (markedTowerRefinedChildOptionAt input.1 depth input.2 entry.1))
        consume sub.1 (fun entry _ current models =>
          (marked_tower_refined_source_full_child_option_ENTIRE_lift_cache input.1 depth input.2 entry current models consume).imp
            (fun h => h.trans (weighted_table_scale_observation _ _ _).symm) id) sub.2 called.2
      refine ⟨loop.1.trans ?_,loop.2⟩
      change weightedTableObservation
        (weightedTableBind sub.1 (markedTowerRefinedChildOptionAt input.1 depth input.2)) consume=_
      rw [weighted_table_bind_observation,called.1]
      exact (marked_tower_refined_child_options_ENTIRE_consumer input.1 depth input.2 _ consume).symm
    have tableCorrect : MarkedTowerRefinedChildOptionsRuntimeTableCorrect (row,depth,input)
        (weightedTableCoalesce run.1) := by
      intro consume
      rw [weighted_table_coalesce_observation]
      exact (executed consume).1
    have last := (executed (fun _ => 0)).2
    simp only [markedTowerRefinedFullChildOptions,found]
    exact ⟨tableCorrect,⟨⟨last.runtime.orbits,last.runtime.lift,last.runtime.w,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ last.runtime.options tableCorrect,last.runtime.children⟩,last.closed,last.disk⟩⟩


theorem marked_tower_refined_source_full_row_ENTIRE_execution
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceFullWQueryModels parent query)
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState)
    (row : MarkedTowerNumericChildRow) (smaller : row.1<parent)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedFullRow query depth input state row cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenRowTransition markedTowerNumericMixedEntryHierarchyGraphW depth input state row) consume) ∧
    MarkedTowerRefinedFullModels (markedTowerRefinedFullRow query depth input state row cache).2 := by
  unfold markedTowerRefinedFullRow markedTowerRefinedChildrenRowTransition
  split
  · exact ⟨fun _ => rfl,valid⟩
  · have run := marked_tower_refined_source_full_child_options_ENTIRE_execution
      query parent callback row smaller depth input cache valid
    refine ⟨?_,run.2⟩
    intro consume
    dsimp only
    split
    · rfl
    · rw [weighted_table_scale_observation,weighted_table_scale_observation,
        weighted_table_pushforward_observation,weighted_table_pushforward_observation,run.1]


theorem marked_tower_refined_source_full_row_ENTIRE_remaining_bound
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow)
    (cache : (MarkedTowerRefinedFullContext F G K V)) :
    WeightedTableKeyProperty (fun next : MarkedTowerRefinedChildrenState => next.1≤state.1)
      (markedTowerRefinedFullRow query depth input state row cache).1 := by
  unfold markedTowerRefinedFullRow
  split
  · intro entry member; cases member
  · dsimp only
    split
    · intro entry member; cases member
    · intro entry member
      obtain ⟨scaled,inside,rfl⟩ := List.mem_map.mp member
      obtain ⟨original,_,rfl⟩ := List.mem_map.mp inside
      exact Nat.sub_le _ _


theorem marked_tower_refined_source_full_flatMap_ENTIRE_key_property
    {I Out : Type} (visit : I → (MarkedTowerRefinedFullContext F G K V) → FiniteWeightedTable Out × (MarkedTowerRefinedFullContext F G K V))
    (indices : List I) (allowed : Out → Prop)
    (correct : ∀ i∈indices,∀ cache,WeightedTableKeyProperty allowed (visit i cache).1)
    (cache : (MarkedTowerRefinedFullContext F G K V)) :
    WeightedTableKeyProperty allowed (markedTowerLevelStateFlatMap visit indices cache).1 := by
  induction indices generalizing cache with
  | nil => intro entry member; cases member
  | cons i rest ih =>
    intro entry member
    rcases List.mem_append.mp member with first | later
    · exact correct i List.mem_cons_self cache entry first
    · exact ih (fun j included => correct j (List.mem_cons_of_mem _ included)) _ entry later


theorem marked_tower_refined_source_full_transition_ENTIRE_execution
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceFullWQueryModels parent query)
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState) (smaller : state.1<parent)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache)
    (consume : MarkedTowerRefinedChildrenState → Int) :
    weightedTableObservation (markedTowerRefinedFullTransition query depth input state cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenTransition markedTowerNumericMixedEntryHierarchyGraphW depth input state) consume ∧
    MarkedTowerRefinedFullModels (markedTowerRefinedFullTransition query depth input state cache).2 := by
  unfold markedTowerRefinedFullTransition markedTowerRefinedChildrenTransition
  apply marked_tower_refined_state_flatMap_ENTIRE_observation
  intro size member current models
  have small := marked_tower_native_ENTIRE_traversed_child_physical_size_smaller parent state.1 size smaller member
  apply marked_tower_refined_state_flatMap_ENTIRE_observation
  intro marks _ current models
  apply marked_tower_refined_state_flatMap_ENTIRE_observation
  intro em _ current models
  have row := marked_tower_refined_source_full_row_ENTIRE_execution query parent callback
    depth input state (size,marks,em) small current models
  exact ⟨row.1 consume,row.2⟩
  all_goals assumption


theorem marked_tower_refined_source_full_transition_ENTIRE_remaining_bound
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    WeightedTableKeyProperty (fun next : MarkedTowerRefinedChildrenState => next.1≤state.1)
      (markedTowerRefinedFullTransition query depth input state cache).1 := by
  unfold markedTowerRefinedFullTransition
  apply marked_tower_refined_source_full_flatMap_ENTIRE_key_property
  intro size _ current
  apply marked_tower_refined_source_full_flatMap_ENTIRE_key_property
  intro marks _ current
  apply marked_tower_refined_source_full_flatMap_ENTIRE_key_property
  intro em _ current
  exact marked_tower_refined_source_full_row_ENTIRE_remaining_bound query depth input state (size,marks,em) current


theorem marked_tower_refined_source_full_states_step_ENTIRE_execution
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceFullWQueryModels parent query)
    (depth : Nat) (input : Nat×Bool) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent) states)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedFullStatesStep query depth input states cache).1 consume=
      weightedTableObservation (weightedTableCoalesce (weightedTableBind states
        (markedTowerRefinedChildrenTransition markedTowerNumericMixedEntryHierarchyGraphW depth input))) consume) ∧
    MarkedTowerRefinedFullModels (markedTowerRefinedFullStatesStep query depth input states cache).2 := by
  have executed : ∀ consume,
      weightedTableObservation
        (markedTowerLevelStateFlatMap (fun entry current =>
          let next := markedTowerRefinedFullTransition query depth input entry.1 current
          (weightedTableScale entry.2 next.1,next.2)) states cache).1 consume=
        weightedTableObservation (weightedTableBind states
          (markedTowerRefinedChildrenTransition markedTowerNumericMixedEntryHierarchyGraphW depth input)) consume ∧
      MarkedTowerRefinedFullModels
        (markedTowerLevelStateFlatMap (fun entry current =>
          let next := markedTowerRefinedFullTransition query depth input entry.1 current
          (weightedTableScale entry.2 next.1,next.2)) states cache).2 := by
    intro consume
    apply marked_tower_refined_state_flatMap_ENTIRE_observation
    intro entry member current models
    have transitioned := marked_tower_refined_source_full_transition_ENTIRE_execution query parent callback depth input
      entry.1 (bounded entry member) current models consume
    exact ⟨by rw [weighted_table_scale_observation,weighted_table_scale_observation,transitioned.1],transitioned.2⟩
    all_goals assumption
  exact ⟨fun consume => by
    unfold markedTowerRefinedFullStatesStep
    rw [weighted_table_coalesce_observation,weighted_table_coalesce_observation]
    exact (executed consume).1,(executed (fun _ => 0)).2⟩


theorem marked_tower_refined_source_full_states_step_ENTIRE_remaining_bound
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (parent depth : Nat) (input : Nat×Bool)
    (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent) states)
    (cache : (MarkedTowerRefinedFullContext F G K V)) :
    WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent)
      (markedTowerRefinedFullStatesStep query depth input states cache).1 := by
  unfold markedTowerRefinedFullStatesStep
  apply weighted_table_coalesce_key_property
  apply marked_tower_refined_source_full_flatMap_ENTIRE_key_property
  intro entry member current next inside
  change next∈weightedTableScale entry.2
    (markedTowerRefinedFullTransition query depth input entry.1 current).1 at inside
  unfold weightedTableScale at inside
  obtain ⟨original,originalMember,rfl⟩ := List.mem_map.mp inside
  have smaller := marked_tower_refined_source_full_transition_ENTIRE_remaining_bound query depth input entry.1 current original originalMember
  have before := bounded entry member
  exact Nat.lt_of_le_of_lt smaller before


theorem marked_tower_refined_source_full_children_DP_ENTIRE_execution
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceFullWQueryModels parent query)
    (depth : Nat) (inputs : List (Nat×Bool)) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent) states)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedFullChildrenDP query depth inputs states cache).1 consume=
      weightedTableObservation (markedTowerRefinedChildrenDP
        markedTowerNumericMixedEntryHierarchyGraphW depth inputs states) consume) ∧
    MarkedTowerRefinedFullModels (markedTowerRefinedFullChildrenDP query depth inputs states cache).2 := by
  induction inputs generalizing states cache with
  | nil => exact ⟨fun _ => rfl,valid⟩
  | cons input inputs ih =>
    have step := marked_tower_refined_source_full_states_step_ENTIRE_execution query parent callback
      depth input states bounded cache valid
    have remain := marked_tower_refined_source_full_states_step_ENTIRE_remaining_bound query parent depth input states bounded cache
    have later := ih _ remain _ step.2
    refine ⟨?_,later.2⟩
    intro consume
    refine (later.1 consume).trans ?_
    rw [markedTowerRefinedChildrenDP,marked_tower_refined_children_DP_ENTIRE_derivation_quotient,
      marked_tower_refined_children_DP_ENTIRE_derivation_quotient]
    exact step.1 _


theorem marked_tower_refined_source_full_children_ENTIRE_execution
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceFullWQueryModels parent query)
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat) (smaller : size<parent)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedFullChildren query depth inputs size proper free cache).1 consume=
      weightedTableObservation (markedTowerRefinedChildrenDictionary
        markedTowerNumericMixedEntryHierarchyGraphW depth inputs size proper free) consume) ∧
    MarkedTowerRefinedFullModels (markedTowerRefinedFullChildren query depth inputs size proper free cache).2 := by
  cases found : markedTowerSourceMemoFind (size,proper,inputs.length,depth,free,inputs) cache.children with
  | some table =>
    simp only [markedTowerRefinedFullChildren,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.runtime.children table found rfl,valid⟩
  | none =>
    have bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent)
        [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] := by
      intro entry member
      have same := List.mem_singleton.mp member
      subst entry
      exact smaller
    have executed := marked_tower_refined_source_full_children_DP_ENTIRE_execution query parent callback depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] bounded cache valid
    let run := markedTowerRefinedFullChildrenDP query depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] cache
    have tableCorrect : MarkedTowerRefinedChildrenRuntimeTableCorrect
        (size,proper,inputs.length,depth,free,inputs) (markedTowerRefinedChildrenFinal run.1) := by
      intro _ consume
      rw [markedTowerRefinedChildrenDictionary,marked_tower_refined_children_final_ENTIRE_consumer,
        marked_tower_refined_children_final_ENTIRE_consumer,executed.1]
    simp only [markedTowerRefinedFullChildren,found]
    exact ⟨tableCorrect rfl,⟨⟨executed.2.runtime.orbits,executed.2.runtime.lift,executed.2.runtime.w,executed.2.runtime.options,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ executed.2.runtime.children tableCorrect⟩,executed.2.closed,executed.2.disk⟩⟩


theorem marked_tower_refined_source_full_M_item_ENTIRE_execution
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedSourceFullWQueryModels parent query)
    (depth size proper free : Nat) (smaller : size<parent) (factor : Int)
    (entry : MarkedTowerRefinedMOrbitKey × Int)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedFullMItem query depth size proper free factor entry cache).1 consume=
      weightedTableObservation (weightedTableScale entry.2 (weightedTableScale factor
        (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
          (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
            (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW
              depth entry.1.2.1 size proper free))))) consume ∧
    MarkedTowerRefinedFullModels
      (markedTowerRefinedFullMItem query depth size proper free factor entry cache).2 := by
  have run := marked_tower_refined_source_full_children_ENTIRE_execution query parent callback depth entry.1.2.1
    size proper free smaller cache valid
  refine ⟨?_,run.2⟩
  unfold markedTowerRefinedFullMItem
  simp only [weighted_table_scale_observation,weighted_table_bind_observation,weighted_table_pushforward_observation,run.1]

noncomputable def markedTowerRefinedSourceFullWTmp {F G K V : Type}
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedFullContext F G K V) :=
  if MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j then ([],cache) else
    let called := markedTowerRefinedSourceFullMQuery (sing+sigma+j+1) j sigma cache
    let current := called.2
    let factor := markedTowerNumericWParentLabelFactor size marks em sigma sing
    if factor=0 then ([],current) else
      let run := markedTowerLevelStateFlatMap
        (markedTowerRefinedFullMItem query depth (size-1-sigma-sing)
          (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))) (factor : Int)) called.1 current
      (weightedTableCoalesce run.1,run.2)


noncomputable def markedTowerRefinedSourceFullWDividedGroup {F G K V : Type}
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedFullContext F G K V) :=
  let run := markedTowerRefinedSourceFullWTmp query size marks em sigma sing j depth cache
  (run.1.map (fun entry => (entry.1,entry.2/(Factorial j : Int))),run.2)


noncomputable def markedTowerRefinedSourceFullWOut {F G K V : Type}
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (depth : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedFullContext F G K V) :=
  if marks≤size then
    if bitValue em≤marks then
      let run := markedTowerLevelStateFlatMap (fun sigma =>
        markedTowerLevelStateFlatMap (fun j =>
          markedTowerLevelStateFlatMap (fun sing =>
            markedTowerRefinedSourceFullWDividedGroup query size marks em sigma sing j depth)
            (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1)) cache
      (weightedTableCoalesce run.1,run.2)
    else ([],cache)
  else ([],cache)


noncomputable def markedTowerRefinedSourceFullWFuel {F G K V : Type} : Nat → (MarkedTowerRefinedFullWQuery F G K V)
  | 0,size,marks,em,depth,cache =>
    ((markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt).getD [],cache)
  | fuel+1,size,marks,em,depth,cache =>
    match markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table => (table,cache)
    | none =>
      let run := markedTowerRefinedSourceFullWOut (markedTowerRefinedSourceFullWFuel fuel) size marks em depth cache
      (run.1,markedTowerRefinedFullStoreW (size,marks,em,depth) run.1 run.2)


noncomputable def markedTowerRefinedSourceFullW {F G K V : Type} : (MarkedTowerRefinedFullWQuery F G K V) :=
  fun size marks em depth => markedTowerRefinedSourceFullWFuel (size+1) size marks em depth


theorem marked_tower_refined_source_full_W_tmp_ENTIRE_execution
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedSourceFullWQueryModels size query)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedFullContext F G K V))
    (valid : MarkedTowerRefinedFullModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceFullWTmp query size marks em sigma sing j depth cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedLiteralWTmp markedTowerNumericMixedEntryHierarchyGraphW size marks em sigma sing j depth
          markedTowerRefinedOrbitColdCache) consume) ∧
    MarkedTowerRefinedFullModels (markedTowerRefinedSourceFullWTmp query size marks em sigma sing j depth cache).2 := by
  by_cases rejected : MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j
  · simp only [markedTowerRefinedSourceFullWTmp,ite_eq_left rejected,markedTowerRefinedLiteralWTmp,
      ite_eq_left (Or.inl rejected)]
    exact ⟨fun _ => trivial,valid⟩
  · have smaller : size-1-sigma-sing<size := by
      have positive : 0<size := by
        have notSmall : ¬size<1+sigma+sing+2*j := fun small => rejected (Or.inr (Or.inr (Or.inl small)))
        omega
      omega
    let called := markedTowerRefinedSourceFullMQuery (sing+sigma+j+1) j sigma cache
    let current := called.2
    have queried := marked_tower_refined_source_full_ENTIRE_M_dictionary (sing+sigma+j+1) j sigma cache valid
    have models : MarkedTowerRefinedFullModels current := queried.2.1
    have native := marked_tower_refined_M_orbit_cached_ENTIRE_dictionary (sing+sigma+j+1) j sigma
      (markedTowerRefinedFFOrbitView cache.orbits) valid.runtime.orbits
    have bridge : ∀ consume,weightedTableObservation called.1 consume=
        weightedTableObservation (markedTowerRefinedMOrbitCached (sing+sigma+j+1) j sigma
          (markedTowerRefinedFFOrbitView cache.orbits)).1 consume :=
      marked_tower_source_table_ENTIRE_permutation_observation _ _ (queried.1.trans native.1.symm)
    by_cases factor : markedTowerNumericWParentLabelFactor size marks em sigma sing=0
    · simp only [markedTowerRefinedSourceFullWTmp,ite_eq_right rejected,ite_eq_left factor,
        markedTowerRefinedLiteralWTmp,ite_eq_left (Or.inr factor)]
      exact ⟨fun _ => trivial,models⟩
    · let visit := markedTowerRefinedFullMItem query depth (size-1-sigma-sing)
        (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
        (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
      have executed : ∀ consume,
          weightedTableObservation (markedTowerLevelStateFlatMap visit called.1 current).1 consume=
            weightedTableObservation
              (weightedTableScale (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
                (markedTowerRefinedMChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
                  (sing+sigma+j+1) j sigma depth (size-1-sigma-sing)
                  (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))) (markedTowerRefinedFFOrbitView cache.orbits))) consume ∧
          MarkedTowerRefinedFullModels (markedTowerLevelStateFlatMap visit called.1 current).2 := by
        intro consume
        have loop := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedFullModels visit
          (fun entry => weightedTableScale entry.2
            (weightedTableScale (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
              (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
                (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
                  (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW depth entry.1.2.1
                    (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))))))))
          consume called.1 (fun entry _ state stateValid =>
            marked_tower_refined_source_full_M_item_ENTIRE_execution query size callback depth _ _ _ smaller _ entry state stateValid consume)
          current models
        refine ⟨loop.1.trans ?_,loop.2⟩
        change weightedTableObservation (weightedTableBind called.1
          (fun key => weightedTableScale (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
            (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth key)
              (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
                (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW depth key.2.1
                  (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))))))) consume=_
        rw [weighted_table_bind_observation,weighted_table_scale_observation,
          markedTowerRefinedMChildrenNumerator,weighted_table_coalesce_observation,weighted_table_bind_observation,bridge]
        simp only [weighted_table_scale_observation]
        unfold weightedTableObservation
        rw [←sum_map_mul_left_integer]
        apply congrArg List.sum
        apply List.map_congr_left
        intro entry _
        dsimp only
        ac_rfl
      have accepted : ¬(MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j ∨
          markedTowerNumericWParentLabelFactor size marks em sigma sing=0) :=
        fun bad => bad.elim rejected factor
      refine ⟨?_,by
        simpa only [markedTowerRefinedSourceFullWTmp,ite_eq_right rejected,ite_eq_right factor]
          using (executed (fun _ => 0)).2⟩
      intro consume
      simp only [markedTowerRefinedSourceFullWTmp,ite_eq_right rejected,ite_eq_right factor,
        markedTowerRefinedLiteralWTmp,ite_eq_right accepted]
      rw [weighted_table_coalesce_observation,(executed consume).1,
        weighted_table_coalesce_observation,weighted_table_scale_observation,weighted_table_scale_observation]
      rw [marked_tower_refined_runtime_M_ENTIRE_orbit_cache_independence _ _ _ _ _ _ _ _
        (markedTowerRefinedFFOrbitView cache.orbits) markedTowerRefinedOrbitColdCache valid.runtime.orbits marked_tower_refined_orbit_ENTIRE_cold_models]


theorem marked_tower_refined_source_full_W_tmp_ENTIRE_unique
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    ((markedTowerRefinedSourceFullWTmp query size marks em sigma sing j depth cache).1.map Prod.fst).Nodup := by
  unfold markedTowerRefinedSourceFullWTmp
  split
  · exact List.nodup_nil
  · dsimp only
    split
    · exact List.nodup_nil
    · exact marked_tower_source_table_coalesce_ENTIRE_unique _


theorem marked_tower_refined_source_full_W_group_ENTIRE_execution
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedSourceFullWQueryModels size query)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedFullContext F G K V))
    (valid : MarkedTowerRefinedFullModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceFullWDividedGroup query size marks em sigma sing j depth cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedLiteralWDividedGroup markedTowerNumericMixedEntryHierarchyGraphW
          size marks em sigma sing j depth markedTowerRefinedOrbitColdCache) consume) ∧
    MarkedTowerRefinedFullModels
      (markedTowerRefinedSourceFullWDividedGroup query size marks em sigma sing j depth cache).2 := by
  have tmp := marked_tower_refined_source_full_W_tmp_ENTIRE_execution query size marks em callback sigma sing j depth cache valid
  refine ⟨?_,tmp.2⟩
  intro consume
  unfold markedTowerRefinedSourceFullWDividedGroup markedTowerRefinedLiteralWDividedGroup
  apply weighted_table_lookup_observation_ext
  intro wanted
  have referenceUnique : ((markedTowerRefinedLiteralWTmp markedTowerNumericMixedEntryHierarchyGraphW
      size marks em sigma sing j depth markedTowerRefinedOrbitColdCache).map Prod.fst).Nodup := by
    unfold markedTowerRefinedLiteralWTmp
    split
    · exact List.nodup_nil
    · exact marked_tower_source_table_coalesce_ENTIRE_unique _
  rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_refined_source_full_W_tmp_ENTIRE_unique query size marks em sigma sing j depth cache)
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted,
    marked_tower_source_table_ENTIRE_map_weights_lookup _ referenceUnique
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
  exact congrArg (fun weight => weight/(Factorial j : Int)) (tmp.1 _)


theorem marked_tower_refined_source_full_W_out_ENTIRE_execution
    (query : (MarkedTowerRefinedFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedSourceFullWQueryModels size query)
    (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceFullWOut query size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
    MarkedTowerRefinedFullModels (markedTowerRefinedSourceFullWOut query size marks em depth cache).2 := by
  by_cases within : marks≤size
  · by_cases marked : bitValue em≤marks
    · let run := markedTowerLevelStateFlatMap (fun sigma =>
        markedTowerLevelStateFlatMap (fun j =>
          markedTowerLevelStateFlatMap (fun sing =>
            markedTowerRefinedSourceFullWDividedGroup query size marks em sigma sing j depth)
            (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1)) cache
      have executed : ∀ consume,weightedTableObservation run.1 consume=
          weightedTableObservation
            ((List.range (marks-bitValue em+1)).flatMap (fun sigma =>
              (List.range (marks-bitValue em+1)).flatMap (fun j =>
                (List.range size).flatMap (fun sing => markedTowerRefinedLiteralWDividedGroup
                  markedTowerNumericMixedEntryHierarchyGraphW size marks em sigma sing j depth
                    markedTowerRefinedOrbitColdCache)))) consume ∧
          MarkedTowerRefinedFullModels run.2 := by
        intro consume
        apply marked_tower_refined_state_flatMap_ENTIRE_observation
        intro sigma _ current models
        apply marked_tower_refined_state_flatMap_ENTIRE_observation
        intro j _ current models
        apply marked_tower_refined_state_flatMap_ENTIRE_observation
        intro sing _ current models
        have group := marked_tower_refined_source_full_W_group_ENTIRE_execution query size marks em callback
          sigma sing j depth current models
        exact ⟨group.1 consume,group.2⟩
        all_goals assumption
      have counted : ∀ consume,weightedTableObservation run.1 consume=
          weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume := by
        intro consume
        have original := marked_tower_refined_literal_W_ENTIRE_source_out_original_graph size marks em within
          depth positive markedTowerNumericMixedEntryHierarchyGraphW (fun _ _ _ _ _ _ _ => rfl)
          markedTowerRefinedOrbitColdCache marked_tower_refined_orbit_ENTIRE_cold_models consume
        rw [markedTowerRefinedLiteralWOut,ite_eq_left marked,weighted_table_coalesce_observation] at original
        exact (executed consume).1.trans original
      simp only [markedTowerRefinedSourceFullWOut,ite_eq_left within,ite_eq_left marked]
      exact ⟨fun consume => (weighted_table_coalesce_observation _ consume).trans (counted consume),
        (executed (fun _ => 0)).2⟩
    · have invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤size) := fun state => marked state.1
      simp only [markedTowerRefinedSourceFullWOut,ite_eq_left within,ite_eq_right marked,
        markedTowerNumericMixedEntryHierarchyGraphW,ite_eq_right invalid]
      exact ⟨fun _ => trivial,valid⟩
  · have invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤size) := by omega
    simp only [markedTowerRefinedSourceFullWOut,ite_eq_right within,
      markedTowerNumericMixedEntryHierarchyGraphW,ite_eq_right invalid]
    exact ⟨fun _ => trivial,valid⟩


/-- Actual Wd assignment preserves all other TT populations and the entire
FF state, while deriving the new complete cache model from the stored value. -/
theorem marked_tower_refined_source_full_ENTIRE_W_assignment_models
    (key : MarkedTowerWCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache)
    (correct : MarkedTowerRefinedWRuntimeTableCorrect key table) :
    MarkedTowerRefinedFullModels (markedTowerRefinedFullStoreW key table cache) ∧
      markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect (markedTowerRefinedFullStoreW key table cache).tt=
        markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect cache.tt ∧
      markedTowerRefinedFFForeignView (markedTowerRefinedFullStoreW key table cache).orbits.ff=
        markedTowerRefinedFFForeignView cache.orbits.ff := by
  let view := markedTowerRefinedFullView cache
  have operations := marked_tower_refined_public_degree_ENTIRE_shared_W_operations key table view
  have retained {A : Type} (select : MarkedTowerRefinedDegreeTTEntry K V → Option A)
      (outside : ∀ key table,select (.wd key table)=none) :
      markedTowerNamespaceView select (markedTowerRefinedDegreeStoreW key table view).tt=
        markedTowerNamespaceView select view.tt := by
    rw [←marked_tower_refined_public_degree_ENTIRE_nonW_projection select outside,operations.2.2,
      marked_tower_refined_public_degree_ENTIRE_nonW_projection select outside]
  refine ⟨?_,operations.2.2,rfl⟩
  change MarkedTowerRefinedDegreeContextModels (markedTowerRefinedDegreeStoreW key table view)
  constructor
  · rw [operations.2.1]
    exact ⟨valid.runtime.orbits,valid.runtime.lift,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.runtime.w correct,valid.runtime.options,valid.runtime.children⟩
  · rw [retained markedTowerRefinedDegreeClosedSelect (fun _ _ => rfl)]
    exact valid.closed
  · intro disk found
    apply valid.disk disk
    rw [marked_tower_namespace_ENTIRE_lookup] at found ⊢
    rw [retained markedTowerRefinedDegreeDiskSelect (fun _ _ => rfl)] at found
    exact found

/-- Every adequate fuel executes the whole recursive source-row W and actual
Wd lookup/store. Hits use valid stored values; misses derive all child calls
by strict physical-size descent, without a supplied W or graph grammar. -/
theorem marked_tower_refined_source_full_W_fuel_ENTIRE_execution
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth) (enough : size<fuel)
    (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceFullWFuel fuel size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
      MarkedTowerRefinedFullModels (markedTowerRefinedSourceFullWFuel fuel size marks em depth cache).2 := by
  induction fuel generalizing size marks em depth cache with
  | zero => omega
  | succ fuel ih =>
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt
    cases found : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table =>
      have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.runtime.w table (lookup.symm.trans found)
      simp only [markedTowerRefinedSourceFullWFuel,found]
      exact ⟨hit positive,valid⟩
    | none =>
      have callback : MarkedTowerRefinedSourceFullWQueryModels (F:=F) (G:=G) (K:=K) (V:=V) size (markedTowerRefinedSourceFullWFuel fuel) := by
        intro child smaller childMarks childEntry childDepth childPositive current models
        exact ih child childMarks childEntry childDepth childPositive (by omega) current models
      have executed := marked_tower_refined_source_full_W_out_ENTIRE_execution (markedTowerRefinedSourceFullWFuel fuel)
        size marks em callback depth positive cache valid
      have tableCorrect : MarkedTowerRefinedWRuntimeTableCorrect (size,marks,em,depth)
          (markedTowerRefinedSourceFullWOut (markedTowerRefinedSourceFullWFuel fuel) size marks em depth cache).1 :=
        fun _ => executed.1
      have stored := marked_tower_refined_source_full_ENTIRE_W_assignment_models (size,marks,em,depth) _ _ executed.2 tableCorrect
      simp only [markedTowerRefinedSourceFullWFuel,found]
      exact ⟨executed.1,stored.1⟩

theorem marked_tower_refined_source_full_W_ENTIRE_execution
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedSourceFullW size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
      MarkedTowerRefinedFullModels (markedTowerRefinedSourceFullW size marks em depth cache).2 :=
  marked_tower_refined_source_full_W_fuel_ENTIRE_execution (size+1) size marks em depth positive (by omega) cache valid

theorem marked_tower_refined_source_full_W_ENTIRE_callback_models (parent : Nat) :
    MarkedTowerRefinedSourceFullWQueryModels parent (markedTowerRefinedSourceFullW (F:=F) (G:=G) (K:=K) (V:=V)) := by
  intro size _ marks em depth positive cache valid
  exact marked_tower_refined_source_full_W_ENTIRE_execution size marks em depth positive cache valid
theorem marked_tower_refined_source_full_W_ENTIRE_group_divmod
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (positive : 0<depth) (sigmaBound : sigma≤marks-bitValue em)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    (Factorial j : Int)*weightedTableLookup
      (markedTowerRefinedSourceFullWDividedGroup markedTowerRefinedSourceFullW size marks em sigma sing j depth cache).1 wanted=
      weightedTableLookup
        (markedTowerRefinedSourceFullWTmp markedTowerRefinedSourceFullW size marks em sigma sing j depth cache).1 wanted ∧
    weightedTableLookup
      (markedTowerRefinedSourceFullWTmp markedTowerRefinedSourceFullW size marks em sigma sing j depth cache).1 wanted % (Factorial j : Int)=0 := by
  have tmp := marked_tower_refined_source_full_W_tmp_ENTIRE_execution markedTowerRefinedSourceFullW size marks em
    (marked_tower_refined_source_full_W_ENTIRE_callback_models _) sigma sing j depth cache valid
  have divisible : (Factorial j : Int)∣weightedTableLookup
      (markedTowerRefinedSourceFullWTmp markedTowerRefinedSourceFullW size marks em sigma sing j depth cache).1 wanted := by
    change (Factorial j : Int)∣weightedTableObservation _ (fun signature => if signature=wanted then 1 else 0)
    rw [tmp.1]
    exact marked_tower_refined_literal_W_ENTIRE_tmp_divisible size marks em state sigma sing j depth positive
      sigmaBound markedTowerNumericMixedEntryHierarchyGraphW (fun _ _ _ _ _ _ _ => rfl)
      markedTowerRefinedOrbitColdCache marked_tower_refined_orbit_ENTIRE_cold_models wanted
  constructor
  · unfold markedTowerRefinedSourceFullWDividedGroup
    rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_refined_source_full_W_tmp_ENTIRE_unique markedTowerRefinedSourceFullW size marks em sigma sing j depth cache)
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
    exact Int.mul_ediv_cancel' divisible
  · obtain ⟨multiple,same⟩ := divisible
    rw [same]
    exact Int.mul_emod_right _ _


theorem marked_tower_refined_source_full_W_ENTIRE_original_graph_output_fiber
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup (markedTowerRefinedSourceFullW size marks em depth cache).1 wanted=
      if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
        ((if em then 1 else size-marks : Nat) : Int)*
          (finiteCardinality ⟨subtypeListing
            (markedTowerNumericHierarchyGraphDataListing (size,marks,em) depth)
            (fun data => markedTowerNumericHierarchyGraphDataSignature (size,marks,em) depth data=wanted)⟩ : Int)
      else 0 := by
  unfold weightedTableLookup
  rw [(marked_tower_refined_source_full_W_ENTIRE_execution size marks em depth positive cache valid).1]
  unfold markedTowerNumericMixedEntryHierarchyGraphW
  split
  · rw [weighted_table_scale_observation,
      marked_tower_numeric_hierarchy_ENTIRE_fixed_entry_graph_W_observation (size,marks,em) depth,
      finite_listing_indicator_count_integer]
  · rfl


theorem marked_tower_refined_source_full_W_ENTIRE_actual_physical_graph_recurrence
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh) (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum=
      markedTowerRefinedReturnedPrunedMObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length depth
        (fun size count em level => (markedTowerRefinedSourceFullW size count em level cache).1) (markedTowerRefinedFFOrbitView cache.orbits) consume :=
  (marked_tower_returned_ENTIRE_original_graph_cached_M_recurrence vertices header fresh marks
    different unmarked depth (fun size count em level => (markedTowerRefinedSourceFullW size count em level cache).1)
    (fun child _ childMarks childEntry childDepth childPositive observe =>
      (marked_tower_refined_source_full_W_ENTIRE_execution child childMarks childEntry childDepth childPositive cache valid).1 observe)
    (markedTowerRefinedFFOrbitView cache.orbits) valid.runtime.orbits positive consume).trans
      (marked_tower_refined_returned_ENTIRE_cached_M_remaining_mark_pruning _ _ _ _ (markedTowerRefinedFFOrbitView cache.orbits) valid.runtime.orbits consume)


theorem marked_tower_refined_source_full_W_ENTIRE_actual_physical_graph_output_fiber
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh) (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    markedTowerRefinedReturnedPrunedMObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length depth
        (fun size count em level => (markedTowerRefinedSourceFullW size count em level cache).1) (markedTowerRefinedFFOrbitView cache.orbits)
        (fun signature => if signature=wanted then 1 else 0)=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
        (fun data => markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_refined_source_full_W_ENTIRE_actual_physical_graph_recurrence vertices header fresh marks
    different unmarked depth positive cache valid _).symm.trans (finite_listing_indicator_count_integer _ _)



noncomputable def markedTowerRefinedSourceFullRItem {F G K V : Type} (size proper free : Nat) (factor : Int)
    (entry : MarkedTowerRefinedROrbitKey × Int) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedFullContext F G K V) :=
  let run := markedTowerRefinedFullChildren markedTowerRefinedSourceFullW 0
    (entry.1.1.map (fun target => (target,false))) size proper free cache
  (weightedTableScale entry.2 (weightedTableScale factor
    (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2) run.1)),run.2)


noncomputable def markedTowerRefinedSourceFullRChildrenNumerator {F G K V : Type}
    (m J sigma size proper free : Nat) (factor : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedFullContext F G K V) :=
  let called := markedTowerRefinedSourceFullRQuery m J sigma cache
  let current := called.2
  if factor=0 then ([],current) else
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedSourceFullRItem size proper free (factor : Int)) called.1 current
    (weightedTableCoalesce run.1,run.2)


theorem marked_tower_refined_source_full_R_item_ENTIRE_execution
    (size proper free : Nat) (factor : Int) (entry : MarkedTowerRefinedROrbitKey × Int)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedSourceFullRItem size proper free factor entry cache).1 consume=
      weightedTableObservation (weightedTableScale entry.2 (weightedTableScale factor
        (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2)
          (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
            (entry.1.1.map (fun target => (target,false))) size proper free)))) consume ∧
    MarkedTowerRefinedFullModels (markedTowerRefinedSourceFullRItem size proper free factor entry cache).2 := by
  have run := marked_tower_refined_source_full_children_ENTIRE_execution markedTowerRefinedSourceFullW (size+1)
    (marked_tower_refined_source_full_W_ENTIRE_callback_models _) 0
    (entry.1.1.map (fun target => (target,false))) size proper free (by omega) cache valid
  exact ⟨by
    unfold markedTowerRefinedSourceFullRItem
    simp only [weighted_table_scale_observation,weighted_table_pushforward_observation,run.1],run.2⟩


theorem marked_tower_refined_source_full_R_children_numerator_ENTIRE_execution
    (m J sigma size proper free factor : Nat) (cache : (MarkedTowerRefinedFullContext F G K V))
    (valid : MarkedTowerRefinedFullModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedSourceFullRChildrenNumerator m J sigma size proper free factor cache).1 consume=
      (factor : Int)*weightedTableObservation
        (markedTowerRefinedRChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
          m J sigma size proper free (markedTowerRefinedFFOrbitView cache.orbits)) consume) ∧
    MarkedTowerRefinedFullModels
      (markedTowerRefinedSourceFullRChildrenNumerator m J sigma size proper free factor cache).2 := by
  let called := markedTowerRefinedSourceFullRQuery m J sigma cache
  let current := called.2
  have queried := marked_tower_refined_source_full_ENTIRE_R_dictionary m J sigma cache valid
  have models : MarkedTowerRefinedFullModels current := queried.2.1
  have native := marked_tower_refined_R_orbit_cached_ENTIRE_dictionary m J sigma
    (markedTowerRefinedFFOrbitView cache.orbits) valid.runtime.orbits
  have bridge : ∀ consume,weightedTableObservation called.1 consume=
      weightedTableObservation (markedTowerRefinedROrbitCached m J sigma (markedTowerRefinedFFOrbitView cache.orbits)).1 consume :=
    marked_tower_source_table_ENTIRE_permutation_observation _ _ (queried.1.trans native.1.symm)
  by_cases zero : factor=0
  · simp only [markedTowerRefinedSourceFullRChildrenNumerator,zero,ite_true,Int.natCast_zero,Int.zero_mul]
    exact ⟨fun _ => by trivial,models⟩
  · let visit := markedTowerRefinedSourceFullRItem (F:=F) (G:=G) (K:=K) (V:=V) size proper free (factor : Int)
    have loop : ∀ consume,weightedTableObservation
        (markedTowerLevelStateFlatMap visit called.1 current).1 consume=
        (factor : Int)*weightedTableObservation (markedTowerRefinedRChildrenNumerator
          markedTowerNumericMixedEntryHierarchyGraphW m J sigma size proper free (markedTowerRefinedFFOrbitView cache.orbits)) consume ∧
        MarkedTowerRefinedFullModels (markedTowerLevelStateFlatMap visit called.1 current).2 := by
      intro consume
      have run := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedFullModels visit
        (fun entry => weightedTableScale entry.2 (weightedTableScale (factor : Int)
          (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2)
            (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
              (entry.1.1.map (fun target => (target,false))) size proper free))))
        consume called.1 (fun entry _ state stateValid =>
          marked_tower_refined_source_full_R_item_ENTIRE_execution size proper free (factor : Int) entry state stateValid consume)
        current models
      refine ⟨run.1.trans ?_,run.2⟩
      change weightedTableObservation (weightedTableBind called.1
        (fun key => weightedTableScale (factor : Int)
          (weightedTablePushforward (markedTowerRefinedRootDegreeMerge key.2)
            (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
              (key.1.map (fun target => (target,false))) size proper free)))) consume=_
      rw [weighted_table_bind_observation,markedTowerRefinedRChildrenNumerator,
        weighted_table_coalesce_observation,weighted_table_bind_observation,bridge]
      simp only [weighted_table_scale_observation]
      unfold weightedTableObservation
      rw [←sum_map_mul_left_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro entry _
      dsimp only
      ac_rfl
    simp only [markedTowerRefinedSourceFullRChildrenNumerator,ite_eq_right zero]
    exact ⟨fun consume => (weighted_table_coalesce_observation _ consume).trans (loop consume).1,
      (loop (fun _ => 0)).2⟩


universe sourceWGraphU
theorem marked_tower_refined_source_full_R_children_numerator_ENTIRE_physical_consumer
    {C : Type sourceWGraphU} {h : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (size proper free factor : Nat) (exhaust : size=free+proper)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedSourceFullRChildrenNumerator vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free factor cache).1 consume=
      (factor : Int)*
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none).elements.map (fun graph =>
        weightedTableObservation
          (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
            (markedTowerFlatRefinedChildWord vertices graph.val h children none) size proper free)
          (fun child => consume (sortedMassList
            (((markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) none).map Prod.fst)++child.2.2))))).sum := by
  rw [(marked_tower_refined_source_full_R_children_numerator_ENTIRE_execution _ _ _ _ _ _ _ cache valid).1,
    marked_tower_refined_R_children_numerator_ENTIRE_physical_consumer vertices colors size proper free exhaust
      _ (markedTowerRefinedFFOrbitView cache.orbits) valid.runtime.orbits consume]


/-- Empty actual FF/TT state discharges every cache premise for ALL returned
W graph/signature fibers. There is no supplied W/census/cache oracle. -/
theorem marked_tower_refined_source_full_W_ENTIRE_cold_original_output_fiber
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (wanted : MarkedTowerRefinedSourceSignature) :
    let run := markedTowerRefinedSourceFullW size marks em depth (markedTowerRefinedFullColdContext F G K V)
    weightedTableLookup run.1 wanted=
      (if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
        ((if em then 1 else size-marks : Nat) : Int)*
          (finiteCardinality ⟨subtypeListing (markedTowerNumericHierarchyGraphDataListing (size,marks,em) depth)
            (fun data => markedTowerNumericHierarchyGraphDataSignature (size,marks,em) depth data=wanted)⟩ : Int)
       else 0) ∧ MarkedTowerRefinedFullModels run.2 :=
  ⟨marked_tower_refined_source_full_W_ENTIRE_original_graph_output_fiber size marks em depth positive
      (markedTowerRefinedFullColdContext F G K V) (marked_tower_refined_full_ENTIRE_cold_models F G K V) wanted,
    (marked_tower_refined_source_full_W_ENTIRE_execution size marks em depth positive
      (markedTowerRefinedFullColdContext F G K V) (marked_tower_refined_full_ENTIRE_cold_models F G K V)).2⟩

/-- A real Wd hit returns the complete stored table and skips every recursive
source DP, orbit, lift and child operation, even at zero recursion fuel. -/
theorem marked_tower_refined_source_full_W_fuel_ENTIRE_hit
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedFullContext F G K V)
    (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (hit : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt=some table) :
    markedTowerRefinedSourceFullWFuel fuel size marks em depth cache=(table,cache) := by
  cases fuel <;> simp only [markedTowerRefinedSourceFullWFuel,hit,Option.getD_some]

theorem marked_tower_refined_source_full_W_ENTIRE_stored
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedFullContext F G K V) :
    let run := markedTowerRefinedSourceFullW size marks em depth cache
    markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) run.2.tt=some run.1 := by
  cases hit : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
  | some table => simp only [markedTowerRefinedSourceFullW,markedTowerRefinedSourceFullWFuel,hit]
  | none =>
    simp only [markedTowerRefinedSourceFullW,markedTowerRefinedSourceFullWFuel,hit]
    let run := markedTowerRefinedSourceFullWOut (markedTowerRefinedSourceFullWFuel size) size marks em depth cache
    have assigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedDegreeWSelect
      (fun entry => MarkedTowerRefinedDegreeTTEntry.wd (K:=K) (V:=V) entry.1 entry.2) (fun _ => rfl)
      (size,marks,em,depth) run.1 run.2.tt
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedDegreeWSelect (size,marks,em,depth)
      (markedTowerRefinedFullStoreW (size,marks,em,depth) run.1 run.2).tt
    exact lookup.trans ((congrArg (markedTowerSourceMemoFind (size,marks,em,depth)) assigned).trans
      (marked_tower_source_memo_ENTIRE_stored_find _ _ _))

theorem marked_tower_refined_source_full_W_ENTIRE_repeat
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedFullContext F G K V) :
    let run := markedTowerRefinedSourceFullW size marks em depth cache
    markedTowerRefinedSourceFullW size marks em depth run.2=(run.1,run.2) :=
  marked_tower_refined_source_full_W_fuel_ENTIRE_hit (size+1) size marks em depth _ _
    (marked_tower_refined_source_full_W_ENTIRE_stored size marks em depth cache)
theorem marked_tower_refined_source_full_R_children_numerator_ENTIRE_original_graph_source_census
    {C : Type sourceWGraphU} {h : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (size proper free factor : Nat) (exhaust : size=free+proper)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedSourceFullRChildrenNumerator vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free factor cache).1 consume=
      (factor : Int)*
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none).elements.map (fun graph =>
        ((markedTowerNumericWChildRowIteration
          (markedTowerFlatRefinedChildWord vertices graph.val h children none).length size proper).map (fun rows =>
          (markedTowerRefinedOrderedGraphChildrenLabelFactor rows free proper : Int)*
            markedTowerRefinedOrderedGraphChildrenSourceObservation 0 rows
              (markedTowerFlatRefinedChildWord vertices graph.val h children none) (markedTowerRefinedChildrenZero 0)
              (fun child => consume (sortedMassList
                (((markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) none).map Prod.fst)++child.2.2))))).sum)).sum ∧
    MarkedTowerRefinedFullModels (markedTowerRefinedSourceFullRChildrenNumerator vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free factor cache).2 := by
  refine ⟨?_,(marked_tower_refined_source_full_R_children_numerator_ENTIRE_execution _ _ _ _ _ _ _ cache valid).2⟩
  rw [marked_tower_refined_source_full_R_children_numerator_ENTIRE_physical_consumer vertices colors size proper free factor exhaust cache valid consume]
  apply congrArg (fun total : Int => (factor : Int)*total)
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  exact marked_tower_refined_children_DP_ENTIRE_original_graph_source_census _ _ _ _ _ _


end ReducibleFlow.Formal


-- FR590: source-row flat-first root/public original graph and signed-output census.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
variable {F G K V : Type}

noncomputable def markedTowerRootSourceRowsFullGroupNumerator {F G K V : Type}
    (plain proper sigma j sing : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedFullContext F G K V) :=
  if proper-sigma<j then ([],cache) else
    if plain+proper-sigma-sing<2*j then ([],cache) else
      markedTowerRefinedSourceFullRChildrenNumerator (1+sigma+sing+j) j sigma
        (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache


noncomputable def markedTowerRootSourceRowsFullDividedGroup {F G K V : Type}
    (plain proper sigma j sing : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedFullContext F G K V) :=
  let run := markedTowerRootSourceRowsFullGroupNumerator plain proper sigma j sing cache
  ((weightedTableCoalesce run.1).map (fun entry => (entry.1,entry.2/(Factorial j : Int))),run.2)


noncomputable def markedTowerRootSourceRowsFullFlat {F G K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedFullContext F G K V) :=
  let run := markedTowerRefinedSourceFullRQuery (plain+proper+1) 0 proper cache
  (weightedTablePushforward Prod.snd run.1,run.2)


noncomputable def markedTowerRootSourceRowsFullPositive {F G K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedFullContext F G K V) :=
  markedTowerLevelStateFlatMap (fun row : Nat×Nat×Nat =>
    markedTowerRootSourceRowsFullDividedGroup plain proper row.1 row.2.1 row.2.2)
    (markedTowerRootSourceGroups plain proper) cache


noncomputable def markedTowerRootSourceRowsFullMiss {F G K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedFullContext F G K V) :=
  let flat := markedTowerRootSourceRowsFullFlat plain proper cache
  let nonflat := markedTowerRootSourceRowsFullPositive plain proper flat.2
  (weightedTableCompact (flat.1++nonflat.1),nonflat.2)


/-- Value bridge to the protected original runtime theorem. The source-row
execution retains its own actual state; cache lists are not identified. -/
theorem marked_tower_refined_source_full_R_children_ENTIRE_runtime_observation
    (m j sigma size proper free factor : Nat) (cache : MarkedTowerRefinedFullContext F G K V)
    (valid : MarkedTowerRefinedFullModels cache) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedSourceFullRChildrenNumerator m j sigma size proper free factor cache).1 consume=
      weightedTableObservation (markedTowerRefinedRuntimeRChildrenNumerator m j sigma size proper free factor
        (markedTowerRefinedDegreeRuntimeView (markedTowerRefinedFullView cache))).1 consume :=
  ((marked_tower_refined_source_full_R_children_numerator_ENTIRE_execution m j sigma size proper free factor cache valid).1 consume).trans
    ((marked_tower_refined_runtime_R_children_numerator_ENTIRE_execution m j sigma size proper free factor
      (markedTowerRefinedDegreeRuntimeView (markedTowerRefinedFullView cache)) valid.runtime).1 consume).symm

/-- The actual flat source R call runs first and retains its complete FF state
in the real TT caller, before any positive-J group is visited. -/
theorem marked_tower_root_R_ENTIRE_source_rows_full_flat_cache
    (plain proper : Nat) (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRootSourceRowsFullFlat plain proper cache).1 consume=
      weightedTableObservation (markedTowerRefinedRootFlatDegreeBoundary (plain+proper+1) proper
        (markedTowerRefinedFFOrbitView cache.orbits)).1 consume ∧
      MarkedTowerRefinedFullModels (markedTowerRootSourceRowsFullFlat plain proper cache).2 := by
  have run := marked_tower_refined_source_full_ENTIRE_R_dictionary (plain+proper+1) 0 proper cache valid
  have native := marked_tower_refined_R_orbit_cached_ENTIRE_dictionary (plain+proper+1) 0 proper
    (markedTowerRefinedFFOrbitView cache.orbits) valid.runtime.orbits
  refine ⟨?_,run.2.1⟩
  unfold markedTowerRootSourceRowsFullFlat markedTowerRefinedRootFlatDegreeBoundary
  simp only [weighted_table_pushforward_observation]
  exact marked_tower_source_table_ENTIRE_permutation_observation _ _ (run.1.trans native.1.symm) _

theorem marked_tower_root_R_ENTIRE_source_guarded_rows_full_group_observation
    (plain proper sigma j sing : Nat) (sigmaBound : sigma≤proper)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache) (consume : List Nat → Int) :
    let run := markedTowerRootSourceRowsFullGroupNumerator plain proper sigma j sing cache
    weightedTableObservation run.1 consume/(Factorial j : Int)=
      markedTowerRootSourceGuardedGroupObservation plain proper sigma j sing (markedTowerRefinedFFOrbitView cache.orbits) consume ∧
      MarkedTowerRefinedFullModels run.2 := by
  dsimp only
  unfold markedTowerRootSourceRowsFullGroupNumerator markedTowerRootSourceGuardedGroupObservation
  by_cases marks : proper-sigma<j
  · rw [ite_eq_left marks,ite_eq_left marks]
    exact ⟨by simp [weightedTableObservation],valid⟩
  · rw [ite_eq_right marks,ite_eq_right marks]
    by_cases size : plain+proper-sigma-sing<2*j
    · rw [ite_eq_left size,ite_eq_left size]
      exact ⟨by simp [weightedTableObservation],valid⟩
    · rw [ite_eq_right size,ite_eq_right size]
      have run := marked_tower_refined_source_full_R_children_numerator_ENTIRE_execution (1+sigma+sing+j) j sigma
        (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache valid
      by_cases own : plain<sing
      · have factor : Binomial plain sing*Binomial proper sigma=0 := by rw [binomial_above plain sing own,Nat.zero_mul]
        refine ⟨?_,run.2⟩
        rw [run.1 consume,factor,marked_tower_root_R_ENTIRE_group_oversize_own_zero plain proper sigma j sing own]
        simp only [Int.natCast_zero,Int.zero_mul,Int.zero_ediv]
      · have pools : plain+proper-sigma-sing=(plain-sing)+(proper-sigma) := by omega
        have order : 1+sigma+sing+j=sing+sigma+j+1 := by omega
        refine ⟨?_,run.2⟩
        rw [run.1 consume,pools,order]
        rfl


theorem marked_tower_root_R_ENTIRE_source_rows_full_group_divisible
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    (Factorial j : Int)∣weightedTableObservation
      (markedTowerRootSourceRowsFullGroupNumerator plain proper sigma j sing cache).1 consume := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  change (Factorial j : Int)∣weightedTableObservation
    (markedTowerRootSourceRowsFullGroupNumerator plain proper sigma j sing cache).1 consume
  unfold markedTowerRootSourceRowsFullGroupNumerator
  split
  · exact ⟨0,by simp [weightedTableObservation]⟩
  · split
    · exact ⟨0,by simp [weightedTableObservation]⟩
    · by_cases own : plain<sing
      · have run := marked_tower_refined_source_full_R_children_numerator_ENTIRE_execution (1+sigma+sing+j) j sigma
          (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache valid
        have factor : Binomial plain sing*Binomial proper sigma=0 := by rw [binomial_above plain sing own,Nat.zero_mul]
        rw [run.1 consume,factor,Int.natCast_zero,Int.zero_mul]
        exact ⟨0,by simp⟩
      · have pools : plain+proper-sigma-sing=(plain-sing)+(proper-sigma) := by
          change sigma≤proper at sigmaBound; omega
        have order : 1+sigma+sing+j=sing+sigma+j+1 := by omega
        rw [pools,order]
        have counted := marked_tower_root_R_ENTIRE_runtime_original_group_exact_division vertices header marks
          sigma j sing (by omega) (by change j≤proper at arityBound; change j<plain+proper+1; omega)
          (by change sing<plain+1; omega)
          (markedTowerRefinedDegreeRuntimeView (markedTowerRefinedFullView cache)) valid.runtime consume
        rw [marked_tower_refined_source_full_R_children_ENTIRE_runtime_observation _ _ _ _ _ _ _ cache valid consume]
        exact ⟨_,counted.1⟩


theorem marked_tower_root_R_ENTIRE_source_rows_full_divided_group
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceRowsFullDividedGroup plain proper sigma j sing cache
    weightedTableObservation run.1 consume=
      markedTowerRootSourceGuardedGroupObservation plain proper sigma j sing (markedTowerRefinedFFOrbitView cache.orbits) consume ∧
      MarkedTowerRefinedFullModels run.2 := by
  dsimp only
  have run := marked_tower_root_R_ENTIRE_source_guarded_rows_full_group_observation
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing sigmaBound cache valid consume
  refine ⟨?_,run.2⟩
  unfold markedTowerRootSourceRowsFullDividedGroup
  rw [marked_tower_refined_ENTIRE_exact_quotient_observation _
    (marked_tower_source_table_coalesce_ENTIRE_unique _) _
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _)))
    (fun key => by
      unfold weightedTableLookup
      rw [weighted_table_coalesce_observation]
      exact marked_tower_root_R_ENTIRE_source_rows_full_group_divisible vertices header marks sigma j sing
        sigmaBound arityBound cache valid _) consume,weighted_table_coalesce_observation]
  exact run.1


theorem marked_tower_root_R_ENTIRE_source_rows_full_positive_execution
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache reference : (MarkedTowerRefinedFullContext F G K V))
    (valid : MarkedTowerRefinedFullModels cache) (referenceValid : MarkedTowerRefinedFullModels reference)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceRowsFullPositive plain proper cache
    weightedTableObservation run.1 consume=
      markedTowerRootSourceGuardedPositiveObservation plain proper (markedTowerRefinedFFOrbitView reference.orbits) consume ∧
      MarkedTowerRefinedFullModels run.2 := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  let groups := markedTowerRootSourceGroups plain proper
  let visit := fun row : Nat×Nat×Nat =>
    markedTowerRootSourceRowsFullDividedGroup (F:=F) (G:=G) (K:=K) (V:=V) plain proper row.1 row.2.1 row.2.2
  have correct : ∀ row∈groups,∀ state,MarkedTowerRefinedFullModels state →
      weightedTableObservation (visit row state).1 consume=
        weightedTableObservation (visit row reference).1 consume ∧
        MarkedTowerRefinedFullModels (visit row state).2 := by
    intro row member state stateValid
    have bounds := marked_tower_root_R_ENTIRE_source_group_bounds plain proper row member
    have first := marked_tower_root_R_ENTIRE_source_rows_full_divided_group vertices header marks row.1 row.2.1 row.2.2
      bounds.1 bounds.2.2.1 state stateValid consume
    have second := marked_tower_root_R_ENTIRE_source_rows_full_divided_group vertices header marks row.1 row.2.1 row.2.2
      bounds.1 bounds.2.2.1 reference referenceValid consume
    have same := marked_tower_root_R_ENTIRE_source_guarded_group_cache_independent plain proper row.1 row.2.1 row.2.2
      (markedTowerRefinedFFOrbitView state.orbits) (markedTowerRefinedFFOrbitView reference.orbits) stateValid.runtime.orbits referenceValid.runtime.orbits consume
    exact ⟨first.1.trans (same.trans second.1.symm),first.2⟩
  have run := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedFullModels visit
    (fun row => (visit row reference).1) consume groups correct cache valid
  refine ⟨run.1.trans ?_,run.2⟩
  rw [weighted_table_ENTIRE_flat_map_observation]
  calc
    _=(groups.map (fun row => markedTowerRootSourceGuardedGroupObservation plain proper
        row.1 row.2.1 row.2.2 (markedTowerRefinedFFOrbitView reference.orbits) consume)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro row member
      have bounds := marked_tower_root_R_ENTIRE_source_group_bounds plain proper row member
      exact (marked_tower_root_R_ENTIRE_source_rows_full_divided_group vertices header marks row.1 row.2.1 row.2.2
        bounds.1 bounds.2.2.1 reference referenceValid consume).1
    _=markedTowerRootSourceGuardedPositiveObservation plain proper (markedTowerRefinedFFOrbitView reference.orbits) consume := by
      simp only [groups,markedTowerRootSourceGroups,flat_map_weight_sum_integer,
        List.map_map,Function.comp_def,markedTowerRootSourceGuardedPositiveObservation]


theorem marked_tower_root_R_ENTIRE_source_rows_full_miss_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceRowsFullMiss plain proper cache
    weightedTableObservation run.1 consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum ∧
      MarkedTowerRefinedFullModels run.2 := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  have flat := marked_tower_root_R_ENTIRE_source_rows_full_flat_cache plain proper cache valid consume
  have nonflat := marked_tower_root_R_ENTIRE_source_rows_full_positive_execution vertices header marks
    (markedTowerRootSourceRowsFullFlat plain proper cache).2 cache flat.2 valid consume
  refine ⟨?_,nonflat.2⟩
  unfold markedTowerRootSourceRowsFullMiss
  rw [weighted_table_compact_observation,weighted_table_observation_append,flat.1,nonflat.1]
  exact (marked_tower_root_R_ENTIRE_flat_first_guarded_source_original_graph_census vertices header marks (markedTowerRefinedFFOrbitView cache.orbits)
    valid.runtime.orbits consume).symm


theorem marked_tower_root_R_ENTIRE_source_rows_full_miss_original_output_fiber
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache)
    (wanted : List Nat) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    weightedTableLookup (markedTowerRootSourceRowsFullMiss plain proper cache).1 wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_root_R_ENTIRE_source_rows_full_miss_original_graph_census vertices header marks cache valid _).1.trans
    (finite_listing_indicator_count_integer _ _)


theorem marked_tower_root_R_ENTIRE_source_rows_full_group_divmod
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache)
    (wanted : List Nat) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let numerator := weightedTableLookup (markedTowerRootSourceRowsFullGroupNumerator plain proper sigma j sing cache).1 wanted
    (Factorial j : Int)*weightedTableLookup
      (markedTowerRootSourceRowsFullDividedGroup plain proper sigma j sing cache).1 wanted=numerator ∧
      numerator%(Factorial j : Int)=0 := by
  dsimp only
  have divisible := marked_tower_root_R_ENTIRE_source_rows_full_group_divisible vertices header marks sigma j sing
    sigmaBound arityBound cache valid (fun word => if word=wanted then 1 else 0)
  change (Factorial j : Int)∣weightedTableLookup _ wanted at divisible
  constructor
  · unfold markedTowerRootSourceRowsFullDividedGroup
    rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_source_table_coalesce_ENTIRE_unique _) (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
    unfold weightedTableLookup
    rw [weighted_table_coalesce_observation]
    exact Int.mul_ediv_cancel' divisible
  · obtain ⟨multiple,same⟩ := divisible
    rw [same]
    exact Int.mul_emod_right _ _


theorem marked_tower_root_R_ENTIRE_source_rows_full_miss_cache_models
    (plain proper : Nat) (cache : (MarkedTowerRefinedFullContext F G K V)) (valid : MarkedTowerRefinedFullModels cache) :
    MarkedTowerRefinedFullModels (markedTowerRootSourceRowsFullMiss plain proper cache).2 := by
  have flat := marked_tower_root_R_ENTIRE_source_rows_full_flat_cache plain proper cache valid (fun _ => 0)
  have loop := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedFullModels
    (fun row : Nat×Nat×Nat => markedTowerRootSourceRowsFullDividedGroup plain proper row.1 row.2.1 row.2.2)
    (fun _ => []) (fun _ => 0) (markedTowerRootSourceGroups plain proper)
    (by
      intro row member state stateValid
      have bound := marked_tower_root_R_ENTIRE_source_group_bounds plain proper row member
      refine ⟨?_,?_⟩
      · simp [weightedTableObservation,sum_map_zero_integer]
      · exact (marked_tower_root_R_ENTIRE_source_guarded_rows_full_group_observation
          plain proper row.1 row.2.1 row.2.2 bound.1 state stateValid (fun _ => 0)).2)
    (markedTowerRootSourceRowsFullFlat plain proper cache).2 flat.2
  exact loop.2

noncomputable def markedTowerRefinedSourceFullPublicDegreeMiss {F G K V : Type} (n s : Int)
    (cache : MarkedTowerRefinedFullContext F G K V) :
    FiniteWeightedTable (List Int)×MarkedTowerRefinedFullContext F G K V :=
  let run := markedTowerRootSourceRowsFullMiss (n-s).toNat (s-1).toNat cache
  (weightedTablePushforward (fun word => word.map Int.ofNat) run.1,run.2)


noncomputable def markedTowerRefinedSourceFullPublicDegreeQuery {F G K V : Type} (n s : Int)
    (cache : MarkedTowerRefinedFullContext F G K V) :
    Except (Int×Int) (FiniteWeightedTable (List Int))×MarkedTowerRefinedFullContext F G K V :=
  if s-1<1 ∨ n<s then (.error (n,s),cache) else
    match markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
    | some table => (.ok (markedTowerRefinedDegreeTableCopy table),cache)
    | none =>
      let loaded := markedTowerRefinedFullDiskLoad cache
      match markedTowerSourceMemoFind (n,s) loaded.1 with
      | some table => (.ok (markedTowerRefinedDegreeTableCopy table),{loaded.2 with tt := (
          markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect (fun entry => .closed entry.1 entry.2)
            (n,s) table loaded.2.tt)})
      | none =>
        let run := markedTowerRefinedSourceFullPublicDegreeMiss n s loaded.2
        (.ok (markedTowerRefinedDegreeTableCopy run.1),{run.2 with tt := (
          markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect (fun entry => .closed entry.1 entry.2)
            (n,s) run.1 run.2.tt)})


/-- Primitive actual full-context closed stores are the same genuine TT
operation as the independently proved degree interface; FF is retained. -/
theorem marked_tower_refined_source_full_public_degree_ENTIRE_closed_store_models
    (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedFullContext F G K V)
    (valid : MarkedTowerRefinedFullModels cache) (correct : MarkedTowerRefinedPublicDegreeTableCorrect key table) :
    MarkedTowerRefinedFullModels (markedTowerRefinedFullStoreClosed key table cache) :=
  marked_tower_refined_public_degree_ENTIRE_closed_store_models key table (markedTowerRefinedFullView cache) valid correct

theorem marked_tower_refined_source_full_public_degree_ENTIRE_closed_stored
    (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedFullContext F G K V) :
    markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect key (markedTowerRefinedFullStoreClosed key table cache).tt=some table :=
  (marked_tower_refined_public_degree_ENTIRE_closed_assignment key table (markedTowerRefinedFullView cache)).2.2.2

/-- Existing signed disk is reused; the absent-file model installs the empty
signed disk. File parsing/getter effects remain a separate required gate. -/
theorem marked_tower_refined_source_full_public_degree_ENTIRE_disk_load_models
    (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache) :
    let run := markedTowerRefinedFullDiskLoad cache
    MarkedTowerSourceMemoModels MarkedTowerRefinedPublicDegreeTableCorrect run.1 ∧
      MarkedTowerRefinedFullModels run.2 := by
  have actual := marked_tower_refined_full_ENTIRE_disk_load_simulation (F:=F) (G:=G) (K:=K) (V:=V) cache
  have reference := marked_tower_refined_public_degree_ENTIRE_disk_load (markedTowerRefinedFullView cache) valid
  refine ⟨actual.1.symm ▸ reference.2.2.2.1,?_⟩
  unfold MarkedTowerRefinedFullModels
  rw [actual.2.1]
  exact reference.2.2.2.2

/-- The computed public fallback now executes source DP rows, full W/root
loops and every actual FF/TT cache update. Its contract ranges over ALL
original physical populations and arbitrary signed output-word consumers. -/
theorem marked_tower_refined_source_full_public_degree_ENTIRE_miss_original_contract
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedFullContext F G K V)
    (valid : MarkedTowerRefinedFullModels cache) :
    MarkedTowerRefinedPublicDegreeTableCorrect (n,s) (markedTowerRefinedSourceFullPublicDegreeMiss n s cache).1 ∧
      MarkedTowerRefinedFullModels (markedTowerRefinedSourceFullPublicDegreeMiss n s cache).2 := by
  constructor
  · constructor
    · have unique : (((markedTowerRootSourceRowsFullMiss (n-s).toNat (s-1).toNat cache).1).map Prod.fst).Nodup :=
        marked_tower_source_table_compact_ENTIRE_unique _
      have mapped := nodup_map_on unique (fun a _ b _ (same : a.map Int.ofNat=b.map Int.ofNat) => by
        have recovered := congrArg (List.map Int.toNat) same
        simp only [List.map_map] at recovered
        change a.map (fun n => n)=b.map (fun n => n) at recovered
        simpa only [List.map_id'] using recovered)
      simpa only [markedTowerRefinedSourceFullPublicDegreeMiss,weightedTablePushforward,List.map_map,Function.comp_def] using mapped
    · intro C vertices header marks sizeEq marksEq consume
      have total := marked_tower_original_root_ENTIRE_proper_color_total vertices header marks
      have plain : (n-s).toNat=(markedTowerNumericProperColorPool vertices header marks false).elements.length := by
        dsimp only at sizeEq marksEq; omega
      have proper : (s-1).toNat=(markedTowerNumericProperColorPool vertices header marks true).elements.length := by
        dsimp only at marksEq; omega
      unfold markedTowerRefinedSourceFullPublicDegreeMiss
      rw [weighted_table_pushforward_observation,plain,proper]
      exact (marked_tower_root_R_ENTIRE_source_rows_full_miss_original_graph_census vertices header marks
        cache valid (fun word => consume (word.map Int.ofNat))).1
  · exact marked_tower_root_R_ENTIRE_source_rows_full_miss_cache_models _ _ cache valid

theorem marked_tower_refined_source_full_public_degree_ENTIRE_invalid
    (n s : Int) (invalid : s-1<1 ∨ n<s) (cache : MarkedTowerRefinedFullContext F G K V) :
    markedTowerRefinedSourceFullPublicDegreeQuery n s cache=(.error (n,s),cache) := by
  simp only [markedTowerRefinedSourceFullPublicDegreeQuery,ite_eq_left invalid]


theorem marked_tower_refined_source_full_public_degree_ENTIRE_closed_hit
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedFullContext F G K V)
    (table : FiniteWeightedTable (List Int))
    (found : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=some table) :
    markedTowerRefinedSourceFullPublicDegreeQuery n s cache=(.ok table,cache) := by
  simp only [markedTowerRefinedSourceFullPublicDegreeQuery,ite_eq_right guard,found,
    marked_tower_refined_public_degree_ENTIRE_copy_content]


theorem marked_tower_refined_source_full_public_degree_ENTIRE_disk_hit
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedFullContext F G K V)
    (absent : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=none)
    (table : FiniteWeightedTable (List Int))
    (found : markedTowerSourceMemoFind (n,s) (markedTowerRefinedFullDiskLoad cache).1=some table) :
    markedTowerRefinedSourceFullPublicDegreeQuery n s cache=
      (.ok table,markedTowerRefinedFullStoreClosed (n,s) table (markedTowerRefinedFullDiskLoad cache).2) := by
  simp only [markedTowerRefinedSourceFullPublicDegreeQuery,ite_eq_right guard,absent,found,
    marked_tower_refined_public_degree_ENTIRE_copy_content,markedTowerRefinedFullStoreClosed]


theorem marked_tower_refined_source_full_public_degree_ENTIRE_miss_route
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedFullContext F G K V)
    (absent : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=none)
    (diskAbsent : markedTowerSourceMemoFind (n,s) (markedTowerRefinedFullDiskLoad cache).1=none) :
    markedTowerRefinedSourceFullPublicDegreeQuery n s cache=
      let run := markedTowerRefinedSourceFullPublicDegreeMiss n s (markedTowerRefinedFullDiskLoad cache).2
      (.ok run.1,markedTowerRefinedFullStoreClosed (n,s) run.1 run.2) := by
  simp only [markedTowerRefinedSourceFullPublicDegreeQuery,ite_eq_right guard,absent,diskAbsent,
    marked_tower_refined_public_degree_ENTIRE_copy_content,markedTowerRefinedFullStoreClosed]


/-- Every valid signed public call returns its exact original-graph table,
retains all complete cache models and stores precisely that table at degclosed.
The computed fallback executes grouped source DP rows through all W/root loops. -/
theorem marked_tower_refined_source_full_public_degree_ENTIRE_valid_execution
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedFullContext F G K V)
    (valid : MarkedTowerRefinedFullModels cache) :
    let run := markedTowerRefinedSourceFullPublicDegreeQuery n s cache
    ∃ table,run.1=.ok table ∧ MarkedTowerRefinedPublicDegreeTableCorrect (n,s) table ∧
      MarkedTowerRefinedFullModels run.2 ∧
      markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) run.2.tt=some table := by
  dsimp only
  cases found : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
  | some table =>
    rw [marked_tower_refined_source_full_public_degree_ENTIRE_closed_hit n s guard cache table found]
    refine ⟨table,rfl,?_,valid,found⟩
    apply marked_tower_source_memo_ENTIRE_find _ (n,s) _ valid.closed table
    exact (marked_tower_namespace_ENTIRE_lookup _ _ _).symm.trans found
  | none =>
    have loaded := marked_tower_refined_source_full_public_degree_ENTIRE_disk_load_models cache valid
    cases diskFound : markedTowerSourceMemoFind (n,s) (markedTowerRefinedFullDiskLoad cache).1 with
    | some table =>
      rw [marked_tower_refined_source_full_public_degree_ENTIRE_disk_hit n s guard cache found table diskFound]
      have correct := marked_tower_source_memo_ENTIRE_find _ (n,s) _ loaded.1 table diskFound
      exact ⟨table,rfl,correct,
        marked_tower_refined_source_full_public_degree_ENTIRE_closed_store_models _ _ _ loaded.2 correct,
        marked_tower_refined_source_full_public_degree_ENTIRE_closed_stored _ _ _⟩
    | none =>
      rw [marked_tower_refined_source_full_public_degree_ENTIRE_miss_route n s guard cache found diskFound]
      have run := marked_tower_refined_source_full_public_degree_ENTIRE_miss_original_contract n s guard
        (markedTowerRefinedFullDiskLoad cache).2 loaded.2
      exact ⟨_,rfl,run.1,
        marked_tower_refined_source_full_public_degree_ENTIRE_closed_store_models _ _ _ run.2 run.1,
        marked_tower_refined_source_full_public_degree_ENTIRE_closed_stored _ _ _⟩

/-- Repeated source public calls return the stored copy and the SAME complete
actual FF/TT state, skipping disk loading and all graph/DP recomputation. -/
theorem marked_tower_refined_source_full_public_degree_ENTIRE_query_repeat
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedFullContext F G K V)
    (valid : MarkedTowerRefinedFullModels cache) :
    let run := markedTowerRefinedSourceFullPublicDegreeQuery n s cache
    ∃ table,run.1=.ok table ∧ markedTowerRefinedSourceFullPublicDegreeQuery n s run.2=(.ok table,run.2) := by
  obtain ⟨table,result,_,_,found⟩ := marked_tower_refined_source_full_public_degree_ENTIRE_valid_execution n s guard cache valid
  exact ⟨table,result,marked_tower_refined_source_full_public_degree_ENTIRE_closed_hit n s guard _ table found⟩

/-- The signed public source interface counts EVERY original labeled graph
and entire hierarchy-inflatable degree word at EVERY physical order. -/
theorem marked_tower_refined_source_full_public_degree_ENTIRE_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache)
    (consume : List Int → Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceFullPublicDegreeQuery vertices.elements.length (proper+1) cache
    ∃ table,run.1=.ok table ∧ (table.map Prod.fst).Nodup ∧ weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum ∧
      MarkedTowerRefinedFullModels run.2 := by
  dsimp only
  have total := marked_tower_original_root_ENTIRE_proper_color_total vertices header marks
  have guard : ¬(((markedTowerNumericProperColorPool vertices header marks true).elements.length+1 : Int)-1<1 ∨
      (vertices.elements.length : Int)<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1) := by omega
  obtain ⟨table,result,correct,models,_⟩ := marked_tower_refined_source_full_public_degree_ENTIRE_valid_execution
    vertices.elements.length ((markedTowerNumericProperColorPool vertices header marks true).elements.length+1) guard cache valid
  exact ⟨table,result,correct.1,correct.2 C vertices header marks rfl rfl consume,models⟩

/-- Every signed word, including absent negative coordinates, has its actual
original graph-fiber cardinality. No finite-prefix output bound is supplied. -/
theorem marked_tower_refined_source_full_public_degree_ENTIRE_original_output_fiber
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedFullContext F G K V) (valid : MarkedTowerRefinedFullModels cache)
    (wanted : List Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceFullPublicDegreeQuery vertices.elements.length (proper+1) cache
    ∃ table,run.1=.ok table ∧ weightedTableLookup table wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat=wanted)⟩ : Int) ∧
      MarkedTowerRefinedFullModels run.2 := by
  obtain ⟨table,result,_,counted,models⟩ := marked_tower_refined_source_full_public_degree_ENTIRE_original_graph_census
    vertices header marks positive cache valid (fun word => if word=wanted then 1 else 0)
  exact ⟨table,result,counted.trans (finite_listing_indicator_count_integer _ _),models⟩

/-- Cold source execution derives every warm-cache assumption from the empty
actual FF/TT state. Actual archive decoding/I/O is a separate required gate. -/
theorem marked_tower_refined_source_full_public_degree_ENTIRE_cold_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (consume : List Int → Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceFullPublicDegreeQuery vertices.elements.length (proper+1)
      (markedTowerRefinedFullColdContext F G K V)
    ∃ table,run.1=.ok table ∧ (table.map Prod.fst).Nodup ∧ weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum ∧
      MarkedTowerRefinedFullModels run.2 :=
  marked_tower_refined_source_full_public_degree_ENTIRE_original_graph_census vertices header marks positive
    (markedTowerRefinedFullColdContext F G K V) (marked_tower_refined_full_ENTIRE_cold_models F G K V) consume

/-- ALL original root graphs, including zero proper marks and the one-header
boundary, start from empty actual FF/TT state with no warm cache premise. -/
theorem marked_tower_root_R_ENTIRE_source_rows_full_cold_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceRowsFullMiss plain proper (markedTowerRefinedFullColdContext F G K V)
    weightedTableObservation run.1 consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum ∧
      MarkedTowerRefinedFullModels run.2 :=
  marked_tower_root_R_ENTIRE_source_rows_full_miss_original_graph_census vertices header marks
    (markedTowerRefinedFullColdContext F G K V) (marked_tower_refined_full_ENTIRE_cold_models F G K V) consume

theorem marked_tower_refined_source_full_public_degree_ENTIRE_cold_original_output_fiber
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length) (wanted : List Int) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedSourceFullPublicDegreeQuery vertices.elements.length (proper+1)
      (markedTowerRefinedFullColdContext F G K V)
    ∃ table,run.1=.ok table ∧ weightedTableLookup table wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat=wanted)⟩ : Int) ∧
      MarkedTowerRefinedFullModels run.2 :=
  marked_tower_refined_source_full_public_degree_ENTIRE_original_output_fiber vertices header marks positive
    (markedTowerRefinedFullColdContext F G K V) (marked_tower_refined_full_ENTIRE_cold_models F G K V) wanted

end ReducibleFlow.Formal


-- FR591: actual dpshapes/dptree/dasm source cache execution and original physical census.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev MarkedTowerRefinedShapeCellKey := (Nat×Nat×Bool)×List (Nat×Bool)
abbrev MarkedTowerRefinedShapeGroups := List (MarkedTowerRefinedSourceFourCounts×FiniteWeightedTable MarkedTowerRefinedShapeCellKey)
/-- Literal dpshapes key retains total ff and rflag, with no embits/exit mask.
The active constructor below supplies the exact flags (true,false). -/
abbrev MarkedTowerRefinedShapeCacheKey := Nat×Nat×Bool

def markedTowerRefinedShapeGroupsObservation (groups : MarkedTowerRefinedShapeGroups)
    (observe : MarkedTowerRefinedSourceFourCounts×MarkedTowerRefinedShapeCellKey → Int) : Int :=
  (groups.map (fun group => weightedTableObservation group.2 (fun output => observe (group.1,output)))).sum

noncomputable def markedTowerRefinedComputedShapeGroups (key : MarkedTowerRefinedShapeCacheKey) : MarkedTowerRefinedShapeGroups :=
  (markedTowerRefinedSourceCountListing key.1).elements.map (fun counts =>
    (counts.val,markedTowerRefinedSourceGroupCell key.1 (key.2.1-bitValue key.2.2) key.2.2 counts.val))

/-- Cache correctness is a complete grouped-dictionary value statement, plus
its genuine dictionary representation. No grammar/output bound is supplied. -/
def MarkedTowerRefinedShapeGroupsCorrect (key : MarkedTowerRefinedShapeCacheKey)
    (groups : MarkedTowerRefinedShapeGroups) : Prop :=
  (groups.map Prod.fst).Nodup ∧ (∀ group∈groups,(group.2.map Prod.fst).Nodup) ∧
    ∀ observe,markedTowerRefinedShapeGroupsObservation groups observe=
      markedTowerRefinedShapeGroupsObservation (markedTowerRefinedComputedShapeGroups key) observe

theorem marked_tower_refined_shape_cache_ENTIRE_computed_groups_correct (key : MarkedTowerRefinedShapeCacheKey) :
    MarkedTowerRefinedShapeGroupsCorrect key (markedTowerRefinedComputedShapeGroups key) := by
  constructor
  · simp only [markedTowerRefinedComputedShapeGroups,List.map_map,Function.comp_def]
    exact nodup_map_on (markedTowerRefinedSourceCountListing key.1).nodup
      (fun a _ b _ equal => Subtype.ext equal)
  · constructor
    · intro group member
      obtain ⟨counts,_,rfl⟩ := List.mem_map.mp member
      exact marked_tower_source_table_coalesce_ENTIRE_unique _
    · intro _; rfl

/-- Source count-cell/mask loop, now supplied by the ACTUAL cached group data.
Exit populations and signed zero-factor skips precede every cell row emission. -/
noncomputable def markedTowerRefinedSolveCachedGroupRows (c allowed : Nat) (groups : MarkedTowerRefinedShapeGroups) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey :=
  groups.flatMap (fun group =>
    (((computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)).elements.filter
      (fun up => decide (((finListing c).elements.filter up).length=group.1.2.2.1+group.1.2.2.2))).flatMap
      (fun up => if markedTowerRefinedSourceSignedMaskFactor (fun i => allowed.testBit i.val) up group.1=0 then []
        else weightedTableScale (markedTowerRefinedSourceSignedMaskFactor (fun i => allowed.testBit i.val) up group.1)
          (weightedTablePushforward (fun output => (output.1.1,markedTowerLevelLiteralPackedMask (List.ofFn up),
            output.1.2.1,output.1.2.2,output.2)) group.2))))

noncomputable def markedTowerRefinedSolveCachedGroups (c allowed : Nat) (groups : MarkedTowerRefinedShapeGroups) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey :=
  weightedTableCoalesce (markedTowerRefinedSolveCachedGroupRows c allowed groups)

/-- Whole source solve is a linear signed consumer of the entire actual
cached count-cell dictionary, including every mask and complete degree word. -/
theorem marked_tower_refined_shape_cache_ENTIRE_solve_group_observation
    (c allowed : Nat) (groups : MarkedTowerRefinedShapeGroups) (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerRefinedSolveCachedGroups c allowed groups) observe=
      markedTowerRefinedShapeGroupsObservation groups (fun pair =>
        ((computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)).elements.map (fun up =>
          markedTowerRefinedSourceSignedMaskFactor (fun i => allowed.testBit i.val) up pair.1*
            observe (pair.2.1.1,markedTowerLevelLiteralPackedMask (List.ofFn up),pair.2.1.2.1,pair.2.1.2.2,pair.2.2))).sum) := by
  rw [markedTowerRefinedSolveCachedGroups,weighted_table_coalesce_observation,
    markedTowerRefinedSolveCachedGroupRows,marked_tower_source_table_ENTIRE_flatMap_observation]
  unfold markedTowerRefinedShapeGroupsObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro group _
  rw [marked_tower_source_table_ENTIRE_flatMap_observation,filtered_weighted_sum_integer]
  rw [marked_tower_child_W_ENTIRE_observation_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro up _
  let coefficient := markedTowerRefinedSourceSignedMaskFactor (fun i : Fin c => allowed.testBit i.val) up group.1
  have factor : weightedTableObservation group.2 (fun output => coefficient*
      observe (output.1.1,markedTowerLevelLiteralPackedMask (List.ofFn up),output.1.2.1,output.1.2.2,output.2))=
      coefficient*weightedTableObservation group.2
        (fun output => observe (output.1.1,markedTowerLevelLiteralPackedMask (List.ofFn up),output.1.2.1,output.1.2.2,output.2)) := by
    unfold weightedTableObservation
    rw [←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro row _
    dsimp only
    ac_rfl
  rw [factor]
  by_cases exits : ((finListing c).elements.filter up).length=group.1.2.2.1+group.1.2.2.2
  · rw [ite_eq_left exits]
    by_cases zero : coefficient=0
    · rw [ite_eq_left zero]
      change 0=coefficient*_
      rw [zero,Int.zero_mul]
    · rw [ite_eq_right zero,weighted_table_scale_observation,weighted_table_pushforward_observation]
  · rw [ite_eq_right exits]
    have zero : coefficient=0 := by
      unfold coefficient markedTowerRefinedSourceSignedMaskFactor
      rw [ite_eq_right exits]
    rw [zero,Int.zero_mul]

theorem marked_tower_refined_shape_cache_ENTIRE_computed_solve_rows
    (c f allowed : Nat) (present : Bool) :
    markedTowerRefinedSolveCachedGroupRows c allowed (markedTowerRefinedComputedShapeGroups (c,f,present))=
      markedTowerRefinedSourceSolveRows c (f-bitValue present) allowed present := by
  simp only [markedTowerRefinedSolveCachedGroupRows,markedTowerRefinedComputedShapeGroups,
    List.flatMap_map,markedTowerRefinedSourceSolveRows]

/-- Actual cached groups, rather than a query oracle or recomputed support,
supply the native raw solve coefficient at EVERY key and signed consumer. -/
theorem marked_tower_refined_shape_cache_ENTIRE_solve_native_dictionary
    (c f allowed : Nat) (present : Bool) (groups : MarkedTowerRefinedShapeGroups)
    (correct : MarkedTowerRefinedShapeGroupsCorrect (c,f,present) groups)
    (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerRefinedSolveCachedGroups c allowed groups) observe=
      weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable c f allowed present) observe := by
  have same := correct.2.2 (fun pair =>
    ((computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)).elements.map (fun up =>
      markedTowerRefinedSourceSignedMaskFactor (fun i => allowed.testBit i.val) up pair.1*
        observe (pair.2.1.1,markedTowerLevelLiteralPackedMask (List.ofFn up),pair.2.1.2.1,pair.2.1.2.2,pair.2.2))).sum)
  rw [marked_tower_refined_shape_cache_ENTIRE_solve_group_observation]
  refine same.trans ?_
  rw [←marked_tower_refined_shape_cache_ENTIRE_solve_group_observation]
  rw [markedTowerRefinedSolveCachedGroups,marked_tower_refined_shape_cache_ENTIRE_computed_solve_rows]
  exact marked_tower_refined_native_ENTIRE_source_native_dictionary c f allowed present observe

/-- The added constructor recognizes exactly the active dpshapes namespace.
All prior typed FF entries remain in the SAME flat dictionary. -/
inductive MarkedTowerRefinedShapeFFEntry (K V : Type) where
  | prior : MarkedTowerRefinedFFEntry K V → MarkedTowerRefinedShapeFFEntry K V
  | shapes : MarkedTowerRefinedShapeCacheKey → MarkedTowerRefinedShapeGroups → MarkedTowerRefinedShapeFFEntry K V

structure MarkedTowerRefinedShapeFFContext (K V : Type) where
  dictionary : List (MarkedTowerRefinedShapeFFEntry K V)
  mapped : List (LevelSlotSignature×FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)

def markedTowerRefinedShapeFFGroupsSelect {K V : Type} : MarkedTowerRefinedShapeFFEntry K V →
    Option (MarkedTowerRefinedShapeCacheKey×MarkedTowerRefinedShapeGroups)
  | .shapes key groups => some (key,groups) | _ => none

def markedTowerRefinedShapeFFLevelSelect {K V : Type} : MarkedTowerRefinedShapeFFEntry K V →
    Option (MarkedTowerLevelRawCacheKey×FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
  | .prior entry => markedTowerRefinedFFLevelSelect entry | _ => none

def markedTowerRefinedShapeFFAssemblySelect {K V : Type} : MarkedTowerRefinedShapeFFEntry K V →
    Option (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
  | .prior entry => markedTowerRefinedFFAssemblySelect entry | _ => none

def markedTowerRefinedShapeFFDPSelect {K V : Type} : MarkedTowerRefinedShapeFFEntry K V →
    Option (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
  | .prior entry => markedTowerRefinedFFDPSelect entry | _ => none

def markedTowerRefinedShapeFFForeignSelect {K V : Type} : MarkedTowerRefinedShapeFFEntry K V → Option (MarkedTowerRefinedFFEntry K V)
  | .prior entry => markedTowerRefinedFFForeignSelect entry | _ => none

/-- Read-only mathematical projections, never an execution-time dictionary
reconstruction or installation. Legitimate group writes are active writes. -/
def markedTowerRefinedShapeFFView {K V : Type} (cache : MarkedTowerRefinedShapeFFContext K V) : MarkedTowerRefinedLevelCache :=
  ⟨markedTowerNamespaceView markedTowerRefinedShapeFFLevelSelect cache.dictionary,cache.mapped,
    ⟨markedTowerNamespaceView markedTowerRefinedShapeFFAssemblySelect cache.dictionary,
      markedTowerNamespaceView markedTowerRefinedShapeFFDPSelect cache.dictionary⟩⟩

def markedTowerRefinedShapeFFForeignView {K V : Type} (cache : MarkedTowerRefinedShapeFFContext K V) :=
  markedTowerNamespaceView markedTowerRefinedShapeFFForeignSelect cache.dictionary

def MarkedTowerRefinedShapeFFModels {K V : Type} (cache : MarkedTowerRefinedShapeFFContext K V) : Prop :=
  MarkedTowerRefinedLevelCacheModels (markedTowerRefinedShapeFFView cache) ∧
    MarkedTowerSourceMemoModels MarkedTowerRefinedShapeGroupsCorrect
      (markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect cache.dictionary)

noncomputable def markedTowerRefinedShapeFFStoreGroups {K V : Type} (key : MarkedTowerRefinedShapeCacheKey)
    (groups : MarkedTowerRefinedShapeGroups) (cache : MarkedTowerRefinedShapeFFContext K V) :=
  {cache with dictionary := (markedTowerNamespaceStore markedTowerRefinedShapeFFGroupsSelect
    (fun entry => .shapes entry.1 entry.2) key groups cache.dictionary)}

noncomputable def markedTowerRefinedShapeFFGroupsCached {K V : Type} (key : MarkedTowerRefinedShapeCacheKey)
    (cache : MarkedTowerRefinedShapeFFContext K V) : MarkedTowerRefinedShapeGroups×MarkedTowerRefinedShapeFFContext K V :=
  match markedTowerNamespaceFind markedTowerRefinedShapeFFGroupsSelect key cache.dictionary with
  | some groups => (groups,cache)
  | none =>
    let groups := markedTowerRefinedComputedShapeGroups key
    (groups,markedTowerRefinedShapeFFStoreGroups key groups cache)

/-- A dpshapes write changes its active namespace alone, in the SAME actual
flat FF array; ordinary level/assembly/DP/mapped and independent flags survive. -/
theorem marked_tower_refined_shape_cache_ENTIRE_groups_assignment
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (groups : MarkedTowerRefinedShapeGroups)
    (cache : MarkedTowerRefinedShapeFFContext K V) :
    markedTowerRefinedShapeFFView (markedTowerRefinedShapeFFStoreGroups key groups cache)=markedTowerRefinedShapeFFView cache ∧
      markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect (markedTowerRefinedShapeFFStoreGroups key groups cache).dictionary=
        markedTowerSourceMemoStore key groups (markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect cache.dictionary) ∧
      markedTowerRefinedShapeFFForeignView (markedTowerRefinedShapeFFStoreGroups key groups cache)=markedTowerRefinedShapeFFForeignView cache := by
  have retained {A : Type} (select : MarkedTowerRefinedShapeFFEntry K V → Option A)
      (outside : ∀ k g,select (.shapes k g)=none) :
      markedTowerNamespaceView select (markedTowerRefinedShapeFFStoreGroups key groups cache).dictionary=
        markedTowerNamespaceView select cache.dictionary :=
    marked_tower_namespace_ENTIRE_other_assignment markedTowerRefinedShapeFFGroupsSelect
      (fun entry => .shapes entry.1 entry.2) select
      (by
        intro entry found
        cases entry with
        | prior _ => simp [markedTowerRefinedShapeFFGroupsSelect] at found
        | shapes k g => exact outside k g)
      (fun entry => outside entry.1 entry.2) key groups cache.dictionary
  refine ⟨?_,?_,retained markedTowerRefinedShapeFFForeignSelect (fun _ _ => rfl)⟩
  · unfold markedTowerRefinedShapeFFView
    rw [retained markedTowerRefinedShapeFFLevelSelect (fun _ _ => rfl),
      retained markedTowerRefinedShapeFFAssemblySelect (fun _ _ => rfl),
      retained markedTowerRefinedShapeFFDPSelect (fun _ _ => rfl)]
    rfl
  · exact marked_tower_namespace_ENTIRE_assignment markedTowerRefinedShapeFFGroupsSelect
      (fun entry => .shapes entry.1 entry.2) (fun _ => rfl) key groups cache.dictionary

/-- Native shape-group hits return the actual stored object. Misses derive
and store its original all-shape DP value, without a warm-cache oracle. -/
theorem marked_tower_refined_shape_cache_ENTIRE_groups_cached_dictionary
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (valid : MarkedTowerRefinedShapeFFModels cache) :
    let run := markedTowerRefinedShapeFFGroupsCached key cache
    MarkedTowerRefinedShapeGroupsCorrect key run.1 ∧ MarkedTowerRefinedShapeFFModels run.2 ∧
      markedTowerRefinedShapeFFView run.2=markedTowerRefinedShapeFFView cache ∧
      markedTowerRefinedShapeFFForeignView run.2=markedTowerRefinedShapeFFForeignView cache := by
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFGroupsSelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerRefinedShapeFFGroupsSelect key cache.dictionary with
  | some groups =>
    have correct := marked_tower_source_memo_ENTIRE_find _ _ _ valid.2 groups (lookup.symm.trans found)
    simp only [markedTowerRefinedShapeFFGroupsCached,found]
    exact ⟨correct,valid,trivial,trivial⟩
  | none =>
    have correct := marked_tower_refined_shape_cache_ENTIRE_computed_groups_correct key
    have assigned := marked_tower_refined_shape_cache_ENTIRE_groups_assignment key (markedTowerRefinedComputedShapeGroups key) cache
    simp only [markedTowerRefinedShapeFFGroupsCached,found]
    refine ⟨correct,⟨?_,?_⟩,assigned.1,assigned.2.2⟩
    · rw [assigned.1]; exact valid.1
    · rw [assigned.2.1]
      exact marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.2 correct

noncomputable def markedTowerRefinedShapeFFStoreDP {K V : Type} (key : MarkedTowerAssemblyCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey) (cache : MarkedTowerRefinedShapeFFContext K V) :=
  {cache with dictionary := (markedTowerNamespaceStore markedTowerRefinedShapeFFDPSelect
    (fun entry => .prior (.dp entry.1 entry.2)) key table cache.dictionary)}

/-- dptree stores preserve dpshapes and every independent refinement/foreign
entry, while the active native DP view is exactly the stored table. -/
theorem marked_tower_refined_shape_cache_ENTIRE_DP_assignment
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (cache : MarkedTowerRefinedShapeFFContext K V) :
    markedTowerRefinedShapeFFView (markedTowerRefinedShapeFFStoreDP key table cache)=
      {markedTowerRefinedShapeFFView cache with assembly := ({(markedTowerRefinedShapeFFView cache).assembly with dptree :=
        (markedTowerSourceMemoStore key table (markedTowerRefinedShapeFFView cache).assembly.dptree)})} ∧
      markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect (markedTowerRefinedShapeFFStoreDP key table cache).dictionary=
        markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect cache.dictionary ∧
      markedTowerRefinedShapeFFForeignView (markedTowerRefinedShapeFFStoreDP key table cache)=markedTowerRefinedShapeFFForeignView cache := by
  have retained {A : Type} (select : MarkedTowerRefinedShapeFFEntry K V → Option A)
      (outside : ∀ k t,select (.prior (.dp k t))=none) :
      markedTowerNamespaceView select (markedTowerRefinedShapeFFStoreDP key table cache).dictionary=
        markedTowerNamespaceView select cache.dictionary :=
    marked_tower_namespace_ENTIRE_other_assignment markedTowerRefinedShapeFFDPSelect
      (fun entry => .prior (.dp entry.1 entry.2)) select
      (by
        intro entry found
        cases entry with
        | shapes k g => simp [markedTowerRefinedShapeFFDPSelect] at found
        | prior entry =>
          cases entry <;> try (simp [markedTowerRefinedShapeFFDPSelect,markedTowerRefinedFFDPSelect] at found)
          exact outside _ _)
      (fun entry => outside entry.1 entry.2) key table cache.dictionary
  have assigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedShapeFFDPSelect
    (fun entry => .prior (.dp entry.1 entry.2)) (fun _ => rfl) key table cache.dictionary
  change markedTowerNamespaceView markedTowerRefinedShapeFFDPSelect
    (markedTowerRefinedShapeFFStoreDP key table cache).dictionary=
      markedTowerSourceMemoStore key table (markedTowerNamespaceView markedTowerRefinedShapeFFDPSelect cache.dictionary) at assigned
  refine ⟨?_,retained markedTowerRefinedShapeFFGroupsSelect (fun _ _ => rfl),
    retained markedTowerRefinedShapeFFForeignSelect (fun _ _ => rfl)⟩
  unfold markedTowerRefinedShapeFFView
  rw [retained markedTowerRefinedShapeFFLevelSelect (fun _ _ => rfl),
    retained markedTowerRefinedShapeFFAssemblySelect (fun _ _ => rfl),assigned]
  rfl

/-- Literal dptree lookup, then actual dpshapes lookup/store on a miss, then
source mask/cell row execution and a dptree store in the SAME FF dictionary. -/
noncomputable def markedTowerRefinedShapeFFDPCached {K V : Type} (key : MarkedTowerAssemblyCacheKey)
    (cache : MarkedTowerRefinedShapeFFContext K V) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedShapeFFContext K V :=
  match markedTowerNamespaceFind markedTowerRefinedShapeFFDPSelect key cache.dictionary with
  | some table => (table,cache)
  | none =>
    let grouped := markedTowerRefinedShapeFFGroupsCached (key.1,key.2.1,key.2.2.2) cache
    let table := markedTowerRefinedSolveCachedGroups key.1 key.2.2.1 grouped.1
    (table,markedTowerRefinedShapeFFStoreDP key table grouped.2)

theorem marked_tower_refined_shape_cache_ENTIRE_DP_cached_dictionary
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (valid : MarkedTowerRefinedShapeFFModels cache) :
    let run := markedTowerRefinedShapeFFDPCached key cache
    MarkedTowerRefinedAssemblyTableCorrect key run.1 ∧ MarkedTowerRefinedShapeFFModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2=markedTowerRefinedShapeFFForeignView cache := by
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFDPSelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerRefinedShapeFFDPSelect key cache.dictionary with
  | some table =>
    have correct := marked_tower_source_memo_ENTIRE_find _ _ _ valid.1.2.2.2 table (lookup.symm.trans found)
    simp only [markedTowerRefinedShapeFFDPCached,found]
    exact ⟨correct,valid,trivial⟩
  | none =>
    have grouped := marked_tower_refined_shape_cache_ENTIRE_groups_cached_dictionary (key.1,key.2.1,key.2.2.2) cache valid
    let table := markedTowerRefinedSolveCachedGroups key.1 key.2.2.1
      (markedTowerRefinedShapeFFGroupsCached (key.1,key.2.1,key.2.2.2) cache).1
    have correct : MarkedTowerRefinedAssemblyTableCorrect key table :=
      marked_tower_refined_shape_cache_ENTIRE_solve_native_dictionary key.1 key.2.1 key.2.2.1 key.2.2.2 _ grouped.1
    have assigned := marked_tower_refined_shape_cache_ENTIRE_DP_assignment key table
      (markedTowerRefinedShapeFFGroupsCached (key.1,key.2.1,key.2.2.2) cache).2
    simp only [markedTowerRefinedShapeFFDPCached,found]
    refine ⟨correct,⟨?_,?_⟩,assigned.2.2.trans grouped.2.2.2⟩
    · rw [assigned.1]
      exact ⟨grouped.2.1.1.1,grouped.2.1.1.2.1,grouped.2.1.1.2.2.1,
        marked_tower_source_memo_ENTIRE_store _ _ _ _ grouped.2.1.1.2.2.2 correct⟩
    · rw [assigned.2.1]
      exact grouped.2.1.2

/-- Every physical assembly/escape coefficient is obtained using the REAL
shape-group cache and dptree cache, including all complete physical words. -/
theorem marked_tower_refined_shape_cache_ENTIRE_DP_original_physical_census
    {K V : Type} (c f allowed : Nat) (ret : Option (Fin f)) (cache : MarkedTowerRefinedShapeFFContext K V)
    (valid : MarkedTowerRefinedShapeFFModels cache) (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    let run := markedTowerRefinedShapeFFDPCached (c,f,allowed,ret.isSome) cache
    weightedTableObservation run.1 observe=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => observe (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape))).sum)).sum ∧
      MarkedTowerRefinedShapeFFModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2=markedTowerRefinedShapeFFForeignView cache := by
  have run := marked_tower_refined_shape_cache_ENTIRE_DP_cached_dictionary (c,f,allowed,ret.isSome) cache valid
  exact ⟨(run.1 observe).trans (marked_tower_refined_assembly_native_raw_ENTIRE_original_observation c f allowed ret observe),run.2⟩

def markedTowerRefinedShapeFFColdContext (K V : Type) : MarkedTowerRefinedShapeFFContext K V := ⟨[],[]⟩

theorem marked_tower_refined_shape_cache_ENTIRE_cold_models (K V : Type) :
    MarkedTowerRefinedShapeFFModels (markedTowerRefinedShapeFFColdContext K V) :=
  ⟨marked_tower_refined_FF_ENTIRE_cold_models K V,marked_tower_source_memo_ENTIRE_empty MarkedTowerRefinedShapeGroupsCorrect⟩

theorem marked_tower_refined_shape_cache_ENTIRE_cold_DP_original_physical_census
    (K V : Type) (c f allowed : Nat) (ret : Option (Fin f)) (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    let run := markedTowerRefinedShapeFFDPCached (c,f,allowed,ret.isSome) (markedTowerRefinedShapeFFColdContext K V)
    weightedTableObservation run.1 observe=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => observe (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape))).sum)).sum ∧
      MarkedTowerRefinedShapeFFModels run.2 ∧ markedTowerRefinedShapeFFForeignView run.2=[] :=
  marked_tower_refined_shape_cache_ENTIRE_DP_original_physical_census c f allowed ret
    (markedTowerRefinedShapeFFColdContext K V) (marked_tower_refined_shape_cache_ENTIRE_cold_models K V) observe

/-- Exact active source tuple: ff and rflag are retained, and the two
refinement flags are exactly true,false. No embits or exit mask is in this key. -/
def markedTowerRefinedShapeCacheLiteralKey (key : MarkedTowerRefinedShapeCacheKey) :
    String×Nat×Nat×Nat×Bool×Bool := ("dpshapes",key.1,key.2.1,bitValue key.2.2,true,false)

theorem marked_tower_refined_shape_cache_ENTIRE_literal_key_injective
    (first second : MarkedTowerRefinedShapeCacheKey) :
    markedTowerRefinedShapeCacheLiteralKey first=markedTowerRefinedShapeCacheLiteralKey second ↔ first=second := by
  rcases first with ⟨c,f,p⟩
  rcases second with ⟨d,g,q⟩
  cases p <;> cases q <;> simp [markedTowerRefinedShapeCacheLiteralKey,Prod.ext_iff,bitValue]

theorem marked_tower_refined_shape_cache_ENTIRE_literal_other_flags_separate
    (key : MarkedTowerRefinedShapeCacheKey) (c f : Nat) (present : Bool) (flags : MarkedTowerRefinedOtherDPFlags) :
    markedTowerRefinedShapeCacheLiteralKey key≠("dpshapes",c,f,bitValue present,flags.val.1,flags.val.2) := by
  intro equal
  have both := congrArg (fun value : String×Nat×Nat×Nat×Bool×Bool => (value.2.2.2.2.1,value.2.2.2.2.2)) equal
  exact flags.property both.symm

/-- Literal shape-group cache hit skips every shape generator and DP cell. -/
theorem marked_tower_refined_shape_cache_ENTIRE_groups_hit
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (groups : MarkedTowerRefinedShapeGroups)
    (hit : markedTowerNamespaceFind markedTowerRefinedShapeFFGroupsSelect key cache.dictionary=some groups) :
    markedTowerRefinedShapeFFGroupsCached key cache=(groups,cache) := by
  simp only [markedTowerRefinedShapeFFGroupsCached,hit]

theorem marked_tower_refined_shape_cache_ENTIRE_groups_stored
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V) :
    let run := markedTowerRefinedShapeFFGroupsCached key cache
    markedTowerNamespaceFind markedTowerRefinedShapeFFGroupsSelect key run.2.dictionary=some run.1 := by
  cases hit : markedTowerNamespaceFind markedTowerRefinedShapeFFGroupsSelect key cache.dictionary with
  | some groups => simp only [markedTowerRefinedShapeFFGroupsCached,hit]
  | none =>
    simp only [markedTowerRefinedShapeFFGroupsCached,hit]
    have assigned := (marked_tower_refined_shape_cache_ENTIRE_groups_assignment key (markedTowerRefinedComputedShapeGroups key) cache).2.1
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFGroupsSelect key
      (markedTowerRefinedShapeFFStoreGroups key (markedTowerRefinedComputedShapeGroups key) cache).dictionary
    exact lookup.trans ((congrArg (markedTowerSourceMemoFind key) assigned).trans
      (marked_tower_source_memo_ENTIRE_stored_find _ _ _))

theorem marked_tower_refined_shape_cache_ENTIRE_groups_repeat
    {K V : Type} (key : MarkedTowerRefinedShapeCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V) :
    let run := markedTowerRefinedShapeFFGroupsCached key cache
    markedTowerRefinedShapeFFGroupsCached key run.2=(run.1,run.2) :=
  marked_tower_refined_shape_cache_ENTIRE_groups_hit key _ _ (marked_tower_refined_shape_cache_ENTIRE_groups_stored key cache)

/-- A real dptree hit skips even the shape-cache lookup/store operation. -/
theorem marked_tower_refined_shape_cache_ENTIRE_DP_hit
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (hit : markedTowerNamespaceFind markedTowerRefinedShapeFFDPSelect key cache.dictionary=some table) :
    markedTowerRefinedShapeFFDPCached key cache=(table,cache) := by
  simp only [markedTowerRefinedShapeFFDPCached,hit]

/-- A dptree miss with a shape-group hit consumes precisely those stored
cells. Thus distinct embits keys reuse one source dpshapes key. -/
theorem marked_tower_refined_shape_cache_ENTIRE_DP_group_hit_route
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (groups : MarkedTowerRefinedShapeGroups)
    (absent : markedTowerNamespaceFind markedTowerRefinedShapeFFDPSelect key cache.dictionary=none)
    (hit : markedTowerNamespaceFind markedTowerRefinedShapeFFGroupsSelect (key.1,key.2.1,key.2.2.2) cache.dictionary=some groups) :
    markedTowerRefinedShapeFFDPCached key cache=
      let table := markedTowerRefinedSolveCachedGroups key.1 key.2.2.1 groups
      (table,markedTowerRefinedShapeFFStoreDP key table cache) := by
  simp only [markedTowerRefinedShapeFFDPCached,absent,markedTowerRefinedShapeFFGroupsCached,hit]

theorem marked_tower_refined_shape_cache_ENTIRE_DP_stored
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V) :
    let run := markedTowerRefinedShapeFFDPCached key cache
    markedTowerNamespaceFind markedTowerRefinedShapeFFDPSelect key run.2.dictionary=some run.1 := by
  cases hit : markedTowerNamespaceFind markedTowerRefinedShapeFFDPSelect key cache.dictionary with
  | some table => simp only [markedTowerRefinedShapeFFDPCached,hit]
  | none =>
    simp only [markedTowerRefinedShapeFFDPCached,hit]
    let grouped := markedTowerRefinedShapeFFGroupsCached (key.1,key.2.1,key.2.2.2) cache
    let table := markedTowerRefinedSolveCachedGroups key.1 key.2.2.1 grouped.1
    have assigned := (marked_tower_refined_shape_cache_ENTIRE_DP_assignment key table grouped.2).1
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFDPSelect key
      (markedTowerRefinedShapeFFStoreDP key table grouped.2).dictionary
    exact lookup.trans ((congrArg (fun state : MarkedTowerRefinedLevelCache => markedTowerSourceMemoFind key state.assembly.dptree)
      assigned).trans (marked_tower_source_memo_ENTIRE_stored_find _ _ _))

theorem marked_tower_refined_shape_cache_ENTIRE_DP_repeat
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V) :
    let run := markedTowerRefinedShapeFFDPCached key cache
    markedTowerRefinedShapeFFDPCached key run.2=(run.1,run.2) :=
  marked_tower_refined_shape_cache_ENTIRE_DP_hit key _ _ (marked_tower_refined_shape_cache_ENTIRE_DP_stored key cache)
noncomputable def markedTowerRefinedShapeFFStoreAssembly {K V : Type} (key : MarkedTowerAssemblyCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey) (cache : MarkedTowerRefinedShapeFFContext K V) :=
  {cache with dictionary := (markedTowerNamespaceStore markedTowerRefinedShapeFFAssemblySelect
    (fun entry => .prior (.assembly entry.1 entry.2)) key table cache.dictionary)}

/-- dasm stores preserve dpshapes and every independent refinement/foreign
entry, while the active native DP view is exactly the stored table. -/
theorem marked_tower_refined_shape_cache_ENTIRE_assembly_assignment
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (cache : MarkedTowerRefinedShapeFFContext K V) :
    markedTowerRefinedShapeFFView (markedTowerRefinedShapeFFStoreAssembly key table cache)=
      {markedTowerRefinedShapeFFView cache with assembly := ({(markedTowerRefinedShapeFFView cache).assembly with dasm :=
        (markedTowerSourceMemoStore key table (markedTowerRefinedShapeFFView cache).assembly.dasm)})} ∧
      markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect (markedTowerRefinedShapeFFStoreAssembly key table cache).dictionary=
        markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect cache.dictionary ∧
      markedTowerRefinedShapeFFForeignView (markedTowerRefinedShapeFFStoreAssembly key table cache)=markedTowerRefinedShapeFFForeignView cache := by
  have retained {A : Type} (select : MarkedTowerRefinedShapeFFEntry K V → Option A)
      (outside : ∀ k t,select (.prior (.assembly k t))=none) :
      markedTowerNamespaceView select (markedTowerRefinedShapeFFStoreAssembly key table cache).dictionary=
        markedTowerNamespaceView select cache.dictionary :=
    marked_tower_namespace_ENTIRE_other_assignment markedTowerRefinedShapeFFAssemblySelect
      (fun entry => .prior (.assembly entry.1 entry.2)) select
      (by
        intro entry found
        cases entry with
        | shapes k g => simp [markedTowerRefinedShapeFFAssemblySelect] at found
        | prior entry =>
          cases entry <;> try (simp [markedTowerRefinedShapeFFAssemblySelect,markedTowerRefinedFFAssemblySelect] at found)
          exact outside _ _)
      (fun entry => outside entry.1 entry.2) key table cache.dictionary
  have assigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedShapeFFAssemblySelect
    (fun entry => .prior (.assembly entry.1 entry.2)) (fun _ => rfl) key table cache.dictionary
  change markedTowerNamespaceView markedTowerRefinedShapeFFAssemblySelect
    (markedTowerRefinedShapeFFStoreAssembly key table cache).dictionary=
      markedTowerSourceMemoStore key table (markedTowerNamespaceView markedTowerRefinedShapeFFAssemblySelect cache.dictionary) at assigned
  refine ⟨?_,retained markedTowerRefinedShapeFFGroupsSelect (fun _ _ => rfl),
    retained markedTowerRefinedShapeFFForeignSelect (fun _ _ => rfl)⟩
  unfold markedTowerRefinedShapeFFView
  rw [retained markedTowerRefinedShapeFFLevelSelect (fun _ _ => rfl),
    retained markedTowerRefinedShapeFFDPSelect (fun _ _ => rfl),assigned]
  rfl



/-- Actual dasm hit/store wrapper around the REAL shape-cache DP execution.
External disk decoding/getter side effects remain an explicit separate gate. -/
noncomputable def markedTowerRefinedShapeFFAssemblyRawCached {K V : Type}
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedShapeFFContext K V :=
  match markedTowerNamespaceFind markedTowerRefinedShapeFFAssemblySelect key cache.dictionary with
  | some table => (table,cache)
  | none =>
    match disk key with
    | some table => (table,markedTowerRefinedShapeFFStoreAssembly key table cache)
    | none =>
      let run := markedTowerRefinedShapeFFDPCached key cache
      let table := weightedTableRemoveZeros run.1
      (table,markedTowerRefinedShapeFFStoreAssembly key table run.2)

theorem marked_tower_refined_shape_cache_ENTIRE_assembly_dictionary
    {K V : Type}
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (diskCorrect : ∀ key table,disk key=some table → MarkedTowerRefinedAssemblyTableCorrect key table)
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (valid : MarkedTowerRefinedShapeFFModels cache) :
    let run := markedTowerRefinedShapeFFAssemblyRawCached disk key cache
    MarkedTowerRefinedAssemblyTableCorrect key run.1 ∧ MarkedTowerRefinedShapeFFModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2=markedTowerRefinedShapeFFForeignView cache := by
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFAssemblySelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerRefinedShapeFFAssemblySelect key cache.dictionary with
  | some table =>
    have correct := marked_tower_source_memo_ENTIRE_find _ _ _ valid.1.2.2.1 table (lookup.symm.trans found)
    simp only [markedTowerRefinedShapeFFAssemblyRawCached,found]
    exact ⟨correct,valid,trivial⟩
  | none =>
    cases external : disk key with
    | some table =>
      have correct := diskCorrect key table external
      have assigned := marked_tower_refined_shape_cache_ENTIRE_assembly_assignment key table cache
      simp only [markedTowerRefinedShapeFFAssemblyRawCached,found,external]
      refine ⟨correct,⟨?_,?_⟩,assigned.2.2⟩
      · rw [assigned.1]
        exact ⟨valid.1.1,valid.1.2.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.1.2.2.1 correct,valid.1.2.2.2⟩
      · rw [assigned.2.1]; exact valid.2
    | none =>
      have run := marked_tower_refined_shape_cache_ENTIRE_DP_cached_dictionary key cache valid
      let rows := weightedTableRemoveZeros (markedTowerRefinedShapeFFDPCached key cache).1
      have correct : MarkedTowerRefinedAssemblyTableCorrect key rows := by
        intro observe
        rw [weighted_table_remove_zeros_observation]
        exact run.1 observe
      have assigned := marked_tower_refined_shape_cache_ENTIRE_assembly_assignment key rows (markedTowerRefinedShapeFFDPCached key cache).2
      simp only [markedTowerRefinedShapeFFAssemblyRawCached,found,external]
      refine ⟨correct,⟨?_,?_⟩,assigned.2.2.trans run.2.2⟩
      · rw [assigned.1]
        exact ⟨run.2.1.1.1,run.2.1.1.2.1,
          marked_tower_source_memo_ENTIRE_store _ _ _ _ run.2.1.1.2.2.1 correct,run.2.1.1.2.2.2⟩
      · rw [assigned.2.1]; exact run.2.1.2

theorem marked_tower_refined_shape_cache_ENTIRE_cold_assembly_original_physical_census
    (K V : Type) (c f allowed : Nat) (ret : Option (Fin f)) (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    let run := markedTowerRefinedShapeFFAssemblyRawCached (fun _ => none) (c,f,allowed,ret.isSome)
      (markedTowerRefinedShapeFFColdContext K V)
    weightedTableObservation run.1 observe=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => observe (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape))).sum)).sum ∧
      MarkedTowerRefinedShapeFFModels run.2 ∧ markedTowerRefinedShapeFFForeignView run.2=[] := by
  have run := marked_tower_refined_shape_cache_ENTIRE_assembly_dictionary (fun _ => none)
    (by intro _ _ absent; cases absent) (c,f,allowed,ret.isSome) (markedTowerRefinedShapeFFColdContext K V)
    (marked_tower_refined_shape_cache_ENTIRE_cold_models K V)
  exact ⟨(run.1 observe).trans (marked_tower_refined_assembly_native_raw_ENTIRE_original_observation c f allowed ret observe),run.2⟩

/-- Every dptree miss has obtained its real dpshapes key before the table is
stored, and the subsequent DP store retains exactly that cached group object. -/
theorem marked_tower_refined_shape_cache_ENTIRE_DP_miss_groups_stored
    {K V : Type} (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedShapeFFContext K V)
    (absent : markedTowerNamespaceFind markedTowerRefinedShapeFFDPSelect key cache.dictionary=none) :
    let grouped := markedTowerRefinedShapeFFGroupsCached (key.1,key.2.1,key.2.2.2) cache
    let run := markedTowerRefinedShapeFFDPCached key cache
    markedTowerNamespaceFind markedTowerRefinedShapeFFGroupsSelect (key.1,key.2.1,key.2.2.2) run.2.dictionary=some grouped.1 := by
  simp only [markedTowerRefinedShapeFFDPCached,absent]
  let grouped := markedTowerRefinedShapeFFGroupsCached (key.1,key.2.1,key.2.2.2) cache
  let table := markedTowerRefinedSolveCachedGroups key.1 key.2.2.1 grouped.1
  have retained := (marked_tower_refined_shape_cache_ENTIRE_DP_assignment key table grouped.2).2.1
  have before := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFGroupsSelect (key.1,key.2.1,key.2.2.2) grouped.2.dictionary
  have after := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFGroupsSelect (key.1,key.2.1,key.2.2.2)
    (markedTowerRefinedShapeFFStoreDP key table grouped.2).dictionary
  exact after.trans ((congrArg (markedTowerSourceMemoFind (key.1,key.2.1,key.2.2.2)) retained).trans
    (before.symm.trans (marked_tower_refined_shape_cache_ENTIRE_groups_stored (key.1,key.2.1,key.2.2.2) cache)))

end ReducibleFlow.Formal

-- FR592: active dpshapes state through actual recursive levels and M/R into full FF/TT.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev MarkedTowerRefinedShapeFFLevelQuery (K V : Type) := Nat → Nat → Nat → Bool →
  MarkedTowerRefinedShapeFFContext K V → FiniteWeightedTable MarkedTowerRefinedLevelRawKey×MarkedTowerRefinedShapeFFContext K V

noncomputable def markedTowerRefinedShapeFFStoreLevel {K V : Type} (key : MarkedTowerLevelRawCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) (cache : MarkedTowerRefinedShapeFFContext K V) :=
  {cache with dictionary := (markedTowerNamespaceStore markedTowerRefinedShapeFFLevelSelect
    (fun entry => .prior (.level entry.1 entry.2)) key table cache.dictionary)}

/-- Actual dlvl stores retain active dpshapes/dptree/dasm/mapped and unrelated
refinement/foreign populations in the SAME flat FF dictionary. -/
theorem marked_tower_refined_shape_cache_ENTIRE_level_assignment
    {K V : Type} (key : MarkedTowerLevelRawCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (cache : MarkedTowerRefinedShapeFFContext K V) :
    markedTowerRefinedShapeFFView (markedTowerRefinedShapeFFStoreLevel key table cache)=
      {markedTowerRefinedShapeFFView cache with dlevelG :=
        (markedTowerSourceMemoStore key table (markedTowerRefinedShapeFFView cache).dlevelG)} ∧
      markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect (markedTowerRefinedShapeFFStoreLevel key table cache).dictionary=
        markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect cache.dictionary ∧
      markedTowerRefinedShapeFFForeignView (markedTowerRefinedShapeFFStoreLevel key table cache)=markedTowerRefinedShapeFFForeignView cache := by
  have retained {A : Type} (select : MarkedTowerRefinedShapeFFEntry K V → Option A)
      (outside : ∀ k t,select (.prior (.level k t))=none) :
      markedTowerNamespaceView select (markedTowerRefinedShapeFFStoreLevel key table cache).dictionary=
        markedTowerNamespaceView select cache.dictionary :=
    marked_tower_namespace_ENTIRE_other_assignment markedTowerRefinedShapeFFLevelSelect
      (fun entry => .prior (.level entry.1 entry.2)) select
      (by
        intro entry found
        cases entry with
        | shapes k g => simp [markedTowerRefinedShapeFFLevelSelect] at found
        | prior entry =>
          cases entry <;> try (simp [markedTowerRefinedShapeFFLevelSelect,markedTowerRefinedFFLevelSelect] at found)
          exact outside _ _)
      (fun entry => outside entry.1 entry.2) key table cache.dictionary
  have assigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedShapeFFLevelSelect
    (fun entry => .prior (.level entry.1 entry.2)) (fun _ => rfl) key table cache.dictionary
  change markedTowerNamespaceView markedTowerRefinedShapeFFLevelSelect (markedTowerRefinedShapeFFStoreLevel key table cache).dictionary=
    markedTowerSourceMemoStore key table (markedTowerNamespaceView markedTowerRefinedShapeFFLevelSelect cache.dictionary) at assigned
  refine ⟨?_,retained markedTowerRefinedShapeFFGroupsSelect (fun _ _ => rfl),
    retained markedTowerRefinedShapeFFForeignSelect (fun _ _ => rfl)⟩
  unfold markedTowerRefinedShapeFFView
  rw [assigned,retained markedTowerRefinedShapeFFAssemblySelect (fun _ _ => rfl),retained markedTowerRefinedShapeFFDPSelect (fun _ _ => rfl)]
  rfl

noncomputable def markedTowerRefinedShapeFFLevelAssemblyCached {K V : Type}
    (rows : List LevelSlotSignature) (size : Nat) (present : Bool) :
    MarkedTowerRefinedShapeFFContext K V → FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey×MarkedTowerRefinedShapeFFContext K V :=
  markedTowerRefinedShapeFFAssemblyRawCached (fun _ => none) (rows.length,size,(markedTowerLevelLiteralMaskPair rows).1,present)


theorem marked_tower_refined_shape_cache_ENTIRE_level_assembly_dictionary
    {K V : Type} (rows : List LevelSlotSignature) (size : Nat) (present : Bool)
    (cache : MarkedTowerRefinedShapeFFContext K V)
    (valid : MarkedTowerRefinedShapeFFModels cache) :
    let run := markedTowerRefinedShapeFFLevelAssemblyCached rows size present cache
    (∀ observe,weightedTableObservation run.1 observe=
      weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable rows.length size
        (markedTowerLevelLiteralMaskPair rows).1 present) observe) ∧
      MarkedTowerRefinedShapeFFModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2=markedTowerRefinedShapeFFForeignView cache :=
  marked_tower_refined_shape_cache_ENTIRE_assembly_dictionary (fun _ => none)
    (by intro _ _ absent; cases absent) _ cache valid


noncomputable def markedTowerRefinedShapeFFMappedCached {K V : Type}
    (query : MarkedTowerRefinedShapeFFLevelQuery K V) (signature : LevelSlotSignature) (cache : MarkedTowerRefinedShapeFFContext K V) :
    FiniteWeightedTable MarkedTowerRefinedMappedSlotKey×MarkedTowerRefinedShapeFFContext K V :=
  match markedTowerSourceMemoFind signature cache.mapped with
  | some table => (table,cache)
  | none =>
    let run := query (signature.size-1) (levelSlotRecursiveMarkBudget signature)
      (levelSlotRecursiveChildBudget signature) signature.absorbed cache
    let table := markedTowerRefinedMappedSlotRun signature.rootColor run.1
    (table,{run.2 with mapped := markedTowerSourceMemoStore signature table run.2.mapped})


theorem marked_tower_refined_shape_cache_ENTIRE_mapped_dictionary
    {K V : Type} (bound : Nat) (query : MarkedTowerRefinedShapeFFLevelQuery K V)
    (childCorrect : ∀ size,size<bound → ∀ mu chi present cache,
      MarkedTowerRefinedShapeFFModels cache →
      MarkedTowerRefinedLevelTableCorrect (size,mu,chi,present) (query size mu chi present cache).1 ∧
      MarkedTowerRefinedShapeFFModels (query size mu chi present cache).2 ∧
      markedTowerRefinedShapeFFForeignView (query size mu chi present cache).2=markedTowerRefinedShapeFFForeignView cache)
    (signature : LevelSlotSignature) (smaller : signature.size-1<bound)
    (cache : MarkedTowerRefinedShapeFFContext K V)
    (valid : MarkedTowerRefinedShapeFFModels cache) :
    let run := markedTowerRefinedShapeFFMappedCached query signature cache
    MarkedTowerRefinedMappedTableCorrect signature run.1 ∧
      MarkedTowerRefinedShapeFFModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2=markedTowerRefinedShapeFFForeignView cache := by
  cases found : markedTowerSourceMemoFind signature cache.mapped with
  | some table =>
    have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.1.2.1 table found
    simp only [markedTowerRefinedShapeFFMappedCached,found]
    exact ⟨hit,valid,trivial⟩
  | none =>
    have child := childCorrect (signature.size-1) smaller (levelSlotRecursiveMarkBudget signature)
      (levelSlotRecursiveChildBudget signature) signature.absorbed cache valid
    have correct : MarkedTowerRefinedMappedTableCorrect signature
        (markedTowerRefinedMappedSlotRun signature.rootColor
          (query (signature.size-1) (levelSlotRecursiveMarkBudget signature)
            (levelSlotRecursiveChildBudget signature) signature.absorbed cache).1) :=
      marked_tower_source_table_coalesce_ENTIRE_permutation _ _ (child.1.flatMap_right _)
    simp only [markedTowerRefinedShapeFFMappedCached,found]
    refine ⟨correct,?_,child.2.2⟩
    exact ⟨⟨child.2.1.1.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ child.2.1.1.2.1 correct,child.2.1.1.2.2⟩,child.2.1.2⟩


noncomputable def markedTowerRefinedShapeFFLevelFuel {K V : Type} : Nat → MarkedTowerRefinedShapeFFLevelQuery K V
  | 0,size,mu,chi,present,cache =>
    ((markedTowerNamespaceFind markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present) cache.dictionary).getD [],cache)
  | fuel+1,size,mu,chi,present,cache =>
    match markedTowerNamespaceFind markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present) cache.dictionary with
    | some table => (table,cache)
    | none =>
      let run := markedTowerRefinedCachedMiss
        (markedTowerRefinedShapeFFMappedCached (markedTowerRefinedShapeFFLevelFuel fuel))
        markedTowerRefinedShapeFFLevelAssemblyCached size mu chi present cache
      (run.1,markedTowerRefinedShapeFFStoreLevel (size,mu,chi,present) run.1 run.2)


theorem marked_tower_refined_shape_cache_ENTIRE_level_fuel_dictionary
    {K V : Type} (fuel size mu chi : Nat) (present : Bool) (enough : size<fuel)
    (cache : MarkedTowerRefinedShapeFFContext K V)
    (valid : MarkedTowerRefinedShapeFFModels cache) :
    let run := markedTowerRefinedShapeFFLevelFuel fuel size mu chi present cache
    MarkedTowerRefinedLevelTableCorrect (size,mu,chi,present) run.1 ∧
      MarkedTowerRefinedShapeFFModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2=markedTowerRefinedShapeFFForeignView cache := by
  induction fuel generalizing size mu chi present cache with
  | zero => omega
  | succ fuel ih =>
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present) cache.dictionary
    cases found : markedTowerNamespaceFind markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present) cache.dictionary with
    | some table =>
      have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.1.1 table (lookup.symm.trans found)
      simp only [markedTowerRefinedShapeFFLevelFuel,found]
      exact ⟨hit,valid,trivial⟩
    | none =>
      have smaller : ∀ child,child<size → ∀ m x returned (current : MarkedTowerRefinedShapeFFContext K V),
          MarkedTowerRefinedShapeFFModels current →
          MarkedTowerRefinedLevelTableCorrect (child,m,x,returned)
            (markedTowerRefinedShapeFFLevelFuel fuel child m x returned current).1 ∧
          MarkedTowerRefinedShapeFFModels (markedTowerRefinedShapeFFLevelFuel fuel child m x returned current).2 ∧
          markedTowerRefinedShapeFFForeignView (markedTowerRefinedShapeFFLevelFuel fuel child m x returned current).2=
            markedTowerRefinedShapeFFForeignView current := by
        intro child small m x returned current models
        exact ih child m x returned (by omega) current models
      let models := fun current : MarkedTowerRefinedShapeFFContext K V =>
        MarkedTowerRefinedShapeFFModels current ∧
          markedTowerRefinedShapeFFForeignView current=markedTowerRefinedShapeFFForeignView cache
      have slots : ∀ signature,0<signature.size → signature.size-1<size → ∀ current,models current →
          (∀ observe,weightedTableObservation
            (markedTowerRefinedShapeFFMappedCached (markedTowerRefinedShapeFFLevelFuel fuel) signature current).1 observe=
            weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature) observe) ∧
          ((markedTowerRefinedShapeFFMappedCached (markedTowerRefinedShapeFFLevelFuel fuel) signature current).1=[] ↔
            markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧
          models (markedTowerRefinedShapeFFMappedCached (markedTowerRefinedShapeFFLevelFuel fuel) signature current).2 := by
        intro signature _ small current good
        have run := marked_tower_refined_shape_cache_ENTIRE_mapped_dictionary size
          (markedTowerRefinedShapeFFLevelFuel fuel) smaller signature small current good.1
        have callback := marked_tower_refined_mapped_dictionary_ENTIRE_callback signature _ run.1
        exact ⟨callback.1,callback.2,run.2.1,run.2.2.trans good.2⟩
      have assembly : ∀ rows n returned current,models current →
          (∀ observe,weightedTableObservation (markedTowerRefinedShapeFFLevelAssemblyCached rows n returned current).1 observe=
            weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable rows.length n
              (markedTowerLevelLiteralMaskPair rows).1 returned) observe) ∧
          models (markedTowerRefinedShapeFFLevelAssemblyCached rows n returned current).2 := by
        intro rows n returned current good
        have run := marked_tower_refined_shape_cache_ENTIRE_level_assembly_dictionary rows n returned current good.1
        exact ⟨run.1,run.2.1,run.2.2.trans good.2⟩
      have miss := marked_tower_refined_cached_miss_ENTIRE_original_dictionary size models
        (markedTowerRefinedShapeFFMappedCached (markedTowerRefinedShapeFFLevelFuel fuel))
        markedTowerRefinedShapeFFLevelAssemblyCached slots assembly mu chi present cache ⟨valid,rfl⟩
      have assigned := marked_tower_refined_shape_cache_ENTIRE_level_assignment (size,mu,chi,present)
        (markedTowerRefinedCachedMiss (markedTowerRefinedShapeFFMappedCached (markedTowerRefinedShapeFFLevelFuel fuel))
          markedTowerRefinedShapeFFLevelAssemblyCached size mu chi present cache).1
        (markedTowerRefinedCachedMiss (markedTowerRefinedShapeFFMappedCached (markedTowerRefinedShapeFFLevelFuel fuel))
          markedTowerRefinedShapeFFLevelAssemblyCached size mu chi present cache).2
      simp only [markedTowerRefinedShapeFFLevelFuel,found]
      refine ⟨miss.1,⟨?_,?_⟩,assigned.2.2.trans miss.2.2⟩
      · rw [assigned.1]
        exact ⟨marked_tower_source_memo_ENTIRE_store _ _ _ _ miss.2.1.1.1 miss.1,miss.2.1.1.2⟩
      · rw [assigned.2.1]
        exact miss.2.1.2


noncomputable def markedTowerRefinedShapeFFLevelSource {K V : Type} (size mu chi : Nat) (present : Bool) :
    MarkedTowerRefinedShapeFFContext K V → FiniteWeightedTable MarkedTowerRefinedLevelRawKey×MarkedTowerRefinedShapeFFContext K V :=
  markedTowerRefinedShapeFFLevelFuel (size+1) size mu chi present


theorem marked_tower_refined_shape_cache_ENTIRE_level_dictionary
    {K V : Type} (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedShapeFFContext K V)
    (valid : MarkedTowerRefinedShapeFFModels cache) :
    let run := markedTowerRefinedShapeFFLevelSource size mu chi present cache
    MarkedTowerRefinedLevelTableCorrect (size,mu,chi,present) run.1 ∧
      MarkedTowerRefinedShapeFFModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2=markedTowerRefinedShapeFFForeignView cache :=
  marked_tower_refined_shape_cache_ENTIRE_level_fuel_dictionary (size+1) size mu chi present
    (Nat.lt_succ_self size) cache valid

universe sourceFFu
universe shapeLevelU

theorem marked_tower_refined_shape_cache_ENTIRE_level_original_physical_graph_count
    {C : Type shapeLevelU} {K V : Type} {header : C} (vertices : FiniteListing C)
    {marks children : C → Prop} {ret : Option C} (colors : LevelSlotColorSpec header marks children ret)
    (cache : MarkedTowerRefinedShapeFFContext K V)
    (valid : MarkedTowerRefinedShapeFFModels cache) (wanted : MarkedTowerRefinedLevelRawKey) :
    let run := markedTowerRefinedShapeFFLevelSource (vertices.elements.length-1)
      (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome cache
    weightedTableLookup run.1 wanted=
      (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) ret)
        (fun graph => markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=wanted)⟩ : Int) ∧
      MarkedTowerRefinedShapeFFModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2=markedTowerRefinedShapeFFForeignView cache := by
  have run := marked_tower_refined_shape_cache_ENTIRE_level_dictionary (vertices.elements.length-1)
    (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome cache valid
  refine ⟨?_,run.2⟩
  have lookup : weightedTableLookup
      (markedTowerRefinedShapeFFLevelSource (vertices.elements.length-1)
        (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome cache).1 wanted=
      weightedTableLookup (markedTowerRefinedPrunedColdValue (vertices.elements.length-1)
        (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome) wanted := by
    unfold weightedTableLookup
    exact marked_tower_source_table_ENTIRE_permutation_observation _ _ run.1 _
  exact lookup.trans (marked_tower_refined_pruned_cold_value_ENTIRE_physical_graph_count vertices colors wanted)


theorem marked_tower_refined_shape_cache_ENTIRE_level_payload
    {K V : Type} (size mu chi : Nat) (present : Bool) (guard : mu+chi+bitValue present≤size)
    (cache : MarkedTowerRefinedShapeFFContext K V)
    (valid : MarkedTowerRefinedShapeFFModels cache) :
    let run := markedTowerRefinedShapeFFLevelSource size mu chi present cache
    (∀ entry∈run.1,0<entry.2) ∧ (run.1.map Prod.fst).Nodup ∧
      (∀ key,weightedTableLookup run.1 key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock size mu chi present) key) ∧
      MarkedTowerRefinedShapeFFModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2=markedTowerRefinedShapeFFForeignView cache := by
  have run := marked_tower_refined_shape_cache_ENTIRE_level_dictionary size mu chi present cache valid
  have cold := marked_tower_refined_pruned_cold_value_ENTIRE_dictionary size mu chi present guard
  refine ⟨?_,(run.1.map Prod.fst).nodup_iff.mpr cold.2.1,?_,run.2⟩
  · intro entry member
    exact cold.1 entry (run.1.mem_iff.mp member)
  · intro key
    have same : weightedTableLookup (markedTowerRefinedShapeFFLevelSource size mu chi present cache).1 key=
        weightedTableLookup (markedTowerRefinedPrunedColdValue size mu chi present) key := by
      unfold weightedTableLookup
      exact marked_tower_source_table_ENTIRE_permutation_observation _ _ run.1 _
    exact same.trans (cold.2.2 key)


theorem marked_tower_refined_shape_cache_ENTIRE_cold_original_physical_graph_count
    {C : Type shapeLevelU} (K V : Type) {header : C} (vertices : FiniteListing C)
    {marks children : C → Prop} {ret : Option C} (colors : LevelSlotColorSpec header marks children ret)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    let run := markedTowerRefinedShapeFFLevelSource (vertices.elements.length-1)
      (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome
      (markedTowerRefinedShapeFFColdContext K V)
    weightedTableLookup run.1 wanted=
      (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) ret)
        (fun graph => markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=wanted)⟩ : Int) ∧
      MarkedTowerRefinedShapeFFModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2=[] :=
  marked_tower_refined_shape_cache_ENTIRE_level_original_physical_graph_count vertices colors
    (markedTowerRefinedShapeFFColdContext K V) (marked_tower_refined_shape_cache_ENTIRE_cold_models K V) wanted


/-- Both actual M/R lookup-store caches carry the complete FF dictionary,
including all genuine active dpshapes entries and mapped/other populations. -/
structure MarkedTowerRefinedShapeFFOrbitContext (K V : Type) where
  ff : MarkedTowerRefinedShapeFFContext K V
  dM : List ((Nat×Nat×Nat)×FiniteWeightedTable MarkedTowerRefinedMOrbitKey)
  dR : List ((Nat×Nat×Nat)×FiniteWeightedTable MarkedTowerRefinedROrbitKey)

def markedTowerRefinedShapeFFOrbitView {K V : Type} (cache : MarkedTowerRefinedShapeFFOrbitContext K V) : MarkedTowerRefinedOrbitCache :=
  ⟨cache.dM,cache.dR,markedTowerRefinedShapeFFView cache.ff⟩

def MarkedTowerRefinedShapeFFOrbitModels {K V : Type} (cache : MarkedTowerRefinedShapeFFOrbitContext K V) : Prop :=
  MarkedTowerSourceMemoModels MarkedTowerRefinedMOrbitTableCorrect cache.dM ∧
    MarkedTowerSourceMemoModels MarkedTowerRefinedROrbitTableCorrect cache.dR ∧ MarkedTowerRefinedShapeFFModels cache.ff

theorem marked_tower_refined_shape_cache_ENTIRE_orbit_core_models
    {K V : Type} (cache : MarkedTowerRefinedShapeFFOrbitContext K V) (valid : MarkedTowerRefinedShapeFFOrbitModels cache) :
    MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedShapeFFOrbitView cache) :=
  ⟨valid.1,valid.2.1,valid.2.2.1⟩

noncomputable def markedTowerRefinedShapeFFMOrbitCached {K V : Type} (m j sig : Nat)
    (cache : MarkedTowerRefinedShapeFFOrbitContext K V) :
    FiniteWeightedTable MarkedTowerRefinedMOrbitKey×MarkedTowerRefinedShapeFFOrbitContext K V :=
  match markedTowerSourceMemoFind (m,j,sig) cache.dM with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedShapeFFLevelSource m sig j true cache.ff
    let table := markedTowerRefinedOrbitAggregate markedTowerRefinedMOrbitKey run.1
    (table,{cache with ff := run.2,dM := markedTowerSourceMemoStore (m,j,sig) table cache.dM})


noncomputable def markedTowerRefinedShapeFFROrbitCached {K V : Type} (m j sig : Nat)
    (cache : MarkedTowerRefinedShapeFFOrbitContext K V) :
    FiniteWeightedTable MarkedTowerRefinedROrbitKey×MarkedTowerRefinedShapeFFOrbitContext K V :=
  match markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedShapeFFLevelSource (m-1) sig j false cache.ff
    let table := markedTowerRefinedOrbitAggregate markedTowerRefinedROrbitKey run.1
    (table,{cache with ff := run.2,dR := markedTowerSourceMemoStore (m,j,sig) table cache.dR})


theorem marked_tower_refined_shape_cache_ENTIRE_M_orbit_dictionary
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedShapeFFOrbitContext K V)
    (valid : MarkedTowerRefinedShapeFFOrbitModels cache) :
    let run := markedTowerRefinedShapeFFMOrbitCached m j sig cache
    MarkedTowerRefinedMOrbitTableCorrect (m,j,sig) run.1 ∧
      MarkedTowerRefinedShapeFFOrbitModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2.ff=markedTowerRefinedShapeFFForeignView cache.ff := by
  cases found : markedTowerSourceMemoFind (m,j,sig) cache.dM with
  | some table =>
    have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.1 table found
    simp only [markedTowerRefinedShapeFFMOrbitCached,found]
    exact ⟨hit,valid,trivial⟩
  | none =>
    have run := marked_tower_refined_shape_cache_ENTIRE_level_dictionary m sig j true cache.ff valid.2.2
    have correct := marked_tower_refined_orbit_aggregate_ENTIRE_permutation markedTowerRefinedMOrbitKey _ _ run.1
    simp only [markedTowerRefinedShapeFFMOrbitCached,found]
    refine ⟨correct,?_,run.2.2⟩
    exact ⟨marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.1 correct,valid.2.1,run.2.1⟩


theorem marked_tower_refined_shape_cache_ENTIRE_R_orbit_dictionary
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedShapeFFOrbitContext K V)
    (valid : MarkedTowerRefinedShapeFFOrbitModels cache) :
    let run := markedTowerRefinedShapeFFROrbitCached m j sig cache
    MarkedTowerRefinedROrbitTableCorrect (m,j,sig) run.1 ∧
      MarkedTowerRefinedShapeFFOrbitModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2.ff=markedTowerRefinedShapeFFForeignView cache.ff := by
  cases found : markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table =>
    have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.2.1 table found
    simp only [markedTowerRefinedShapeFFROrbitCached,found]
    exact ⟨hit,valid,trivial⟩
  | none =>
    have run := marked_tower_refined_shape_cache_ENTIRE_level_dictionary (m-1) sig j false cache.ff valid.2.2
    have correct := marked_tower_refined_orbit_aggregate_ENTIRE_permutation markedTowerRefinedROrbitKey _ _ run.1
    simp only [markedTowerRefinedShapeFFROrbitCached,found]
    refine ⟨correct,?_,run.2.2⟩
    exact ⟨valid.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.2.1 correct,run.2.1⟩


theorem marked_tower_refined_shape_cache_ENTIRE_M_original_physical_consumer
    {C : Type shapeLevelU} {K V : Type} {header returned : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec header marks children (some returned)) (cache : MarkedTowerRefinedShapeFFOrbitContext K V)
    (valid : MarkedTowerRefinedShapeFFOrbitModels cache)
    (observe : MarkedTowerRefinedMOrbitKey → Int) :
    let run := markedTowerRefinedShapeFFMOrbitCached (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) (some returned)).elements.map
        (fun graph => observe (markedTowerOriginalRefinedMOrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedShapeFFOrbitModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2.ff=markedTowerRefinedShapeFFForeignView cache.ff := by
  have source := marked_tower_refined_shape_cache_ENTIRE_M_orbit_dictionary (vertices.elements.length-1)
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache valid
  have native := marked_tower_refined_M_orbit_cached_ENTIRE_dictionary (vertices.elements.length-1)
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) (markedTowerRefinedShapeFFOrbitView cache) (marked_tower_refined_shape_cache_ENTIRE_orbit_core_models cache valid)
  have counted := marked_tower_refined_M_orbit_cached_ENTIRE_physical_consumer vertices colors
    (markedTowerRefinedShapeFFOrbitView cache) (marked_tower_refined_shape_cache_ENTIRE_orbit_core_models cache valid) observe
  exact ⟨(marked_tower_source_table_ENTIRE_permutation_observation _ _ (source.1.trans native.1.symm) observe).trans counted.1,source.2⟩


theorem marked_tower_refined_shape_cache_ENTIRE_R_original_physical_consumer
    {C : Type shapeLevelU} {K V : Type} {header : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec header marks children none) (cache : MarkedTowerRefinedShapeFFOrbitContext K V)
    (valid : MarkedTowerRefinedShapeFFOrbitModels cache)
    (observe : MarkedTowerRefinedROrbitKey → Int) :
    let run := markedTowerRefinedShapeFFROrbitCached vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) none).elements.map
        (fun graph => observe (markedTowerOriginalRefinedROrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedShapeFFOrbitModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2.ff=markedTowerRefinedShapeFFForeignView cache.ff := by
  have source := marked_tower_refined_shape_cache_ENTIRE_R_orbit_dictionary vertices.elements.length
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache valid
  have native := marked_tower_refined_R_orbit_cached_ENTIRE_dictionary vertices.elements.length
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) (markedTowerRefinedShapeFFOrbitView cache) (marked_tower_refined_shape_cache_ENTIRE_orbit_core_models cache valid)
  have counted := marked_tower_refined_R_orbit_cached_ENTIRE_physical_consumer vertices colors
    (markedTowerRefinedShapeFFOrbitView cache) (marked_tower_refined_shape_cache_ENTIRE_orbit_core_models cache valid) observe
  exact ⟨(marked_tower_source_table_ENTIRE_permutation_observation _ _ (source.1.trans native.1.symm) observe).trans counted.1,source.2⟩


/-- The empty actual shape-aware FF and M/R state derives every active model. -/
def markedTowerRefinedShapeFFOrbitColdContext (K V : Type) : MarkedTowerRefinedShapeFFOrbitContext K V :=
  ⟨markedTowerRefinedShapeFFColdContext K V,[],[]⟩

theorem marked_tower_refined_shape_cache_ENTIRE_orbit_cold_models (K V : Type) :
    MarkedTowerRefinedShapeFFOrbitModels (markedTowerRefinedShapeFFOrbitColdContext K V) :=
  ⟨marked_tower_source_memo_ENTIRE_empty MarkedTowerRefinedMOrbitTableCorrect,
    marked_tower_source_memo_ENTIRE_empty MarkedTowerRefinedROrbitTableCorrect,
    marked_tower_refined_shape_cache_ENTIRE_cold_models K V⟩

/-- The complete actual caller carries the active shape-cache FF dictionary,
all M/R and helper stores and the SAME heterogeneous TT array. -/
structure MarkedTowerRefinedShapeFullContext (F G K V : Type) where
  orbits : MarkedTowerRefinedShapeFFOrbitContext F G
  lift : MarkedTowerRefinedLiftCache
  options : List (MarkedTowerRefinedChildOptionsCacheKey×FiniteWeightedTable MarkedTowerRefinedSourceSignature)
  children : List (MarkedTowerRefinedChildrenCacheKey×FiniteWeightedTable MarkedTowerRefinedSourceSignature)
  tt : List (MarkedTowerRefinedDegreeTTEntry K V)

def markedTowerRefinedShapeFullView {F G K V : Type} (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    MarkedTowerRefinedDegreeContext K V :=
  ⟨markedTowerRefinedShapeFFOrbitView cache.orbits,cache.lift,cache.options,cache.children,cache.tt⟩

/-- Original graph/cache models plus correctness of every ACTIVE dpshapes
value. The stronger model is derived cold and preserved by actual writes. -/
structure MarkedTowerRefinedShapeFullModels {F G K V : Type} (cache : MarkedTowerRefinedShapeFullContext F G K V) : Prop where
  runtime : MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedDegreeRuntimeView (markedTowerRefinedShapeFullView cache))
  closed : MarkedTowerSourceMemoModels MarkedTowerRefinedPublicDegreeTableCorrect
    (markedTowerNamespaceView markedTowerRefinedDegreeClosedSelect cache.tt)
  disk : ∀ disk,markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt=some disk →
    MarkedTowerSourceMemoModels MarkedTowerRefinedPublicDegreeTableCorrect disk
  groups : MarkedTowerSourceMemoModels MarkedTowerRefinedShapeGroupsCorrect
    (markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect cache.orbits.ff.dictionary)

theorem marked_tower_refined_shape_full_ENTIRE_core_models
    {F G K V : Type} (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedShapeFullModels cache) :
    MarkedTowerRefinedDegreeContextModels (markedTowerRefinedShapeFullView cache) :=
  ⟨valid.runtime,valid.closed,valid.disk⟩

theorem marked_tower_refined_shape_full_ENTIRE_orbit_models
    {F G K V : Type} (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedShapeFullModels cache) :
    MarkedTowerRefinedShapeFFOrbitModels cache.orbits :=
  ⟨valid.runtime.orbits.1,valid.runtime.orbits.2.1,valid.runtime.orbits.2.2,valid.groups⟩

noncomputable def markedTowerRefinedShapeFullMQuery {F G K V : Type} (m j sigma : Nat)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :=
  let run := markedTowerRefinedShapeFFMOrbitCached m j sigma cache.orbits
  (run.1,{cache with orbits := run.2})

noncomputable def markedTowerRefinedShapeFullRQuery {F G K V : Type} (m j sigma : Nat)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :=
  let run := markedTowerRefinedShapeFFROrbitCached m j sigma cache.orbits
  (run.1,{cache with orbits := run.2})

theorem marked_tower_refined_shape_full_ENTIRE_M_dictionary
    {F G K V : Type} (m j sigma : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (valid : MarkedTowerRefinedShapeFullModels cache) :
    let run := markedTowerRefinedShapeFullMQuery m j sigma cache
    MarkedTowerRefinedMOrbitTableCorrect (m,j,sigma) run.1 ∧ MarkedTowerRefinedShapeFullModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2.orbits.ff=markedTowerRefinedShapeFFForeignView cache.orbits.ff ∧ run.2.tt=cache.tt := by
  have run := marked_tower_refined_shape_cache_ENTIRE_M_orbit_dictionary m j sigma cache.orbits
    (marked_tower_refined_shape_full_ENTIRE_orbit_models cache valid)
  refine ⟨run.1,?_,run.2.2,rfl⟩
  exact ⟨⟨marked_tower_refined_shape_cache_ENTIRE_orbit_core_models _ run.2.1,
    valid.runtime.lift,valid.runtime.w,valid.runtime.options,valid.runtime.children⟩,
    valid.closed,valid.disk,run.2.1.2.2.2⟩

theorem marked_tower_refined_shape_full_ENTIRE_R_dictionary
    {F G K V : Type} (m j sigma : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (valid : MarkedTowerRefinedShapeFullModels cache) :
    let run := markedTowerRefinedShapeFullRQuery m j sigma cache
    MarkedTowerRefinedROrbitTableCorrect (m,j,sigma) run.1 ∧ MarkedTowerRefinedShapeFullModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2.orbits.ff=markedTowerRefinedShapeFFForeignView cache.orbits.ff ∧ run.2.tt=cache.tt := by
  have run := marked_tower_refined_shape_cache_ENTIRE_R_orbit_dictionary m j sigma cache.orbits
    (marked_tower_refined_shape_full_ENTIRE_orbit_models cache valid)
  refine ⟨run.1,?_,run.2.2,rfl⟩
  exact ⟨⟨marked_tower_refined_shape_cache_ENTIRE_orbit_core_models _ run.2.1,
    valid.runtime.lift,valid.runtime.w,valid.runtime.options,valid.runtime.children⟩,
    valid.closed,valid.disk,run.2.1.2.2.2⟩

/-- Every original marked-return graph and full M degree-word observation now
feeds TT through real shape-cache writes at every recursive FF assembly depth. -/
theorem marked_tower_refined_shape_full_ENTIRE_M_original_physical_consumer
    {C : Type shapeLevelU} {F G K V : Type} {header returned : C} (vertices : FiniteListing C)
    {marks children : C → Prop} (colors : LevelSlotColorSpec header marks children (some returned))
    (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedShapeFullModels cache)
    (observe : MarkedTowerRefinedMOrbitKey → Int) :
    let run := markedTowerRefinedShapeFullMQuery (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) (some returned)).elements.map
        (fun graph => observe (markedTowerOriginalRefinedMOrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedShapeFullModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2.orbits.ff=markedTowerRefinedShapeFFForeignView cache.orbits.ff ∧ run.2.tt=cache.tt := by
  have counted := marked_tower_refined_shape_cache_ENTIRE_M_original_physical_consumer vertices colors
    cache.orbits (marked_tower_refined_shape_full_ENTIRE_orbit_models cache valid) observe
  have run := marked_tower_refined_shape_full_ENTIRE_M_dictionary (vertices.elements.length-1)
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache valid
  exact ⟨counted.1,run.2⟩

theorem marked_tower_refined_shape_full_ENTIRE_R_original_physical_consumer
    {C : Type shapeLevelU} {F G K V : Type} {header : C} (vertices : FiniteListing C)
    {marks children : C → Prop} (colors : LevelSlotColorSpec header marks children none)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedShapeFullModels cache)
    (observe : MarkedTowerRefinedROrbitKey → Int) :
    let run := markedTowerRefinedShapeFullRQuery vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) none).elements.map
        (fun graph => observe (markedTowerOriginalRefinedROrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedShapeFullModels run.2 ∧
      markedTowerRefinedShapeFFForeignView run.2.orbits.ff=markedTowerRefinedShapeFFForeignView cache.orbits.ff ∧ run.2.tt=cache.tt := by
  have counted := marked_tower_refined_shape_cache_ENTIRE_R_original_physical_consumer vertices colors
    cache.orbits (marked_tower_refined_shape_full_ENTIRE_orbit_models cache valid) observe
  have run := marked_tower_refined_shape_full_ENTIRE_R_dictionary vertices.elements.length
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache valid
  exact ⟨counted.1,run.2⟩

/-- Empty full FF/TT state includes an empty active group namespace, so no
warm group/level/orbit/helper/public/disk oracle supplies the initial model. -/
def markedTowerRefinedShapeFullColdContext (F G K V : Type) : MarkedTowerRefinedShapeFullContext F G K V :=
  ⟨markedTowerRefinedShapeFFOrbitColdContext F G,markedTowerRefinedRuntimeColdCache.lift,[],[],[]⟩

theorem marked_tower_refined_shape_full_ENTIRE_cold_models (F G K V : Type) :
    MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeFullColdContext F G K V) := by
  constructor
  · exact ⟨marked_tower_refined_shape_cache_ENTIRE_orbit_core_models _
      (marked_tower_refined_shape_cache_ENTIRE_orbit_cold_models F G),
      marked_tower_refined_runtime_ENTIRE_cold_models.lift,marked_tower_refined_runtime_ENTIRE_cold_models.w,
      marked_tower_refined_runtime_ENTIRE_cold_models.options,marked_tower_refined_runtime_ENTIRE_cold_models.children⟩
  · exact marked_tower_source_memo_ENTIRE_empty MarkedTowerRefinedPublicDegreeTableCorrect
  · intro disk found
    simp [markedTowerRefinedShapeFullColdContext,markedTowerNamespaceFind] at found
  · exact marked_tower_source_memo_ENTIRE_empty MarkedTowerRefinedShapeGroupsCorrect
theorem marked_tower_refined_shape_cache_ENTIRE_level_fuel_hit
    {K V : Type} (fuel size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedShapeFFContext K V)
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (hit : markedTowerNamespaceFind markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present) cache.dictionary=some table) :
    markedTowerRefinedShapeFFLevelFuel fuel size mu chi present cache=(table,cache) := by
  cases fuel <;> simp only [markedTowerRefinedShapeFFLevelFuel,hit,Option.getD_some]


theorem marked_tower_refined_shape_cache_ENTIRE_level_stored
    {K V : Type} (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedShapeFFContext K V) :
    let run := markedTowerRefinedShapeFFLevelSource size mu chi present cache
    markedTowerNamespaceFind markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present) run.2.dictionary=some run.1 := by
  cases hit : markedTowerNamespaceFind markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present) cache.dictionary with
  | some table => simp only [markedTowerRefinedShapeFFLevelSource,markedTowerRefinedShapeFFLevelFuel,hit]
  | none =>
    simp only [markedTowerRefinedShapeFFLevelSource,markedTowerRefinedShapeFFLevelFuel,hit]
    let run := markedTowerRefinedCachedMiss
      (markedTowerRefinedShapeFFMappedCached (markedTowerRefinedShapeFFLevelFuel size))
      markedTowerRefinedShapeFFLevelAssemblyCached size mu chi present cache
    have assigned := marked_tower_refined_shape_cache_ENTIRE_level_assignment (size,mu,chi,present) run.1 run.2
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedShapeFFLevelSelect (size,mu,chi,present)
      (markedTowerRefinedShapeFFStoreLevel (size,mu,chi,present) run.1 run.2).dictionary
    exact lookup.trans ((congrArg (fun state : MarkedTowerRefinedLevelCache => markedTowerSourceMemoFind (size,mu,chi,present) state.dlevelG)
      assigned.1).trans (marked_tower_source_memo_ENTIRE_stored_find _ _ _))


theorem marked_tower_refined_shape_cache_ENTIRE_level_repeat
    {K V : Type} (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedShapeFFContext K V) :
    let run := markedTowerRefinedShapeFFLevelSource size mu chi present cache
    markedTowerRefinedShapeFFLevelSource size mu chi present run.2=(run.1,run.2) :=
  marked_tower_refined_shape_cache_ENTIRE_level_fuel_hit (size+1) size mu chi present _ _
    (marked_tower_refined_shape_cache_ENTIRE_level_stored size mu chi present cache)


theorem marked_tower_refined_shape_cache_ENTIRE_M_orbit_stored
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedShapeFFOrbitContext K V) :
    let run := markedTowerRefinedShapeFFMOrbitCached m j sig cache
    markedTowerSourceMemoFind (m,j,sig) run.2.dM=some run.1 := by
  cases hit : markedTowerSourceMemoFind (m,j,sig) cache.dM with
  | some table => simp only [markedTowerRefinedShapeFFMOrbitCached,hit]
  | none =>
    simp only [markedTowerRefinedShapeFFMOrbitCached,hit]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _


theorem marked_tower_refined_shape_cache_ENTIRE_R_orbit_stored
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedShapeFFOrbitContext K V) :
    let run := markedTowerRefinedShapeFFROrbitCached m j sig cache
    markedTowerSourceMemoFind (m,j,sig) run.2.dR=some run.1 := by
  cases hit : markedTowerSourceMemoFind (m,j,sig) cache.dR with
  | some table => simp only [markedTowerRefinedShapeFFROrbitCached,hit]
  | none =>
    simp only [markedTowerRefinedShapeFFROrbitCached,hit]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _


theorem marked_tower_refined_shape_cache_ENTIRE_M_orbit_repeat
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedShapeFFOrbitContext K V) :
    let run := markedTowerRefinedShapeFFMOrbitCached m j sig cache
    markedTowerRefinedShapeFFMOrbitCached m j sig run.2=(run.1,run.2) := by
  have stored := marked_tower_refined_shape_cache_ENTIRE_M_orbit_stored m j sig cache
  have hit : ∀ (current : MarkedTowerRefinedShapeFFOrbitContext K V) table,
      markedTowerSourceMemoFind (m,j,sig) current.dM=some table →
        markedTowerRefinedShapeFFMOrbitCached m j sig current=(table,current) := by
    intro current table found
    simp only [markedTowerRefinedShapeFFMOrbitCached,found]
  exact hit _ _ stored


theorem marked_tower_refined_shape_cache_ENTIRE_R_orbit_repeat
    {K V : Type} (m j sig : Nat) (cache : MarkedTowerRefinedShapeFFOrbitContext K V) :
    let run := markedTowerRefinedShapeFFROrbitCached m j sig cache
    markedTowerRefinedShapeFFROrbitCached m j sig run.2=(run.1,run.2) := by
  have stored := marked_tower_refined_shape_cache_ENTIRE_R_orbit_stored m j sig cache
  have hit : ∀ (current : MarkedTowerRefinedShapeFFOrbitContext K V) table,
      markedTowerSourceMemoFind (m,j,sig) current.dR=some table →
        markedTowerRefinedShapeFFROrbitCached m j sig current=(table,current) := by
    intro current table found
    simp only [markedTowerRefinedShapeFFROrbitCached,found]
  exact hit _ _ stored


/-- Cold real shape-aware FF/TT M has no supplied warm group/level/orbit or
helper correctness oracle. Every physical graph and full word is counted. -/
theorem marked_tower_refined_shape_full_ENTIRE_cold_M_original_physical_consumer
    {C : Type shapeLevelU} (F G K V : Type) {header returned : C} (vertices : FiniteListing C)
    {marks children : C → Prop} (colors : LevelSlotColorSpec header marks children (some returned))
    (observe : MarkedTowerRefinedMOrbitKey → Int) :
    let run := markedTowerRefinedShapeFullMQuery (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) (markedTowerRefinedShapeFullColdContext F G K V)
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) (some returned)).elements.map
        (fun graph => observe (markedTowerOriginalRefinedMOrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedShapeFullModels run.2 ∧ markedTowerRefinedShapeFFForeignView run.2.orbits.ff=[] ∧ run.2.tt=[] :=
  marked_tower_refined_shape_full_ENTIRE_M_original_physical_consumer vertices colors
    (markedTowerRefinedShapeFullColdContext F G K V) (marked_tower_refined_shape_full_ENTIRE_cold_models F G K V) observe

theorem marked_tower_refined_shape_full_ENTIRE_cold_R_original_physical_consumer
    {C : Type shapeLevelU} (F G K V : Type) {header : C} (vertices : FiniteListing C)
    {marks children : C → Prop} (colors : LevelSlotColorSpec header marks children none)
    (observe : MarkedTowerRefinedROrbitKey → Int) :
    let run := markedTowerRefinedShapeFullRQuery vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) (markedTowerRefinedShapeFullColdContext F G K V)
    weightedTableObservation run.1 observe=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ children a) none).elements.map
        (fun graph => observe (markedTowerOriginalRefinedROrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedShapeFullModels run.2 ∧ markedTowerRefinedShapeFFForeignView run.2.orbits.ff=[] ∧ run.2.tt=[] :=
  marked_tower_refined_shape_full_ENTIRE_R_original_physical_consumer vertices colors
    (markedTowerRefinedShapeFullColdContext F G K V) (marked_tower_refined_shape_full_ENTIRE_cold_models F G K V) observe

end ReducibleFlow.Formal

-- FR593: actual active shape-cache state through complete source-row W/root/public graph censuses.

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev MarkedTowerRefinedShapeFullWQuery (F G K V : Type) := Nat → Nat → Bool → Nat →
  MarkedTowerRefinedShapeFullContext F G K V → FiniteWeightedTable MarkedTowerRefinedSourceSignature×MarkedTowerRefinedShapeFullContext F G K V

noncomputable def markedTowerRefinedShapeFullStoreW {F G K V : Type} (key : MarkedTowerWCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature) (cache : MarkedTowerRefinedShapeFullContext F G K V) :=
  {cache with tt := (markedTowerNamespaceStore markedTowerRefinedDegreeWSelect
    (fun entry => .wd entry.1 entry.2) key table cache.tt)}

noncomputable def markedTowerRefinedShapeFullChildOptionAt {F G K V : Type} (targets depth : Nat) (flag : Bool)
    (entry : MarkedTowerRefinedSourceSignature × Int) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let signature := entry.1
  let hp := signature.1.take depth
  let op := signature.2.1.take depth
  let ac := hp.sum+(op.map List.length).sum
  if decide (0<ac)=flag then
    let run := markedTowerRefinedLiftCached targets op
      (signature.1.getD depth 0) hp.sum (signature.2.1.getD depth []) cache.lift
    (weightedTableScale entry.2 (weightedTablePushforward
      (fun lifted => (hp,lifted.1,sortedMassList (signature.2.2++lifted.2)))
      (weightedTableRemoveZeros run.1)),{cache with lift := run.2})
  else ([],cache)

noncomputable def markedTowerRefinedShapeFullChildOptions {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (row : MarkedTowerNumericChildRow)
    (depth : Nat) (input : Nat×Bool) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let key := (row,depth,input)
  match markedTowerSourceMemoFind key cache.options with
  | some table => (table,cache)
  | none =>
    let sub := query row.1 row.2.1 row.2.2 (depth+1) cache
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedShapeFullChildOptionAt input.1 depth input.2) sub.1 sub.2
    let table := weightedTableCoalesce run.1
    (table,{run.2 with options := markedTowerSourceMemoStore key table run.2.options})

noncomputable def markedTowerRefinedShapeFullRow {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedShapeFullContext F G K V) :=
  if state.2.2.1<row.1-row.2.1 then ([],cache) else
    let run := markedTowerRefinedShapeFullChildOptions query row depth input cache
    let labels := markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row
    (if labels=0 then [] else weightedTableScale (labels : Int)
      (weightedTablePushforward (markedTowerRefinedChildrenAdvance depth row state) run.1),run.2)

noncomputable def markedTowerRefinedShapeFullTransition {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) : (MarkedTowerRefinedShapeFullContext F G K V) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedShapeFullContext F G K V) :=
  markedTowerLevelStateFlatMap (fun size =>
    markedTowerLevelStateFlatMap (fun marks =>
      markedTowerLevelStateFlatMap (fun em => markedTowerRefinedShapeFullRow query depth input state (size,marks,em))
        boolListing.elements) (List.range' 1 (min state.2.1 size))) (List.range' 2 (state.1-1))

noncomputable def markedTowerRefinedShapeFullStatesStep {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let run := markedTowerLevelStateFlatMap (fun entry current =>
    let next := markedTowerRefinedShapeFullTransition query depth input entry.1 current
    (weightedTableScale entry.2 next.1,next.2)) states cache
  (weightedTableCoalesce run.1,run.2)

noncomputable def markedTowerRefinedShapeFullChildrenDP {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth : Nat) : List (Nat×Bool) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState → (MarkedTowerRefinedShapeFullContext F G K V) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState × (MarkedTowerRefinedShapeFullContext F G K V)
  | [],states,cache => (states,cache)
  | input::inputs,states,cache =>
    let run := markedTowerRefinedShapeFullStatesStep query depth input states cache
    markedTowerRefinedShapeFullChildrenDP query depth inputs run.1 run.2

noncomputable def markedTowerRefinedShapeFullChildren {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth : Nat) (inputs : List (Nat×Bool))
    (size proper free : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let key := (size,proper,inputs.length,depth,free,inputs)
  match markedTowerSourceMemoFind key cache.children with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedShapeFullChildrenDP query depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] cache
    let table := markedTowerRefinedChildrenFinal run.1
    (table,{run.2 with children := markedTowerSourceMemoStore key table run.2.children})

noncomputable def markedTowerRefinedShapeFullMItem {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth size proper free : Nat) (factor : Int)
    (entry : MarkedTowerRefinedMOrbitKey × Int) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let run := markedTowerRefinedShapeFullChildren query depth entry.1.2.1 size proper free cache
  (weightedTableScale entry.2 (weightedTableScale factor
    (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
      (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own) run.1))),run.2)


variable {F G K V : Type}

def MarkedTowerRefinedShapeSourceFullWQueryModels (parent : Nat) (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) : Prop :=
  ∀ size,size<parent → ∀ marks em depth,0<depth → ∀ cache,MarkedTowerRefinedShapeFullModels cache →
    (∀ consume,weightedTableObservation (query size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
    MarkedTowerRefinedShapeFullModels (query size marks em depth cache).2


theorem marked_tower_refined_shape_source_full_child_option_ENTIRE_lift_cache
    (targets depth : Nat) (flag : Bool) (entry : MarkedTowerRefinedSourceSignature × Int)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedShapeFullChildOptionAt targets depth flag entry cache).1 consume=
      entry.2*weightedTableObservation (markedTowerRefinedChildOptionAt targets depth flag entry.1) consume ∧
    MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeFullChildOptionAt targets depth flag entry cache).2 := by
  unfold markedTowerRefinedShapeFullChildOptionAt markedTowerRefinedChildOptionAt
  dsimp only
  split
  · have lifted := marked_tower_refined_lift_cached_ENTIRE_payload targets (entry.1.2.1.take depth)
      (entry.1.1.getD depth 0) (entry.1.1.take depth).sum (entry.1.2.1.getD depth []) cache.lift valid.runtime.lift
    exact ⟨by rw [weighted_table_scale_observation,lifted.1],
      ⟨⟨valid.runtime.orbits,lifted.2,valid.runtime.w,valid.runtime.options,valid.runtime.children⟩,valid.closed,valid.disk,valid.groups⟩⟩
  · exact ⟨(Int.mul_zero _).symm,valid⟩


theorem marked_tower_refined_shape_source_full_child_options_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedShapeSourceFullWQueryModels parent query)
    (row : MarkedTowerNumericChildRow) (smaller : row.1<parent) (depth : Nat) (input : Nat×Bool)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedShapeFullChildOptions query row depth input cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenRowOptions markedTowerNumericMixedEntryHierarchyGraphW depth row input) consume) ∧
    MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeFullChildOptions query row depth input cache).2 := by
  cases found : markedTowerSourceMemoFind (row,depth,input) cache.options with
  | some table =>
    simp only [markedTowerRefinedShapeFullChildOptions,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.runtime.options table found,valid⟩
  | none =>
    let sub := query row.1 row.2.1 row.2.2 (depth+1) cache
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedShapeFullChildOptionAt input.1 depth input.2) sub.1 sub.2
    have called := callback row.1 smaller row.2.1 row.2.2 (depth+1) (by omega) cache valid
    have executed : ∀ consume,weightedTableObservation run.1 consume=
        weightedTableObservation
          (markedTowerRefinedChildrenRowOptions markedTowerNumericMixedEntryHierarchyGraphW depth row input) consume ∧
        MarkedTowerRefinedShapeFullModels run.2 := by
      intro consume
      have loop := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedShapeFullModels
        (markedTowerRefinedShapeFullChildOptionAt input.1 depth input.2)
        (fun entry => weightedTableScale entry.2 (markedTowerRefinedChildOptionAt input.1 depth input.2 entry.1))
        consume sub.1 (fun entry _ current models =>
          (marked_tower_refined_shape_source_full_child_option_ENTIRE_lift_cache input.1 depth input.2 entry current models consume).imp
            (fun h => h.trans (weighted_table_scale_observation _ _ _).symm) id) sub.2 called.2
      refine ⟨loop.1.trans ?_,loop.2⟩
      change weightedTableObservation
        (weightedTableBind sub.1 (markedTowerRefinedChildOptionAt input.1 depth input.2)) consume=_
      rw [weighted_table_bind_observation,called.1]
      exact (marked_tower_refined_child_options_ENTIRE_consumer input.1 depth input.2 _ consume).symm
    have tableCorrect : MarkedTowerRefinedChildOptionsRuntimeTableCorrect (row,depth,input)
        (weightedTableCoalesce run.1) := by
      intro consume
      rw [weighted_table_coalesce_observation]
      exact (executed consume).1
    have last := (executed (fun _ => 0)).2
    simp only [markedTowerRefinedShapeFullChildOptions,found]
    exact ⟨tableCorrect,⟨⟨last.runtime.orbits,last.runtime.lift,last.runtime.w,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ last.runtime.options tableCorrect,last.runtime.children⟩,last.closed,last.disk,last.groups⟩⟩


theorem marked_tower_refined_shape_source_full_row_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedShapeSourceFullWQueryModels parent query)
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState)
    (row : MarkedTowerNumericChildRow) (smaller : row.1<parent)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedShapeFullRow query depth input state row cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenRowTransition markedTowerNumericMixedEntryHierarchyGraphW depth input state row) consume) ∧
    MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeFullRow query depth input state row cache).2 := by
  unfold markedTowerRefinedShapeFullRow markedTowerRefinedChildrenRowTransition
  split
  · exact ⟨fun _ => rfl,valid⟩
  · have run := marked_tower_refined_shape_source_full_child_options_ENTIRE_execution
      query parent callback row smaller depth input cache valid
    refine ⟨?_,run.2⟩
    intro consume
    dsimp only
    split
    · rfl
    · rw [weighted_table_scale_observation,weighted_table_scale_observation,
        weighted_table_pushforward_observation,weighted_table_pushforward_observation,run.1]


theorem marked_tower_refined_shape_source_full_row_ENTIRE_remaining_bound
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    WeightedTableKeyProperty (fun next : MarkedTowerRefinedChildrenState => next.1≤state.1)
      (markedTowerRefinedShapeFullRow query depth input state row cache).1 := by
  unfold markedTowerRefinedShapeFullRow
  split
  · intro entry member; cases member
  · dsimp only
    split
    · intro entry member; cases member
    · intro entry member
      obtain ⟨scaled,inside,rfl⟩ := List.mem_map.mp member
      obtain ⟨original,_,rfl⟩ := List.mem_map.mp inside
      exact Nat.sub_le _ _


theorem marked_tower_refined_shape_source_full_flatMap_ENTIRE_key_property
    {I Out : Type} (visit : I → (MarkedTowerRefinedShapeFullContext F G K V) → FiniteWeightedTable Out × (MarkedTowerRefinedShapeFullContext F G K V))
    (indices : List I) (allowed : Out → Prop)
    (correct : ∀ i∈indices,∀ cache,WeightedTableKeyProperty allowed (visit i cache).1)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    WeightedTableKeyProperty allowed (markedTowerLevelStateFlatMap visit indices cache).1 := by
  induction indices generalizing cache with
  | nil => intro entry member; cases member
  | cons i rest ih =>
    intro entry member
    rcases List.mem_append.mp member with first | later
    · exact correct i List.mem_cons_self cache entry first
    · exact ih (fun j included => correct j (List.mem_cons_of_mem _ included)) _ entry later


theorem marked_tower_refined_shape_source_full_transition_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedShapeSourceFullWQueryModels parent query)
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState) (smaller : state.1<parent)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache)
    (consume : MarkedTowerRefinedChildrenState → Int) :
    weightedTableObservation (markedTowerRefinedShapeFullTransition query depth input state cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenTransition markedTowerNumericMixedEntryHierarchyGraphW depth input state) consume ∧
    MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeFullTransition query depth input state cache).2 := by
  unfold markedTowerRefinedShapeFullTransition markedTowerRefinedChildrenTransition
  apply marked_tower_refined_state_flatMap_ENTIRE_observation
  intro size member current models
  have small := marked_tower_native_ENTIRE_traversed_child_physical_size_smaller parent state.1 size smaller member
  apply marked_tower_refined_state_flatMap_ENTIRE_observation
  intro marks _ current models
  apply marked_tower_refined_state_flatMap_ENTIRE_observation
  intro em _ current models
  have row := marked_tower_refined_shape_source_full_row_ENTIRE_execution query parent callback
    depth input state (size,marks,em) small current models
  exact ⟨row.1 consume,row.2⟩
  all_goals assumption


theorem marked_tower_refined_shape_source_full_transition_ENTIRE_remaining_bound
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    WeightedTableKeyProperty (fun next : MarkedTowerRefinedChildrenState => next.1≤state.1)
      (markedTowerRefinedShapeFullTransition query depth input state cache).1 := by
  unfold markedTowerRefinedShapeFullTransition
  apply marked_tower_refined_shape_source_full_flatMap_ENTIRE_key_property
  intro size _ current
  apply marked_tower_refined_shape_source_full_flatMap_ENTIRE_key_property
  intro marks _ current
  apply marked_tower_refined_shape_source_full_flatMap_ENTIRE_key_property
  intro em _ current
  exact marked_tower_refined_shape_source_full_row_ENTIRE_remaining_bound query depth input state (size,marks,em) current


theorem marked_tower_refined_shape_source_full_states_step_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedShapeSourceFullWQueryModels parent query)
    (depth : Nat) (input : Nat×Bool) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent) states)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedShapeFullStatesStep query depth input states cache).1 consume=
      weightedTableObservation (weightedTableCoalesce (weightedTableBind states
        (markedTowerRefinedChildrenTransition markedTowerNumericMixedEntryHierarchyGraphW depth input))) consume) ∧
    MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeFullStatesStep query depth input states cache).2 := by
  have executed : ∀ consume,
      weightedTableObservation
        (markedTowerLevelStateFlatMap (fun entry current =>
          let next := markedTowerRefinedShapeFullTransition query depth input entry.1 current
          (weightedTableScale entry.2 next.1,next.2)) states cache).1 consume=
        weightedTableObservation (weightedTableBind states
          (markedTowerRefinedChildrenTransition markedTowerNumericMixedEntryHierarchyGraphW depth input)) consume ∧
      MarkedTowerRefinedShapeFullModels
        (markedTowerLevelStateFlatMap (fun entry current =>
          let next := markedTowerRefinedShapeFullTransition query depth input entry.1 current
          (weightedTableScale entry.2 next.1,next.2)) states cache).2 := by
    intro consume
    apply marked_tower_refined_state_flatMap_ENTIRE_observation
    intro entry member current models
    have transitioned := marked_tower_refined_shape_source_full_transition_ENTIRE_execution query parent callback depth input
      entry.1 (bounded entry member) current models consume
    exact ⟨by rw [weighted_table_scale_observation,weighted_table_scale_observation,transitioned.1],transitioned.2⟩
    all_goals assumption
  exact ⟨fun consume => by
    unfold markedTowerRefinedShapeFullStatesStep
    rw [weighted_table_coalesce_observation,weighted_table_coalesce_observation]
    exact (executed consume).1,(executed (fun _ => 0)).2⟩


theorem marked_tower_refined_shape_source_full_states_step_ENTIRE_remaining_bound
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent depth : Nat) (input : Nat×Bool)
    (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent) states)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent)
      (markedTowerRefinedShapeFullStatesStep query depth input states cache).1 := by
  unfold markedTowerRefinedShapeFullStatesStep
  apply weighted_table_coalesce_key_property
  apply marked_tower_refined_shape_source_full_flatMap_ENTIRE_key_property
  intro entry member current next inside
  change next∈weightedTableScale entry.2
    (markedTowerRefinedShapeFullTransition query depth input entry.1 current).1 at inside
  unfold weightedTableScale at inside
  obtain ⟨original,originalMember,rfl⟩ := List.mem_map.mp inside
  have smaller := marked_tower_refined_shape_source_full_transition_ENTIRE_remaining_bound query depth input entry.1 current original originalMember
  have before := bounded entry member
  exact Nat.lt_of_le_of_lt smaller before


theorem marked_tower_refined_shape_source_full_children_DP_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedShapeSourceFullWQueryModels parent query)
    (depth : Nat) (inputs : List (Nat×Bool)) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent) states)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedShapeFullChildrenDP query depth inputs states cache).1 consume=
      weightedTableObservation (markedTowerRefinedChildrenDP
        markedTowerNumericMixedEntryHierarchyGraphW depth inputs states) consume) ∧
    MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeFullChildrenDP query depth inputs states cache).2 := by
  induction inputs generalizing states cache with
  | nil => exact ⟨fun _ => rfl,valid⟩
  | cons input inputs ih =>
    have step := marked_tower_refined_shape_source_full_states_step_ENTIRE_execution query parent callback
      depth input states bounded cache valid
    have remain := marked_tower_refined_shape_source_full_states_step_ENTIRE_remaining_bound query parent depth input states bounded cache
    have later := ih _ remain _ step.2
    refine ⟨?_,later.2⟩
    intro consume
    refine (later.1 consume).trans ?_
    rw [markedTowerRefinedChildrenDP,marked_tower_refined_children_DP_ENTIRE_derivation_quotient,
      marked_tower_refined_children_DP_ENTIRE_derivation_quotient]
    exact step.1 _


theorem marked_tower_refined_shape_source_full_children_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedShapeSourceFullWQueryModels parent query)
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat) (smaller : size<parent)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedShapeFullChildren query depth inputs size proper free cache).1 consume=
      weightedTableObservation (markedTowerRefinedChildrenDictionary
        markedTowerNumericMixedEntryHierarchyGraphW depth inputs size proper free) consume) ∧
    MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeFullChildren query depth inputs size proper free cache).2 := by
  cases found : markedTowerSourceMemoFind (size,proper,inputs.length,depth,free,inputs) cache.children with
  | some table =>
    simp only [markedTowerRefinedShapeFullChildren,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.runtime.children table found rfl,valid⟩
  | none =>
    have bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent)
        [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] := by
      intro entry member
      have same := List.mem_singleton.mp member
      subst entry
      exact smaller
    have executed := marked_tower_refined_shape_source_full_children_DP_ENTIRE_execution query parent callback depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] bounded cache valid
    let run := markedTowerRefinedShapeFullChildrenDP query depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] cache
    have tableCorrect : MarkedTowerRefinedChildrenRuntimeTableCorrect
        (size,proper,inputs.length,depth,free,inputs) (markedTowerRefinedChildrenFinal run.1) := by
      intro _ consume
      rw [markedTowerRefinedChildrenDictionary,marked_tower_refined_children_final_ENTIRE_consumer,
        marked_tower_refined_children_final_ENTIRE_consumer,executed.1]
    simp only [markedTowerRefinedShapeFullChildren,found]
    exact ⟨tableCorrect rfl,⟨⟨executed.2.runtime.orbits,executed.2.runtime.lift,executed.2.runtime.w,executed.2.runtime.options,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ executed.2.runtime.children tableCorrect⟩,executed.2.closed,executed.2.disk,executed.2.groups⟩⟩


theorem marked_tower_refined_shape_source_full_M_item_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (parent : Nat)
    (callback : MarkedTowerRefinedShapeSourceFullWQueryModels parent query)
    (depth size proper free : Nat) (smaller : size<parent) (factor : Int)
    (entry : MarkedTowerRefinedMOrbitKey × Int)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedShapeFullMItem query depth size proper free factor entry cache).1 consume=
      weightedTableObservation (weightedTableScale entry.2 (weightedTableScale factor
        (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
          (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
            (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW
              depth entry.1.2.1 size proper free))))) consume ∧
    MarkedTowerRefinedShapeFullModels
      (markedTowerRefinedShapeFullMItem query depth size proper free factor entry cache).2 := by
  have run := marked_tower_refined_shape_source_full_children_ENTIRE_execution query parent callback depth entry.1.2.1
    size proper free smaller cache valid
  refine ⟨?_,run.2⟩
  unfold markedTowerRefinedShapeFullMItem
  simp only [weighted_table_scale_observation,weighted_table_bind_observation,weighted_table_pushforward_observation,run.1]

noncomputable def markedTowerRefinedShapeSourceFullWTmp {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedShapeFullContext F G K V) :=
  if MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j then ([],cache) else
    let called := markedTowerRefinedShapeFullMQuery (sing+sigma+j+1) j sigma cache
    let current := called.2
    let factor := markedTowerNumericWParentLabelFactor size marks em sigma sing
    if factor=0 then ([],current) else
      let run := markedTowerLevelStateFlatMap
        (markedTowerRefinedShapeFullMItem query depth (size-1-sigma-sing)
          (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))) (factor : Int)) called.1 current
      (weightedTableCoalesce run.1,run.2)


noncomputable def markedTowerRefinedShapeSourceFullWDividedGroup {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let run := markedTowerRefinedShapeSourceFullWTmp query size marks em sigma sing j depth cache
  (run.1.map (fun entry => (entry.1,entry.2/(Factorial j : Int))),run.2)


noncomputable def markedTowerRefinedShapeSourceFullWOut {F G K V : Type}
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (depth : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × (MarkedTowerRefinedShapeFullContext F G K V) :=
  if marks≤size then
    if bitValue em≤marks then
      let run := markedTowerLevelStateFlatMap (fun sigma =>
        markedTowerLevelStateFlatMap (fun j =>
          markedTowerLevelStateFlatMap (fun sing =>
            markedTowerRefinedShapeSourceFullWDividedGroup query size marks em sigma sing j depth)
            (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1)) cache
      (weightedTableCoalesce run.1,run.2)
    else ([],cache)
  else ([],cache)


noncomputable def markedTowerRefinedShapeSourceFullWFuel {F G K V : Type} : Nat → (MarkedTowerRefinedShapeFullWQuery F G K V)
  | 0,size,marks,em,depth,cache =>
    ((markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt).getD [],cache)
  | fuel+1,size,marks,em,depth,cache =>
    match markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table => (table,cache)
    | none =>
      let run := markedTowerRefinedShapeSourceFullWOut (markedTowerRefinedShapeSourceFullWFuel fuel) size marks em depth cache
      (run.1,markedTowerRefinedShapeFullStoreW (size,marks,em,depth) run.1 run.2)


noncomputable def markedTowerRefinedShapeSourceFullW {F G K V : Type} : (MarkedTowerRefinedShapeFullWQuery F G K V) :=
  fun size marks em depth => markedTowerRefinedShapeSourceFullWFuel (size+1) size marks em depth


theorem marked_tower_refined_shape_source_full_W_tmp_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedShapeSourceFullWQueryModels size query)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V))
    (valid : MarkedTowerRefinedShapeFullModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedShapeSourceFullWTmp query size marks em sigma sing j depth cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedLiteralWTmp markedTowerNumericMixedEntryHierarchyGraphW size marks em sigma sing j depth
          markedTowerRefinedOrbitColdCache) consume) ∧
    MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeSourceFullWTmp query size marks em sigma sing j depth cache).2 := by
  by_cases rejected : MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j
  · simp only [markedTowerRefinedShapeSourceFullWTmp,ite_eq_left rejected,markedTowerRefinedLiteralWTmp,
      ite_eq_left (Or.inl rejected)]
    exact ⟨fun _ => trivial,valid⟩
  · have smaller : size-1-sigma-sing<size := by
      have positive : 0<size := by
        have notSmall : ¬size<1+sigma+sing+2*j := fun small => rejected (Or.inr (Or.inr (Or.inl small)))
        omega
      omega
    let called := markedTowerRefinedShapeFullMQuery (sing+sigma+j+1) j sigma cache
    let current := called.2
    have queried := marked_tower_refined_shape_full_ENTIRE_M_dictionary (sing+sigma+j+1) j sigma cache valid
    have models : MarkedTowerRefinedShapeFullModels current := queried.2.1
    have native := marked_tower_refined_M_orbit_cached_ENTIRE_dictionary (sing+sigma+j+1) j sigma
      (markedTowerRefinedShapeFFOrbitView cache.orbits) valid.runtime.orbits
    have bridge : ∀ consume,weightedTableObservation called.1 consume=
        weightedTableObservation (markedTowerRefinedMOrbitCached (sing+sigma+j+1) j sigma
          (markedTowerRefinedShapeFFOrbitView cache.orbits)).1 consume :=
      marked_tower_source_table_ENTIRE_permutation_observation _ _ (queried.1.trans native.1.symm)
    by_cases factor : markedTowerNumericWParentLabelFactor size marks em sigma sing=0
    · simp only [markedTowerRefinedShapeSourceFullWTmp,ite_eq_right rejected,ite_eq_left factor,
        markedTowerRefinedLiteralWTmp,ite_eq_left (Or.inr factor)]
      exact ⟨fun _ => trivial,models⟩
    · let visit := markedTowerRefinedShapeFullMItem query depth (size-1-sigma-sing)
        (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
        (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
      have executed : ∀ consume,
          weightedTableObservation (markedTowerLevelStateFlatMap visit called.1 current).1 consume=
            weightedTableObservation
              (weightedTableScale (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
                (markedTowerRefinedMChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
                  (sing+sigma+j+1) j sigma depth (size-1-sigma-sing)
                  (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))) (markedTowerRefinedShapeFFOrbitView cache.orbits))) consume ∧
          MarkedTowerRefinedShapeFullModels (markedTowerLevelStateFlatMap visit called.1 current).2 := by
        intro consume
        have loop := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedShapeFullModels visit
          (fun entry => weightedTableScale entry.2
            (weightedTableScale (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
              (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
                (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
                  (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW depth entry.1.2.1
                    (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))))))))
          consume called.1 (fun entry _ state stateValid =>
            marked_tower_refined_shape_source_full_M_item_ENTIRE_execution query size callback depth _ _ _ smaller _ entry state stateValid consume)
          current models
        refine ⟨loop.1.trans ?_,loop.2⟩
        change weightedTableObservation (weightedTableBind called.1
          (fun key => weightedTableScale (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
            (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth key)
              (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
                (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW depth key.2.1
                  (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))))))) consume=_
        rw [weighted_table_bind_observation,weighted_table_scale_observation,
          markedTowerRefinedMChildrenNumerator,weighted_table_coalesce_observation,weighted_table_bind_observation,bridge]
        simp only [weighted_table_scale_observation]
        unfold weightedTableObservation
        rw [←sum_map_mul_left_integer]
        apply congrArg List.sum
        apply List.map_congr_left
        intro entry _
        dsimp only
        ac_rfl
      have accepted : ¬(MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j ∨
          markedTowerNumericWParentLabelFactor size marks em sigma sing=0) :=
        fun bad => bad.elim rejected factor
      refine ⟨?_,by
        simpa only [markedTowerRefinedShapeSourceFullWTmp,ite_eq_right rejected,ite_eq_right factor]
          using (executed (fun _ => 0)).2⟩
      intro consume
      simp only [markedTowerRefinedShapeSourceFullWTmp,ite_eq_right rejected,ite_eq_right factor,
        markedTowerRefinedLiteralWTmp,ite_eq_right accepted]
      rw [weighted_table_coalesce_observation,(executed consume).1,
        weighted_table_coalesce_observation,weighted_table_scale_observation,weighted_table_scale_observation]
      rw [marked_tower_refined_runtime_M_ENTIRE_orbit_cache_independence _ _ _ _ _ _ _ _
        (markedTowerRefinedShapeFFOrbitView cache.orbits) markedTowerRefinedOrbitColdCache valid.runtime.orbits marked_tower_refined_orbit_ENTIRE_cold_models]


theorem marked_tower_refined_shape_source_full_W_tmp_ENTIRE_unique
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    ((markedTowerRefinedShapeSourceFullWTmp query size marks em sigma sing j depth cache).1.map Prod.fst).Nodup := by
  unfold markedTowerRefinedShapeSourceFullWTmp
  split
  · exact List.nodup_nil
  · dsimp only
    split
    · exact List.nodup_nil
    · exact marked_tower_source_table_coalesce_ENTIRE_unique _


theorem marked_tower_refined_shape_source_full_W_group_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedShapeSourceFullWQueryModels size query)
    (sigma sing j depth : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V))
    (valid : MarkedTowerRefinedShapeFullModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedShapeSourceFullWDividedGroup query size marks em sigma sing j depth cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedLiteralWDividedGroup markedTowerNumericMixedEntryHierarchyGraphW
          size marks em sigma sing j depth markedTowerRefinedOrbitColdCache) consume) ∧
    MarkedTowerRefinedShapeFullModels
      (markedTowerRefinedShapeSourceFullWDividedGroup query size marks em sigma sing j depth cache).2 := by
  have tmp := marked_tower_refined_shape_source_full_W_tmp_ENTIRE_execution query size marks em callback sigma sing j depth cache valid
  refine ⟨?_,tmp.2⟩
  intro consume
  unfold markedTowerRefinedShapeSourceFullWDividedGroup markedTowerRefinedLiteralWDividedGroup
  apply weighted_table_lookup_observation_ext
  intro wanted
  have referenceUnique : ((markedTowerRefinedLiteralWTmp markedTowerNumericMixedEntryHierarchyGraphW
      size marks em sigma sing j depth markedTowerRefinedOrbitColdCache).map Prod.fst).Nodup := by
    unfold markedTowerRefinedLiteralWTmp
    split
    · exact List.nodup_nil
    · exact marked_tower_source_table_coalesce_ENTIRE_unique _
  rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_refined_shape_source_full_W_tmp_ENTIRE_unique query size marks em sigma sing j depth cache)
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted,
    marked_tower_source_table_ENTIRE_map_weights_lookup _ referenceUnique
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
  exact congrArg (fun weight => weight/(Factorial j : Int)) (tmp.1 _)


theorem marked_tower_refined_shape_source_full_W_out_ENTIRE_execution
    (query : (MarkedTowerRefinedShapeFullWQuery F G K V)) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedShapeSourceFullWQueryModels size query)
    (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedShapeSourceFullWOut query size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
    MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeSourceFullWOut query size marks em depth cache).2 := by
  by_cases within : marks≤size
  · by_cases marked : bitValue em≤marks
    · let run := markedTowerLevelStateFlatMap (fun sigma =>
        markedTowerLevelStateFlatMap (fun j =>
          markedTowerLevelStateFlatMap (fun sing =>
            markedTowerRefinedShapeSourceFullWDividedGroup query size marks em sigma sing j depth)
            (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1)) cache
      have executed : ∀ consume,weightedTableObservation run.1 consume=
          weightedTableObservation
            ((List.range (marks-bitValue em+1)).flatMap (fun sigma =>
              (List.range (marks-bitValue em+1)).flatMap (fun j =>
                (List.range size).flatMap (fun sing => markedTowerRefinedLiteralWDividedGroup
                  markedTowerNumericMixedEntryHierarchyGraphW size marks em sigma sing j depth
                    markedTowerRefinedOrbitColdCache)))) consume ∧
          MarkedTowerRefinedShapeFullModels run.2 := by
        intro consume
        apply marked_tower_refined_state_flatMap_ENTIRE_observation
        intro sigma _ current models
        apply marked_tower_refined_state_flatMap_ENTIRE_observation
        intro j _ current models
        apply marked_tower_refined_state_flatMap_ENTIRE_observation
        intro sing _ current models
        have group := marked_tower_refined_shape_source_full_W_group_ENTIRE_execution query size marks em callback
          sigma sing j depth current models
        exact ⟨group.1 consume,group.2⟩
        all_goals assumption
      have counted : ∀ consume,weightedTableObservation run.1 consume=
          weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume := by
        intro consume
        have original := marked_tower_refined_literal_W_ENTIRE_source_out_original_graph size marks em within
          depth positive markedTowerNumericMixedEntryHierarchyGraphW (fun _ _ _ _ _ _ _ => rfl)
          markedTowerRefinedOrbitColdCache marked_tower_refined_orbit_ENTIRE_cold_models consume
        rw [markedTowerRefinedLiteralWOut,ite_eq_left marked,weighted_table_coalesce_observation] at original
        exact (executed consume).1.trans original
      simp only [markedTowerRefinedShapeSourceFullWOut,ite_eq_left within,ite_eq_left marked]
      exact ⟨fun consume => (weighted_table_coalesce_observation _ consume).trans (counted consume),
        (executed (fun _ => 0)).2⟩
    · have invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤size) := fun state => marked state.1
      simp only [markedTowerRefinedShapeSourceFullWOut,ite_eq_left within,ite_eq_right marked,
        markedTowerNumericMixedEntryHierarchyGraphW,ite_eq_right invalid]
      exact ⟨fun _ => trivial,valid⟩
  · have invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤size) := by omega
    simp only [markedTowerRefinedShapeSourceFullWOut,ite_eq_right within,
      markedTowerNumericMixedEntryHierarchyGraphW,ite_eq_right invalid]
    exact ⟨fun _ => trivial,valid⟩


/-- Actual Wd assignment preserves all other TT populations and the entire
FF state, while deriving the new complete cache model from the stored value. -/
theorem marked_tower_refined_shape_source_full_ENTIRE_W_assignment_models
    (key : MarkedTowerWCacheKey) (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedShapeFullModels cache)
    (correct : MarkedTowerRefinedWRuntimeTableCorrect key table) :
    MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeFullStoreW key table cache) ∧
      markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect (markedTowerRefinedShapeFullStoreW key table cache).tt=
        markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect cache.tt ∧
      markedTowerRefinedShapeFFForeignView (markedTowerRefinedShapeFullStoreW key table cache).orbits.ff=
        markedTowerRefinedShapeFFForeignView cache.orbits.ff := by
  let view := markedTowerRefinedShapeFullView cache
  have operations := marked_tower_refined_public_degree_ENTIRE_shared_W_operations key table view
  have retained {A : Type} (select : MarkedTowerRefinedDegreeTTEntry K V → Option A)
      (outside : ∀ key table,select (.wd key table)=none) :
      markedTowerNamespaceView select (markedTowerRefinedDegreeStoreW key table view).tt=
        markedTowerNamespaceView select view.tt := by
    rw [←marked_tower_refined_public_degree_ENTIRE_nonW_projection select outside,operations.2.2,
      marked_tower_refined_public_degree_ENTIRE_nonW_projection select outside]
  refine ⟨?_,operations.2.2,rfl⟩
  constructor
  · change MarkedTowerRefinedRuntimeCacheModels
      (markedTowerRefinedDegreeRuntimeView (markedTowerRefinedDegreeStoreW key table view))
    rw [operations.2.1]
    exact ⟨valid.runtime.orbits,valid.runtime.lift,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.runtime.w correct,valid.runtime.options,valid.runtime.children⟩
  · change MarkedTowerSourceMemoModels MarkedTowerRefinedPublicDegreeTableCorrect
      (markedTowerNamespaceView markedTowerRefinedDegreeClosedSelect (markedTowerRefinedDegreeStoreW key table view).tt)
    rw [retained markedTowerRefinedDegreeClosedSelect (fun _ _ => rfl)]
    exact valid.closed
  · intro disk found
    change markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect ()
      (markedTowerRefinedDegreeStoreW key table view).tt=some disk at found
    apply valid.disk disk
    rw [marked_tower_namespace_ENTIRE_lookup] at found ⊢
    rw [retained markedTowerRefinedDegreeDiskSelect (fun _ _ => rfl)] at found
    exact found
  · exact valid.groups

/-- Every adequate fuel executes the whole recursive source-row W and actual
Wd lookup/store. Hits use valid stored values; misses derive all child calls
by strict physical-size descent, without a supplied W or graph grammar. -/
theorem marked_tower_refined_shape_source_full_W_fuel_ENTIRE_execution
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth) (enough : size<fuel)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedShapeFullModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedShapeSourceFullWFuel fuel size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
      MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeSourceFullWFuel fuel size marks em depth cache).2 := by
  induction fuel generalizing size marks em depth cache with
  | zero => omega
  | succ fuel ih =>
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt
    cases found : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
    | some table =>
      have hit := marked_tower_source_memo_ENTIRE_find _ _ _ valid.runtime.w table (lookup.symm.trans found)
      simp only [markedTowerRefinedShapeSourceFullWFuel,found]
      exact ⟨hit positive,valid⟩
    | none =>
      have callback : MarkedTowerRefinedShapeSourceFullWQueryModels (F:=F) (G:=G) (K:=K) (V:=V) size (markedTowerRefinedShapeSourceFullWFuel fuel) := by
        intro child smaller childMarks childEntry childDepth childPositive current models
        exact ih child childMarks childEntry childDepth childPositive (by omega) current models
      have executed := marked_tower_refined_shape_source_full_W_out_ENTIRE_execution (markedTowerRefinedShapeSourceFullWFuel fuel)
        size marks em callback depth positive cache valid
      have tableCorrect : MarkedTowerRefinedWRuntimeTableCorrect (size,marks,em,depth)
          (markedTowerRefinedShapeSourceFullWOut (markedTowerRefinedShapeSourceFullWFuel fuel) size marks em depth cache).1 :=
        fun _ => executed.1
      have stored := marked_tower_refined_shape_source_full_ENTIRE_W_assignment_models (size,marks,em,depth) _ _ executed.2 tableCorrect
      simp only [markedTowerRefinedShapeSourceFullWFuel,found]
      exact ⟨executed.1,stored.1⟩

theorem marked_tower_refined_shape_source_full_W_ENTIRE_execution
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedShapeFullModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedShapeSourceFullW size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
      MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeSourceFullW size marks em depth cache).2 :=
  marked_tower_refined_shape_source_full_W_fuel_ENTIRE_execution (size+1) size marks em depth positive (by omega) cache valid

theorem marked_tower_refined_shape_source_full_W_ENTIRE_callback_models (parent : Nat) :
    MarkedTowerRefinedShapeSourceFullWQueryModels parent (markedTowerRefinedShapeSourceFullW (F:=F) (G:=G) (K:=K) (V:=V)) := by
  intro size _ marks em depth positive cache valid
  exact marked_tower_refined_shape_source_full_W_ENTIRE_execution size marks em depth positive cache valid
theorem marked_tower_refined_shape_source_full_W_ENTIRE_group_divmod
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (positive : 0<depth) (sigmaBound : sigma≤marks-bitValue em)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    (Factorial j : Int)*weightedTableLookup
      (markedTowerRefinedShapeSourceFullWDividedGroup markedTowerRefinedShapeSourceFullW size marks em sigma sing j depth cache).1 wanted=
      weightedTableLookup
        (markedTowerRefinedShapeSourceFullWTmp markedTowerRefinedShapeSourceFullW size marks em sigma sing j depth cache).1 wanted ∧
    weightedTableLookup
      (markedTowerRefinedShapeSourceFullWTmp markedTowerRefinedShapeSourceFullW size marks em sigma sing j depth cache).1 wanted % (Factorial j : Int)=0 := by
  have tmp := marked_tower_refined_shape_source_full_W_tmp_ENTIRE_execution markedTowerRefinedShapeSourceFullW size marks em
    (marked_tower_refined_shape_source_full_W_ENTIRE_callback_models _) sigma sing j depth cache valid
  have divisible : (Factorial j : Int)∣weightedTableLookup
      (markedTowerRefinedShapeSourceFullWTmp markedTowerRefinedShapeSourceFullW size marks em sigma sing j depth cache).1 wanted := by
    change (Factorial j : Int)∣weightedTableObservation _ (fun signature => if signature=wanted then 1 else 0)
    rw [tmp.1]
    exact marked_tower_refined_literal_W_ENTIRE_tmp_divisible size marks em state sigma sing j depth positive
      sigmaBound markedTowerNumericMixedEntryHierarchyGraphW (fun _ _ _ _ _ _ _ => rfl)
      markedTowerRefinedOrbitColdCache marked_tower_refined_orbit_ENTIRE_cold_models wanted
  constructor
  · unfold markedTowerRefinedShapeSourceFullWDividedGroup
    rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_refined_shape_source_full_W_tmp_ENTIRE_unique markedTowerRefinedShapeSourceFullW size marks em sigma sing j depth cache)
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
    exact Int.mul_ediv_cancel' divisible
  · obtain ⟨multiple,same⟩ := divisible
    rw [same]
    exact Int.mul_emod_right _ _


theorem marked_tower_refined_shape_source_full_W_ENTIRE_original_graph_output_fiber
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup (markedTowerRefinedShapeSourceFullW size marks em depth cache).1 wanted=
      if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
        ((if em then 1 else size-marks : Nat) : Int)*
          (finiteCardinality ⟨subtypeListing
            (markedTowerNumericHierarchyGraphDataListing (size,marks,em) depth)
            (fun data => markedTowerNumericHierarchyGraphDataSignature (size,marks,em) depth data=wanted)⟩ : Int)
      else 0 := by
  unfold weightedTableLookup
  rw [(marked_tower_refined_shape_source_full_W_ENTIRE_execution size marks em depth positive cache valid).1]
  unfold markedTowerNumericMixedEntryHierarchyGraphW
  split
  · rw [weighted_table_scale_observation,
      marked_tower_numeric_hierarchy_ENTIRE_fixed_entry_graph_W_observation (size,marks,em) depth,
      finite_listing_indicator_count_integer]
  · rfl


theorem marked_tower_refined_shape_source_full_W_ENTIRE_actual_physical_graph_recurrence
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh) (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum=
      markedTowerRefinedReturnedPrunedMObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length depth
        (fun size count em level => (markedTowerRefinedShapeSourceFullW size count em level cache).1) (markedTowerRefinedShapeFFOrbitView cache.orbits) consume :=
  (marked_tower_returned_ENTIRE_original_graph_cached_M_recurrence vertices header fresh marks
    different unmarked depth (fun size count em level => (markedTowerRefinedShapeSourceFullW size count em level cache).1)
    (fun child _ childMarks childEntry childDepth childPositive observe =>
      (marked_tower_refined_shape_source_full_W_ENTIRE_execution child childMarks childEntry childDepth childPositive cache valid).1 observe)
    (markedTowerRefinedShapeFFOrbitView cache.orbits) valid.runtime.orbits positive consume).trans
      (marked_tower_refined_returned_ENTIRE_cached_M_remaining_mark_pruning _ _ _ _ (markedTowerRefinedShapeFFOrbitView cache.orbits) valid.runtime.orbits consume)


theorem marked_tower_refined_shape_source_full_W_ENTIRE_actual_physical_graph_output_fiber
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh) (depth : Nat) (positive : 0<depth)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    markedTowerRefinedReturnedPrunedMObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length depth
        (fun size count em level => (markedTowerRefinedShapeSourceFullW size count em level cache).1) (markedTowerRefinedShapeFFOrbitView cache.orbits)
        (fun signature => if signature=wanted then 1 else 0)=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
        (fun data => markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_refined_shape_source_full_W_ENTIRE_actual_physical_graph_recurrence vertices header fresh marks
    different unmarked depth positive cache valid _).symm.trans (finite_listing_indicator_count_integer _ _)



noncomputable def markedTowerRefinedShapeSourceFullRItem {F G K V : Type} (size proper free : Nat) (factor : Int)
    (entry : MarkedTowerRefinedROrbitKey × Int) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let run := markedTowerRefinedShapeFullChildren markedTowerRefinedShapeSourceFullW 0
    (entry.1.1.map (fun target => (target,false))) size proper free cache
  (weightedTableScale entry.2 (weightedTableScale factor
    (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2) run.1)),run.2)


noncomputable def markedTowerRefinedShapeSourceFullRChildrenNumerator {F G K V : Type}
    (m J sigma size proper free : Nat) (factor : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let called := markedTowerRefinedShapeFullRQuery m J sigma cache
  let current := called.2
  if factor=0 then ([],current) else
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedShapeSourceFullRItem size proper free (factor : Int)) called.1 current
    (weightedTableCoalesce run.1,run.2)


theorem marked_tower_refined_shape_source_full_R_item_ENTIRE_execution
    (size proper free : Nat) (factor : Int) (entry : MarkedTowerRefinedROrbitKey × Int)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedShapeSourceFullRItem size proper free factor entry cache).1 consume=
      weightedTableObservation (weightedTableScale entry.2 (weightedTableScale factor
        (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2)
          (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
            (entry.1.1.map (fun target => (target,false))) size proper free)))) consume ∧
    MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeSourceFullRItem size proper free factor entry cache).2 := by
  have run := marked_tower_refined_shape_source_full_children_ENTIRE_execution markedTowerRefinedShapeSourceFullW (size+1)
    (marked_tower_refined_shape_source_full_W_ENTIRE_callback_models _) 0
    (entry.1.1.map (fun target => (target,false))) size proper free (by omega) cache valid
  exact ⟨by
    unfold markedTowerRefinedShapeSourceFullRItem
    simp only [weighted_table_scale_observation,weighted_table_pushforward_observation,run.1],run.2⟩


theorem marked_tower_refined_shape_source_full_R_children_numerator_ENTIRE_execution
    (m J sigma size proper free factor : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V))
    (valid : MarkedTowerRefinedShapeFullModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedShapeSourceFullRChildrenNumerator m J sigma size proper free factor cache).1 consume=
      (factor : Int)*weightedTableObservation
        (markedTowerRefinedRChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
          m J sigma size proper free (markedTowerRefinedShapeFFOrbitView cache.orbits)) consume) ∧
    MarkedTowerRefinedShapeFullModels
      (markedTowerRefinedShapeSourceFullRChildrenNumerator m J sigma size proper free factor cache).2 := by
  let called := markedTowerRefinedShapeFullRQuery m J sigma cache
  let current := called.2
  have queried := marked_tower_refined_shape_full_ENTIRE_R_dictionary m J sigma cache valid
  have models : MarkedTowerRefinedShapeFullModels current := queried.2.1
  have native := marked_tower_refined_R_orbit_cached_ENTIRE_dictionary m J sigma
    (markedTowerRefinedShapeFFOrbitView cache.orbits) valid.runtime.orbits
  have bridge : ∀ consume,weightedTableObservation called.1 consume=
      weightedTableObservation (markedTowerRefinedROrbitCached m J sigma (markedTowerRefinedShapeFFOrbitView cache.orbits)).1 consume :=
    marked_tower_source_table_ENTIRE_permutation_observation _ _ (queried.1.trans native.1.symm)
  by_cases zero : factor=0
  · simp only [markedTowerRefinedShapeSourceFullRChildrenNumerator,zero,ite_true,Int.natCast_zero,Int.zero_mul]
    exact ⟨fun _ => by trivial,models⟩
  · let visit := markedTowerRefinedShapeSourceFullRItem (F:=F) (G:=G) (K:=K) (V:=V) size proper free (factor : Int)
    have loop : ∀ consume,weightedTableObservation
        (markedTowerLevelStateFlatMap visit called.1 current).1 consume=
        (factor : Int)*weightedTableObservation (markedTowerRefinedRChildrenNumerator
          markedTowerNumericMixedEntryHierarchyGraphW m J sigma size proper free (markedTowerRefinedShapeFFOrbitView cache.orbits)) consume ∧
        MarkedTowerRefinedShapeFullModels (markedTowerLevelStateFlatMap visit called.1 current).2 := by
      intro consume
      have run := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedShapeFullModels visit
        (fun entry => weightedTableScale entry.2 (weightedTableScale (factor : Int)
          (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2)
            (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
              (entry.1.1.map (fun target => (target,false))) size proper free))))
        consume called.1 (fun entry _ state stateValid =>
          marked_tower_refined_shape_source_full_R_item_ENTIRE_execution size proper free (factor : Int) entry state stateValid consume)
        current models
      refine ⟨run.1.trans ?_,run.2⟩
      change weightedTableObservation (weightedTableBind called.1
        (fun key => weightedTableScale (factor : Int)
          (weightedTablePushforward (markedTowerRefinedRootDegreeMerge key.2)
            (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
              (key.1.map (fun target => (target,false))) size proper free)))) consume=_
      rw [weighted_table_bind_observation,markedTowerRefinedRChildrenNumerator,
        weighted_table_coalesce_observation,weighted_table_bind_observation,bridge]
      simp only [weighted_table_scale_observation]
      unfold weightedTableObservation
      rw [←sum_map_mul_left_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro entry _
      dsimp only
      ac_rfl
    simp only [markedTowerRefinedShapeSourceFullRChildrenNumerator,ite_eq_right zero]
    exact ⟨fun consume => (weighted_table_coalesce_observation _ consume).trans (loop consume).1,
      (loop (fun _ => 0)).2⟩


universe sourceWGraphU
theorem marked_tower_refined_shape_source_full_R_children_numerator_ENTIRE_physical_consumer
    {C : Type sourceWGraphU} {h : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (size proper free factor : Nat) (exhaust : size=free+proper)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedShapeSourceFullRChildrenNumerator vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free factor cache).1 consume=
      (factor : Int)*
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none).elements.map (fun graph =>
        weightedTableObservation
          (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
            (markedTowerFlatRefinedChildWord vertices graph.val h children none) size proper free)
          (fun child => consume (sortedMassList
            (((markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) none).map Prod.fst)++child.2.2))))).sum := by
  rw [(marked_tower_refined_shape_source_full_R_children_numerator_ENTIRE_execution _ _ _ _ _ _ _ cache valid).1,
    marked_tower_refined_R_children_numerator_ENTIRE_physical_consumer vertices colors size proper free exhaust
      _ (markedTowerRefinedShapeFFOrbitView cache.orbits) valid.runtime.orbits consume]


/-- Empty actual FF/TT state discharges every cache premise for ALL returned
W graph/signature fibers. There is no supplied W/census/cache oracle. -/
theorem marked_tower_refined_shape_source_full_W_ENTIRE_cold_original_output_fiber
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (wanted : MarkedTowerRefinedSourceSignature) :
    let run := markedTowerRefinedShapeSourceFullW size marks em depth (markedTowerRefinedShapeFullColdContext F G K V)
    weightedTableLookup run.1 wanted=
      (if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
        ((if em then 1 else size-marks : Nat) : Int)*
          (finiteCardinality ⟨subtypeListing (markedTowerNumericHierarchyGraphDataListing (size,marks,em) depth)
            (fun data => markedTowerNumericHierarchyGraphDataSignature (size,marks,em) depth data=wanted)⟩ : Int)
       else 0) ∧ MarkedTowerRefinedShapeFullModels run.2 :=
  ⟨marked_tower_refined_shape_source_full_W_ENTIRE_original_graph_output_fiber size marks em depth positive
      (markedTowerRefinedShapeFullColdContext F G K V) (marked_tower_refined_shape_full_ENTIRE_cold_models F G K V) wanted,
    (marked_tower_refined_shape_source_full_W_ENTIRE_execution size marks em depth positive
      (markedTowerRefinedShapeFullColdContext F G K V) (marked_tower_refined_shape_full_ENTIRE_cold_models F G K V)).2⟩

/-- A real Wd hit returns the complete stored table and skips every recursive
source DP, orbit, lift and child operation, even at zero recursion fuel. -/
theorem marked_tower_refined_shape_source_full_W_fuel_ENTIRE_hit
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (hit : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt=some table) :
    markedTowerRefinedShapeSourceFullWFuel fuel size marks em depth cache=(table,cache) := by
  cases fuel <;> simp only [markedTowerRefinedShapeSourceFullWFuel,hit,Option.getD_some]

theorem marked_tower_refined_shape_source_full_W_ENTIRE_stored
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    let run := markedTowerRefinedShapeSourceFullW size marks em depth cache
    markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) run.2.tt=some run.1 := by
  cases hit : markedTowerNamespaceFind markedTowerRefinedDegreeWSelect (size,marks,em,depth) cache.tt with
  | some table => simp only [markedTowerRefinedShapeSourceFullW,markedTowerRefinedShapeSourceFullWFuel,hit]
  | none =>
    simp only [markedTowerRefinedShapeSourceFullW,markedTowerRefinedShapeSourceFullWFuel,hit]
    let run := markedTowerRefinedShapeSourceFullWOut (markedTowerRefinedShapeSourceFullWFuel size) size marks em depth cache
    have assigned := marked_tower_namespace_ENTIRE_assignment markedTowerRefinedDegreeWSelect
      (fun entry => MarkedTowerRefinedDegreeTTEntry.wd (K:=K) (V:=V) entry.1 entry.2) (fun _ => rfl)
      (size,marks,em,depth) run.1 run.2.tt
    have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerRefinedDegreeWSelect (size,marks,em,depth)
      (markedTowerRefinedShapeFullStoreW (size,marks,em,depth) run.1 run.2).tt
    exact lookup.trans ((congrArg (markedTowerSourceMemoFind (size,marks,em,depth)) assigned).trans
      (marked_tower_source_memo_ENTIRE_stored_find _ _ _))

theorem marked_tower_refined_shape_source_full_W_ENTIRE_repeat
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    let run := markedTowerRefinedShapeSourceFullW size marks em depth cache
    markedTowerRefinedShapeSourceFullW size marks em depth run.2=(run.1,run.2) :=
  marked_tower_refined_shape_source_full_W_fuel_ENTIRE_hit (size+1) size marks em depth _ _
    (marked_tower_refined_shape_source_full_W_ENTIRE_stored size marks em depth cache)
theorem marked_tower_refined_shape_source_full_R_children_numerator_ENTIRE_original_graph_source_census
    {C : Type sourceWGraphU} {h : C} (vertices : FiniteListing C) {marks children : C → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (size proper free factor : Nat) (exhaust : size=free+proper)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedShapeSourceFullRChildrenNumerator vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free factor cache).1 consume=
      (factor : Int)*
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none).elements.map (fun graph =>
        ((markedTowerNumericWChildRowIteration
          (markedTowerFlatRefinedChildWord vertices graph.val h children none).length size proper).map (fun rows =>
          (markedTowerRefinedOrderedGraphChildrenLabelFactor rows free proper : Int)*
            markedTowerRefinedOrderedGraphChildrenSourceObservation 0 rows
              (markedTowerFlatRefinedChildWord vertices graph.val h children none) (markedTowerRefinedChildrenZero 0)
              (fun child => consume (sortedMassList
                (((markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) none).map Prod.fst)++child.2.2))))).sum)).sum ∧
    MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeSourceFullRChildrenNumerator vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free factor cache).2 := by
  refine ⟨?_,(marked_tower_refined_shape_source_full_R_children_numerator_ENTIRE_execution _ _ _ _ _ _ _ cache valid).2⟩
  rw [marked_tower_refined_shape_source_full_R_children_numerator_ENTIRE_physical_consumer vertices colors size proper free factor exhaust cache valid consume]
  apply congrArg (fun total : Int => (factor : Int)*total)
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  exact marked_tower_refined_children_DP_ENTIRE_original_graph_source_census _ _ _ _ _ _



end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
variable {F G K V : Type}

noncomputable def markedTowerRefinedShapeFullStoreClosed {F G K V : Type}
    (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    MarkedTowerRefinedShapeFullContext F G K V :=
  {cache with tt := (markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect
    (fun entry => .closed entry.1 entry.2) key table cache.tt)}

noncomputable def markedTowerRefinedShapeFullDiskLoad {F G K V : Type} (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    MarkedTowerDegreeDisk×MarkedTowerRefinedShapeFullContext F G K V :=
  match markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt with
  | some disk => (disk,cache)
  | none => ([],{cache with tt := (markedTowerNamespaceStore markedTowerRefinedDegreeDiskSelect
      (fun entry => .disk entry.2) () [] cache.tt)})

noncomputable def markedTowerRootShapeSourceRowsFullGroupNumerator {F G K V : Type}
    (plain proper sigma j sing : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedShapeFullContext F G K V) :=
  if proper-sigma<j then ([],cache) else
    if plain+proper-sigma-sing<2*j then ([],cache) else
      markedTowerRefinedShapeSourceFullRChildrenNumerator (1+sigma+sing+j) j sigma
        (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache


noncomputable def markedTowerRootShapeSourceRowsFullDividedGroup {F G K V : Type}
    (plain proper sigma j sing : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let run := markedTowerRootShapeSourceRowsFullGroupNumerator plain proper sigma j sing cache
  ((weightedTableCoalesce run.1).map (fun entry => (entry.1,entry.2/(Factorial j : Int))),run.2)


noncomputable def markedTowerRootShapeSourceRowsFullFlat {F G K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let run := markedTowerRefinedShapeFullRQuery (plain+proper+1) 0 proper cache
  (weightedTablePushforward Prod.snd run.1,run.2)


noncomputable def markedTowerRootShapeSourceRowsFullPositive {F G K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedShapeFullContext F G K V) :=
  markedTowerLevelStateFlatMap (fun row : Nat×Nat×Nat =>
    markedTowerRootShapeSourceRowsFullDividedGroup plain proper row.1 row.2.1 row.2.2)
    (markedTowerRootSourceGroups plain proper) cache


noncomputable def markedTowerRootShapeSourceRowsFullMiss {F G K V : Type}
    (plain proper : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) :
    FiniteWeightedTable (List Nat) × (MarkedTowerRefinedShapeFullContext F G K V) :=
  let flat := markedTowerRootShapeSourceRowsFullFlat plain proper cache
  let nonflat := markedTowerRootShapeSourceRowsFullPositive plain proper flat.2
  (weightedTableCompact (flat.1++nonflat.1),nonflat.2)


/-- Value bridge to the protected original runtime theorem. The source-row
execution retains its own actual state; cache lists are not identified. -/
theorem marked_tower_refined_shape_source_full_R_children_ENTIRE_runtime_observation
    (m j sigma size proper free factor : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (valid : MarkedTowerRefinedShapeFullModels cache) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedShapeSourceFullRChildrenNumerator m j sigma size proper free factor cache).1 consume=
      weightedTableObservation (markedTowerRefinedRuntimeRChildrenNumerator m j sigma size proper free factor
        (markedTowerRefinedDegreeRuntimeView (markedTowerRefinedShapeFullView cache))).1 consume :=
  ((marked_tower_refined_shape_source_full_R_children_numerator_ENTIRE_execution m j sigma size proper free factor cache valid).1 consume).trans
    ((marked_tower_refined_runtime_R_children_numerator_ENTIRE_execution m j sigma size proper free factor
      (markedTowerRefinedDegreeRuntimeView (markedTowerRefinedShapeFullView cache)) valid.runtime).1 consume).symm

/-- The actual flat source R call runs first and retains its complete FF state
in the real TT caller, before any positive-J group is visited. -/
theorem marked_tower_root_R_ENTIRE_shape_source_rows_full_flat_cache
    (plain proper : Nat) (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedShapeFullModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRootShapeSourceRowsFullFlat plain proper cache).1 consume=
      weightedTableObservation (markedTowerRefinedRootFlatDegreeBoundary (plain+proper+1) proper
        (markedTowerRefinedShapeFFOrbitView cache.orbits)).1 consume ∧
      MarkedTowerRefinedShapeFullModels (markedTowerRootShapeSourceRowsFullFlat plain proper cache).2 := by
  have run := marked_tower_refined_shape_full_ENTIRE_R_dictionary (plain+proper+1) 0 proper cache valid
  have native := marked_tower_refined_R_orbit_cached_ENTIRE_dictionary (plain+proper+1) 0 proper
    (markedTowerRefinedShapeFFOrbitView cache.orbits) valid.runtime.orbits
  refine ⟨?_,run.2.1⟩
  unfold markedTowerRootShapeSourceRowsFullFlat markedTowerRefinedRootFlatDegreeBoundary
  simp only [weighted_table_pushforward_observation]
  exact marked_tower_source_table_ENTIRE_permutation_observation _ _ (run.1.trans native.1.symm) _

theorem marked_tower_root_R_ENTIRE_shape_source_guarded_rows_full_group_observation
    (plain proper sigma j sing : Nat) (sigmaBound : sigma≤proper)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache) (consume : List Nat → Int) :
    let run := markedTowerRootShapeSourceRowsFullGroupNumerator plain proper sigma j sing cache
    weightedTableObservation run.1 consume/(Factorial j : Int)=
      markedTowerRootSourceGuardedGroupObservation plain proper sigma j sing (markedTowerRefinedShapeFFOrbitView cache.orbits) consume ∧
      MarkedTowerRefinedShapeFullModels run.2 := by
  dsimp only
  unfold markedTowerRootShapeSourceRowsFullGroupNumerator markedTowerRootSourceGuardedGroupObservation
  by_cases marks : proper-sigma<j
  · rw [ite_eq_left marks,ite_eq_left marks]
    exact ⟨by simp [weightedTableObservation],valid⟩
  · rw [ite_eq_right marks,ite_eq_right marks]
    by_cases size : plain+proper-sigma-sing<2*j
    · rw [ite_eq_left size,ite_eq_left size]
      exact ⟨by simp [weightedTableObservation],valid⟩
    · rw [ite_eq_right size,ite_eq_right size]
      have run := marked_tower_refined_shape_source_full_R_children_numerator_ENTIRE_execution (1+sigma+sing+j) j sigma
        (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache valid
      by_cases own : plain<sing
      · have factor : Binomial plain sing*Binomial proper sigma=0 := by rw [binomial_above plain sing own,Nat.zero_mul]
        refine ⟨?_,run.2⟩
        rw [run.1 consume,factor,marked_tower_root_R_ENTIRE_group_oversize_own_zero plain proper sigma j sing own]
        simp only [Int.natCast_zero,Int.zero_mul,Int.zero_ediv]
      · have pools : plain+proper-sigma-sing=(plain-sing)+(proper-sigma) := by omega
        have order : 1+sigma+sing+j=sing+sigma+j+1 := by omega
        refine ⟨?_,run.2⟩
        rw [run.1 consume,pools,order]
        rfl


theorem marked_tower_root_R_ENTIRE_shape_source_rows_full_group_divisible
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    (Factorial j : Int)∣weightedTableObservation
      (markedTowerRootShapeSourceRowsFullGroupNumerator plain proper sigma j sing cache).1 consume := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  change (Factorial j : Int)∣weightedTableObservation
    (markedTowerRootShapeSourceRowsFullGroupNumerator plain proper sigma j sing cache).1 consume
  unfold markedTowerRootShapeSourceRowsFullGroupNumerator
  split
  · exact ⟨0,by simp [weightedTableObservation]⟩
  · split
    · exact ⟨0,by simp [weightedTableObservation]⟩
    · by_cases own : plain<sing
      · have run := marked_tower_refined_shape_source_full_R_children_numerator_ENTIRE_execution (1+sigma+sing+j) j sigma
          (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache valid
        have factor : Binomial plain sing*Binomial proper sigma=0 := by rw [binomial_above plain sing own,Nat.zero_mul]
        rw [run.1 consume,factor,Int.natCast_zero,Int.zero_mul]
        exact ⟨0,by simp⟩
      · have pools : plain+proper-sigma-sing=(plain-sing)+(proper-sigma) := by
          change sigma≤proper at sigmaBound; omega
        have order : 1+sigma+sing+j=sing+sigma+j+1 := by omega
        rw [pools,order]
        have counted := marked_tower_root_R_ENTIRE_runtime_original_group_exact_division vertices header marks
          sigma j sing (by omega) (by change j≤proper at arityBound; change j<plain+proper+1; omega)
          (by change sing<plain+1; omega)
          (markedTowerRefinedDegreeRuntimeView (markedTowerRefinedShapeFullView cache)) valid.runtime consume
        rw [marked_tower_refined_shape_source_full_R_children_ENTIRE_runtime_observation _ _ _ _ _ _ _ cache valid consume]
        exact ⟨_,counted.1⟩


theorem marked_tower_root_R_ENTIRE_shape_source_rows_full_divided_group
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootShapeSourceRowsFullDividedGroup plain proper sigma j sing cache
    weightedTableObservation run.1 consume=
      markedTowerRootSourceGuardedGroupObservation plain proper sigma j sing (markedTowerRefinedShapeFFOrbitView cache.orbits) consume ∧
      MarkedTowerRefinedShapeFullModels run.2 := by
  dsimp only
  have run := marked_tower_root_R_ENTIRE_shape_source_guarded_rows_full_group_observation
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing sigmaBound cache valid consume
  refine ⟨?_,run.2⟩
  unfold markedTowerRootShapeSourceRowsFullDividedGroup
  rw [marked_tower_refined_ENTIRE_exact_quotient_observation _
    (marked_tower_source_table_coalesce_ENTIRE_unique _) _
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _)))
    (fun key => by
      unfold weightedTableLookup
      rw [weighted_table_coalesce_observation]
      exact marked_tower_root_R_ENTIRE_shape_source_rows_full_group_divisible vertices header marks sigma j sing
        sigmaBound arityBound cache valid _) consume,weighted_table_coalesce_observation]
  exact run.1


theorem marked_tower_root_R_ENTIRE_shape_source_rows_full_positive_execution
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache reference : (MarkedTowerRefinedShapeFullContext F G K V))
    (valid : MarkedTowerRefinedShapeFullModels cache) (referenceValid : MarkedTowerRefinedShapeFullModels reference)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootShapeSourceRowsFullPositive plain proper cache
    weightedTableObservation run.1 consume=
      markedTowerRootSourceGuardedPositiveObservation plain proper (markedTowerRefinedShapeFFOrbitView reference.orbits) consume ∧
      MarkedTowerRefinedShapeFullModels run.2 := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  let groups := markedTowerRootSourceGroups plain proper
  let visit := fun row : Nat×Nat×Nat =>
    markedTowerRootShapeSourceRowsFullDividedGroup (F:=F) (G:=G) (K:=K) (V:=V) plain proper row.1 row.2.1 row.2.2
  have correct : ∀ row∈groups,∀ state,MarkedTowerRefinedShapeFullModels state →
      weightedTableObservation (visit row state).1 consume=
        weightedTableObservation (visit row reference).1 consume ∧
        MarkedTowerRefinedShapeFullModels (visit row state).2 := by
    intro row member state stateValid
    have bounds := marked_tower_root_R_ENTIRE_source_group_bounds plain proper row member
    have first := marked_tower_root_R_ENTIRE_shape_source_rows_full_divided_group vertices header marks row.1 row.2.1 row.2.2
      bounds.1 bounds.2.2.1 state stateValid consume
    have second := marked_tower_root_R_ENTIRE_shape_source_rows_full_divided_group vertices header marks row.1 row.2.1 row.2.2
      bounds.1 bounds.2.2.1 reference referenceValid consume
    have same := marked_tower_root_R_ENTIRE_source_guarded_group_cache_independent plain proper row.1 row.2.1 row.2.2
      (markedTowerRefinedShapeFFOrbitView state.orbits) (markedTowerRefinedShapeFFOrbitView reference.orbits) stateValid.runtime.orbits referenceValid.runtime.orbits consume
    exact ⟨first.1.trans (same.trans second.1.symm),first.2⟩
  have run := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedShapeFullModels visit
    (fun row => (visit row reference).1) consume groups correct cache valid
  refine ⟨run.1.trans ?_,run.2⟩
  rw [weighted_table_ENTIRE_flat_map_observation]
  calc
    _=(groups.map (fun row => markedTowerRootSourceGuardedGroupObservation plain proper
        row.1 row.2.1 row.2.2 (markedTowerRefinedShapeFFOrbitView reference.orbits) consume)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro row member
      have bounds := marked_tower_root_R_ENTIRE_source_group_bounds plain proper row member
      exact (marked_tower_root_R_ENTIRE_shape_source_rows_full_divided_group vertices header marks row.1 row.2.1 row.2.2
        bounds.1 bounds.2.2.1 reference referenceValid consume).1
    _=markedTowerRootSourceGuardedPositiveObservation plain proper (markedTowerRefinedShapeFFOrbitView reference.orbits) consume := by
      simp only [groups,markedTowerRootSourceGroups,flat_map_weight_sum_integer,
        List.map_map,Function.comp_def,markedTowerRootSourceGuardedPositiveObservation]


theorem marked_tower_root_R_ENTIRE_shape_source_rows_full_miss_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootShapeSourceRowsFullMiss plain proper cache
    weightedTableObservation run.1 consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum ∧
      MarkedTowerRefinedShapeFullModels run.2 := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  have flat := marked_tower_root_R_ENTIRE_shape_source_rows_full_flat_cache plain proper cache valid consume
  have nonflat := marked_tower_root_R_ENTIRE_shape_source_rows_full_positive_execution vertices header marks
    (markedTowerRootShapeSourceRowsFullFlat plain proper cache).2 cache flat.2 valid consume
  refine ⟨?_,nonflat.2⟩
  unfold markedTowerRootShapeSourceRowsFullMiss
  rw [weighted_table_compact_observation,weighted_table_observation_append,flat.1,nonflat.1]
  exact (marked_tower_root_R_ENTIRE_flat_first_guarded_source_original_graph_census vertices header marks (markedTowerRefinedShapeFFOrbitView cache.orbits)
    valid.runtime.orbits consume).symm


theorem marked_tower_root_R_ENTIRE_shape_source_rows_full_miss_original_output_fiber
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache)
    (wanted : List Nat) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    weightedTableLookup (markedTowerRootShapeSourceRowsFullMiss plain proper cache).1 wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_root_R_ENTIRE_shape_source_rows_full_miss_original_graph_census vertices header marks cache valid _).1.trans
    (finite_listing_indicator_count_integer _ _)


theorem marked_tower_root_R_ENTIRE_shape_source_rows_full_group_divmod
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache)
    (wanted : List Nat) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let numerator := weightedTableLookup (markedTowerRootShapeSourceRowsFullGroupNumerator plain proper sigma j sing cache).1 wanted
    (Factorial j : Int)*weightedTableLookup
      (markedTowerRootShapeSourceRowsFullDividedGroup plain proper sigma j sing cache).1 wanted=numerator ∧
      numerator%(Factorial j : Int)=0 := by
  dsimp only
  have divisible := marked_tower_root_R_ENTIRE_shape_source_rows_full_group_divisible vertices header marks sigma j sing
    sigmaBound arityBound cache valid (fun word => if word=wanted then 1 else 0)
  change (Factorial j : Int)∣weightedTableLookup _ wanted at divisible
  constructor
  · unfold markedTowerRootShapeSourceRowsFullDividedGroup
    rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_source_table_coalesce_ENTIRE_unique _) (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
    unfold weightedTableLookup
    rw [weighted_table_coalesce_observation]
    exact Int.mul_ediv_cancel' divisible
  · obtain ⟨multiple,same⟩ := divisible
    rw [same]
    exact Int.mul_emod_right _ _


theorem marked_tower_root_R_ENTIRE_shape_source_rows_full_miss_cache_models
    (plain proper : Nat) (cache : (MarkedTowerRefinedShapeFullContext F G K V)) (valid : MarkedTowerRefinedShapeFullModels cache) :
    MarkedTowerRefinedShapeFullModels (markedTowerRootShapeSourceRowsFullMiss plain proper cache).2 := by
  have flat := marked_tower_root_R_ENTIRE_shape_source_rows_full_flat_cache plain proper cache valid (fun _ => 0)
  have loop := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedShapeFullModels
    (fun row : Nat×Nat×Nat => markedTowerRootShapeSourceRowsFullDividedGroup plain proper row.1 row.2.1 row.2.2)
    (fun _ => []) (fun _ => 0) (markedTowerRootSourceGroups plain proper)
    (by
      intro row member state stateValid
      have bound := marked_tower_root_R_ENTIRE_source_group_bounds plain proper row member
      refine ⟨?_,?_⟩
      · simp [weightedTableObservation,sum_map_zero_integer]
      · exact (marked_tower_root_R_ENTIRE_shape_source_guarded_rows_full_group_observation
          plain proper row.1 row.2.1 row.2.2 bound.1 state stateValid (fun _ => 0)).2)
    (markedTowerRootShapeSourceRowsFullFlat plain proper cache).2 flat.2
  exact loop.2

noncomputable def markedTowerRefinedShapeSourceFullPublicDegreeMiss {F G K V : Type} (n s : Int)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    FiniteWeightedTable (List Int)×MarkedTowerRefinedShapeFullContext F G K V :=
  let run := markedTowerRootShapeSourceRowsFullMiss (n-s).toNat (s-1).toNat cache
  (weightedTablePushforward (fun word => word.map Int.ofNat) run.1,run.2)


noncomputable def markedTowerRefinedShapeSourceFullPublicDegreeQuery {F G K V : Type} (n s : Int)
    (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    Except (Int×Int) (FiniteWeightedTable (List Int))×MarkedTowerRefinedShapeFullContext F G K V :=
  if s-1<1 ∨ n<s then (.error (n,s),cache) else
    match markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt with
    | some table => (.ok (markedTowerRefinedDegreeTableCopy table),cache)
    | none =>
      let loaded := markedTowerRefinedShapeFullDiskLoad cache
      match markedTowerSourceMemoFind (n,s) loaded.1 with
      | some table => (.ok (markedTowerRefinedDegreeTableCopy table),{loaded.2 with tt := (
          markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect (fun entry => .closed entry.1 entry.2)
            (n,s) table loaded.2.tt)})
      | none =>
        let run := markedTowerRefinedShapeSourceFullPublicDegreeMiss n s loaded.2
        (.ok (markedTowerRefinedDegreeTableCopy run.1),{run.2 with tt := (
          markedTowerNamespaceStore markedTowerRefinedDegreeClosedSelect (fun entry => .closed entry.1 entry.2)
            (n,s) run.1 run.2.tt)})


/-- Primitive actual full-context closed stores are the same genuine TT
operation as the independently proved degree interface; FF is retained. -/
theorem marked_tower_refined_shape_source_full_public_degree_ENTIRE_closed_store_models
    (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (valid : MarkedTowerRefinedShapeFullModels cache) (correct : MarkedTowerRefinedPublicDegreeTableCorrect key table) :
    MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeFullStoreClosed key table cache) :=
  by
  have core := marked_tower_refined_public_degree_ENTIRE_closed_store_models key table
    (markedTowerRefinedShapeFullView cache) (marked_tower_refined_shape_full_ENTIRE_core_models cache valid) correct
  exact ⟨core.runtime,core.closed,core.disk,valid.groups⟩

theorem marked_tower_refined_shape_source_full_public_degree_ENTIRE_closed_stored
    (key : Int×Int) (table : FiniteWeightedTable (List Int)) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect key (markedTowerRefinedShapeFullStoreClosed key table cache).tt=some table :=
  (marked_tower_refined_public_degree_ENTIRE_closed_assignment key table (markedTowerRefinedShapeFullView cache)).2.2.2

/-- Existing signed disk is reused; the absent-file model installs the empty
signed disk. File parsing/getter effects remain a separate required gate. -/
theorem marked_tower_refined_shape_source_full_public_degree_ENTIRE_disk_load_models
    (cache : MarkedTowerRefinedShapeFullContext F G K V) (valid : MarkedTowerRefinedShapeFullModels cache) :
    let run := markedTowerRefinedShapeFullDiskLoad cache
    MarkedTowerSourceMemoModels MarkedTowerRefinedPublicDegreeTableCorrect run.1 ∧
      MarkedTowerRefinedShapeFullModels run.2 := by
  have actual :
      (markedTowerRefinedShapeFullDiskLoad cache).1=(markedTowerRefinedDegreeDiskLoad (markedTowerRefinedShapeFullView cache)).1 ∧
      markedTowerRefinedShapeFullView (markedTowerRefinedShapeFullDiskLoad cache).2=
        (markedTowerRefinedDegreeDiskLoad (markedTowerRefinedShapeFullView cache)).2 ∧
      (markedTowerRefinedShapeFullDiskLoad cache).2.orbits=cache.orbits := by
    unfold markedTowerRefinedShapeFullDiskLoad markedTowerRefinedDegreeDiskLoad
    dsimp only [markedTowerRefinedShapeFullView]
    cases markedTowerNamespaceFind markedTowerRefinedDegreeDiskSelect () cache.tt <;> exact ⟨rfl,rfl,rfl⟩
  have reference := marked_tower_refined_public_degree_ENTIRE_disk_load (markedTowerRefinedShapeFullView cache)
    (marked_tower_refined_shape_full_ENTIRE_core_models cache valid)
  have core : MarkedTowerRefinedDegreeContextModels
      (markedTowerRefinedShapeFullView (markedTowerRefinedShapeFullDiskLoad cache).2) := by
    rw [actual.2.1]
    exact reference.2.2.2.2
  refine ⟨actual.1.symm ▸ reference.2.2.2.1,core.runtime,core.closed,core.disk,?_⟩
  change MarkedTowerSourceMemoModels MarkedTowerRefinedShapeGroupsCorrect
    (markedTowerNamespaceView markedTowerRefinedShapeFFGroupsSelect
      (markedTowerRefinedShapeFullDiskLoad cache).2.orbits.ff.dictionary)
  rw [actual.2.2]
  exact valid.groups


/-- The computed public fallback now executes source DP rows, full W/root
loops and every actual FF/TT cache update. Its contract ranges over ALL
original physical populations and arbitrary signed output-word consumers. -/
theorem marked_tower_refined_shape_source_full_public_degree_ENTIRE_miss_original_contract
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (valid : MarkedTowerRefinedShapeFullModels cache) :
    MarkedTowerRefinedPublicDegreeTableCorrect (n,s) (markedTowerRefinedShapeSourceFullPublicDegreeMiss n s cache).1 ∧
      MarkedTowerRefinedShapeFullModels (markedTowerRefinedShapeSourceFullPublicDegreeMiss n s cache).2 := by
  constructor
  · constructor
    · have unique : (((markedTowerRootShapeSourceRowsFullMiss (n-s).toNat (s-1).toNat cache).1).map Prod.fst).Nodup :=
        marked_tower_source_table_compact_ENTIRE_unique _
      have mapped := nodup_map_on unique (fun a _ b _ (same : a.map Int.ofNat=b.map Int.ofNat) => by
        have recovered := congrArg (List.map Int.toNat) same
        simp only [List.map_map] at recovered
        change a.map (fun n => n)=b.map (fun n => n) at recovered
        simpa only [List.map_id'] using recovered)
      simpa only [markedTowerRefinedShapeSourceFullPublicDegreeMiss,weightedTablePushforward,List.map_map,Function.comp_def] using mapped
    · intro C vertices header marks sizeEq marksEq consume
      have total := marked_tower_original_root_ENTIRE_proper_color_total vertices header marks
      have plain : (n-s).toNat=(markedTowerNumericProperColorPool vertices header marks false).elements.length := by
        dsimp only at sizeEq marksEq; omega
      have proper : (s-1).toNat=(markedTowerNumericProperColorPool vertices header marks true).elements.length := by
        dsimp only at marksEq; omega
      unfold markedTowerRefinedShapeSourceFullPublicDegreeMiss
      rw [weighted_table_pushforward_observation,plain,proper]
      exact (marked_tower_root_R_ENTIRE_shape_source_rows_full_miss_original_graph_census vertices header marks
        cache valid (fun word => consume (word.map Int.ofNat))).1
  · exact marked_tower_root_R_ENTIRE_shape_source_rows_full_miss_cache_models _ _ cache valid

theorem marked_tower_refined_shape_source_full_public_degree_ENTIRE_invalid
    (n s : Int) (invalid : s-1<1 ∨ n<s) (cache : MarkedTowerRefinedShapeFullContext F G K V) :
    markedTowerRefinedShapeSourceFullPublicDegreeQuery n s cache=(.error (n,s),cache) := by
  simp only [markedTowerRefinedShapeSourceFullPublicDegreeQuery,ite_eq_left invalid]


theorem marked_tower_refined_shape_source_full_public_degree_ENTIRE_closed_hit
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (table : FiniteWeightedTable (List Int))
    (found : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=some table) :
    markedTowerRefinedShapeSourceFullPublicDegreeQuery n s cache=(.ok table,cache) := by
  simp only [markedTowerRefinedShapeSourceFullPublicDegreeQuery,ite_eq_right guard,found,
    marked_tower_refined_public_degree_ENTIRE_copy_content]


theorem marked_tower_refined_shape_source_full_public_degree_ENTIRE_disk_hit
    (n s : Int) (guard : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerRefinedShapeFullContext F G K V)
    (absent : markedTowerNamespaceFind markedTowerRefinedDegreeClosedSelect (n,s) cache.tt=none)
    (table : FiniteWeightedTable (List Int))
    (found : markedTowerSourceMemoFind (n,s) (markedTowerRefinedShapeFullDiskLoad cache).1=some table) :
    markedTowerRefinedShapeSourceFullPublicDegreeQuery n s cache=
      (.ok table,markedTowerRefinedShapeFullStoreClosed (n,s) table (markedTowerRefinedShapeFullDiskLoad cache).2) := by
  simp only [markedTowerRefinedShapeSourceFullPublicDegreeQuery,ite_eq_right guard,absent,found,
    marked_tower_refined_public_degree_ENTIRE_copy_content,markedTowerRefinedShapeFullStoreClosed]

end ReducibleFlow.Formal
