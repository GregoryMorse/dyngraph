module
public import ElectionAssemblyCounting
public import EquivariantPartitionBlocks

public import SingleBlockOrbitAnchorIndependence
public import ActualStrongRootFixedFormula

public import CyclicAssignedStrongFamilies
public import TerminalPortValidity

public import ElectionAssemblyHeaderWeights
public import SignedElectionAssemblyFormula

public import IntegerMarkedProducts

public import ElectionAssemblyFibers
public import AnchorMassVectorAssembly
public import DependentPiLabelTransport

public import ElectionHeaderChoiceReindexing
public import EquivariantMarkedHeaderRelabeling

public import FiniteOrbitInventoryKernel

public import EquivariantInventoryTables
public import EquivariantAcyclicInventoryConfigurations

public import SingleOrbitPartitionRegionCoordinates

public import EquivariantAcyclicInventoryKernel

public import InvariantSubsetOrbitCounting
public import AnchorKernelAssembly

public import EquivariantAcyclicInventoryConvolution

public import EquivariantAcyclicHistogramRecurrence

public import StrongSetAnchorSignedCounts

public import StandaloneUnlabeledCfgFilteredLoops
public import NumericAnchoredVectorRecurrences

public import StandaloneUnlabeledCfgBRows

public import MarkedRemainderSourceLayers

public import IntegerProductSigmaReindexing

public import NumericInvariantVectorSummation

public import RationalSeriesNormalization
public import CyclicCentralizerDilation
public import RationalDivisorReindexing

public import SeseNormalizedBijectionCounts
public import MarkedGrammarRelabeling

public import FocusMarkedComponents
public import FocusForestSpecies
public import StrongSetOrbitCharts

public import StrongSingleOrbitNumeric
public import StrongClassDilationWeights

public import SeseBlockPhiCounts

public import TwoHeaderMassRelabeling
public import EquivariantElectionSCCAssemblyPart01
import all EquivariantElectionSCCAssemblyPart01

@[expose] public section

set_option autoImplicit false


-- FR716: actual component-orbit no-cross/source sieve and complete ordinary orbit phase/W content.

set_option autoImplicit false

/-! FR717: actual every-source SCC return graphs and root-free all-valid orbit phase content. -/
set_option autoImplicit false
/-! FR718: entire original fixed-graph two-color SCC-orbit count and actual signed return-graph/header fibers. -/
set_option autoImplicit false
/-! FR719: BOTH global physical header/orbit-return inverses and ENTIRE original fixed-graph colored physical-header count. -/
set_option autoImplicit false
/-! FR720: BOTH original fixed-SCC/independent physical partition-return-cross inverses and complete colored graph-count regrouping. -/
set_option autoImplicit false
/-! FR721: BOTH original equivariant header-cross exchange maps and ENTIRE physical marked-cross/covariant-header count factorization. -/
set_option autoImplicit false
/-! FR722: BOTH unmarked orbit-header/covariant-system maps and ENTIRE original fixed-graph colored sum with physical cross edges factored. -/
set_option autoImplicit false
/-! FR723: ENTIRE original fixed every-election count with both physical cross and strong regions summed to genuine actual return-orbit contents. -/
set_option autoImplicit false
/-! FR724: ENTIRE original fixed every-election return-content formula with actual remaining acyclic core*2^kappa and exact inventory exponent. -/
set_option autoImplicit false
/-! FR725: BOTH original ordinary graph-header/W-region inverse maps, full B/D inventory joins, and actual original partition phase*f1*W content. -/
set_option autoImplicit false
/-! FR726: BOTH unpointed all-valid physical partition/assignment maps and ENTIRE original marked phase*V_all-minus-ordinary content, including derangements. -/
set_option autoImplicit false
/-! FR727: ENTIRE original fixed-graph count on independent invariant-support partitions, actual remaining acyclic core and complete cross inventory kernel. Signed return content normalization remains open. -/
set_option autoImplicit false

/-! FR728: BOTH actual restricted/original orbit maps, full physical return conjugacy and exact signed-content restriction join to the entire original marked*B-core*inventory count. -/
set_option autoImplicit false

/-! FR729: ENTIRE original fixed every-election graph count in complete physical signed marked/D inventory convolution, with exact elimination of the marked inventory. -/
set_option autoImplicit false

/-! FR730: ENTIRE original signed marked stock anchor/period/complete-cycle phase recurrence, original empty base and strict recursive decrease; existing ordinary phase evaluator joined. -/
set_option autoImplicit false

/-! FR731: Actual full-return conjugacy, complete signed stock/D/cross transport and ENTIRE original fixed-graph cycle-length histogram formula with exact binomial multiplicities. -/
set_option autoImplicit false

/-! FR732: ENTIRE original signed marked-stock anchored cycle-length histogram recurrence, exact original phase rows and physical anchor conjugacy, with all repeated-cycle binomial multiplicities. -/
set_option autoImplicit false

/-! FR733: Actual MIXED signed source graph/header stock, literal empty -1 dictionary, full exact-period ordinary/marked phase key interfaces and general original parent key/sign update laws. Global colored anchor recursion remains open. -/
set_option autoImplicit false

/-! FR734: BOTH global actual colored anchor/rest maps, full key/mass/sign transport and ENTIRE original mixed signed dictionary two-branch physical/complete-cycle phase recurrence. Native profile/dictionary/assembly/cache joins remain open. -/
set_option autoImplicit false

/-! FR735: ENTIRE original mixed source stock under physical conjugacy, exact anchored cycle-histogram multiplicities and period-first divisor/compatible-support recursion. Literal multiset/dictionary/assembly/cache joins remain open. -/
set_option autoImplicit false

/-! FR736: ENTIRE original mixed signed stock joined to exact quotient V_all-minus-ordinary masses, BOTH recursive physical stocks and literal last-anchor/Vp/divisor/Vdiv/_ms_subs/_ms_choice/gamma/complement source-word counting recurrence. Sparse dictionary/cache execution and V_all source evaluators remain open. -/
set_option autoImplicit false

/-! FR737: ENTIRE literal mixed source sparse dictionary body, both item branches/subtractive assignments/zero filtering, complete inventory/key inverses and unfuelled full original-stock evaluator with actual getters, positive sorted unique nonzero keys. Primitive V_all source evaluators, cache/assembly/Burnside/PROGRAM remain open. -/
set_option autoImplicit false

/-! FR738: ENTIRE original fixed-graph/mixed assembly inventory/source-orbit sieve with BOTH independent physical layer maps, actual old-marked remainder/full unmarked-header gcd cross factor and exact empty+1. Global source/assembly stock regrouping, literal assembly/cache/V_all/Burnside/PROGRAM remain open. -/
set_option autoImplicit false


-- FR739: ENTIRE original mixed source/assembly stock convolution on ALL actual physical supports and complete inventories.
set_option autoImplicit false


-- FR740: ENTIRE original mixed assembly numeric/positive-word multiset recurrence and complete literal key/gcd cell.
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u w
variable {V W : Type u}
open Classical

/-- Complete numeric cycle vectors become the LITERAL full _ms_subs,
original selected-key _ms_choice and Counter complement loop. The inner
cell retains both complete TRUE stocks and the full gcd cross factor. -/
theorem election_mixed_assembly_stock_ENTIRE_literal_multiset_recursion (profile : NumericCycleProfile)
    (inventory : Nat → Nat) (nonempty : unrestrictedCycleProfileWord profile≠[]) :
    electionMixedAssemblyWordStock (unrestrictedCycleProfileWord profile) inventory =
      ((standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)).map (fun selected =>
        (standaloneUnlabeledMsChoice (unrestrictedCycleProfileWord profile) selected : Int) *
          electionMixedAssemblyWordConvolution selected
            (standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile) selected) inventory)).sum := by
  have lengthPositive : 0<(unrestrictedCycleProfileWord profile).length := by
    cases same : unrestrictedCycleProfileWord profile with
    | nil => exact False.elim (nonempty same)
    | cons _ _ => simp only [List.length_cons]; omega
  have massPositive := unrestricted_cycle_positive_size (unrestrictedCycleProfileWord profile) (unrestricted_profile_word_positive profile)
  have inhabited : Nonempty (NumericCycleProfileVertex profile) :=
    (election_finite_listing_ENTIRE_nonempty_positive (numericCycleProfileVertexListing profile)).mpr (by
      rw [numeric_cycle_profile_vertex_weight,←unrestricted_profile_word_weight]
      omega)
  have original := election_numeric_mixed_assembly_stock_ENTIRE_vector_recursion profile inventory inhabited
  rw [←election_mixed_assembly_word_ENTIRE_numeric_profile] at original
  have loop := standalone_unlabeled_whole_weighted_numeric_loop profile
    (fun selected remainder => electionMixedAssemblyWordConvolution selected remainder inventory)
  refine original.trans (Eq.symm (loop.trans ?_))
  exact congrArg List.sum (List.map_congr_left (fun vector _ =>
    congrArg (fun n : Int => numericCycleSelectionBinomial profile vector*n)
      (election_mixed_assembly_word_convolution_ENTIRE_numeric_profiles
        (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) inventory)))

/-- EVERY original positive sorted source tuple satisfies the WHOLE
original mixed assembly counting recurrence on its literal multiset loop.
This is the full counting interface; sparse dictionary/evaluator/cache
execution and the remaining original PROGRAM joins are still separate. -/
theorem election_mixed_assembly_stock_ENTIRE_all_positive_sorted_word_recursion (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·))
    (nonempty : word≠[]) (inventory : Nat → Nat) :
    electionMixedAssemblyWordStock word inventory =
      ((standaloneUnlabeledMsSubs word).map (fun selected =>
        (standaloneUnlabeledMsChoice word selected : Int) *
          electionMixedAssemblyWordConvolution selected (standaloneUnlabeledMsSub word selected) inventory)).sum := by
  let profile := standaloneUnlabeledWordProfile word positive
  have canonical : unrestrictedCycleProfileWord profile=word :=
    (standalone_unlabeled_word_profile_sorted word positive).trans
      (List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
        (sorted_mass_list_ordered word) ordered (sorted_mass_list_permutation word))
  have original := election_mixed_assembly_stock_ENTIRE_literal_multiset_recursion profile inventory
    (fun empty => nonempty (canonical.symm.trans empty))
  rw [canonical] at original
  exact original

/-- Empty original assembly graphs give the exact literal {():1}
dictionary coefficient on EVERY full inventory. -/
theorem election_mixed_assembly_word_stock_ENTIRE_empty_dictionary (inventory : Nat → Nat) :
    electionMixedAssemblyWordStock [] inventory=if (fun _ => 0)=inventory then 1 else 0 := by
  unfold electionMixedAssemblyWordStock
  rw [dite_eq_left (by simp)]
  apply election_mixed_assembly_stock_ENTIRE_original_empty_dictionary
  intro vertex
  exact Fin.elim0 vertex.fst.snd


/-- Complete bounded-list regrouping. Bounds cover EVERY occurrence;
they are not a finite-prefix approximation to an infinite inventory. -/
theorem election_word_inventory_ENTIRE_prefix_weight (word : List Nat) (bound : Nat)
    (bounded : ∀ length,length ∈ word → length≤bound) (weight : Nat → Nat) :
    NatPrefixSum (bound+1) (fun length => word.count length*weight length)=(word.map weight).sum := by
  induction word with
  | nil => simp only [NatPrefixSum,List.count_nil,Nat.zero_mul,sum_map_zero_weights,List.map_nil,List.sum_nil]
  | cons head tail ih =>
    let index : Fin (bound+1) := ⟨head,Nat.lt_succ_of_le (bounded head List.mem_cons_self)⟩
    have single : NatPrefixSum (bound+1) (fun length => if length=head then weight head else 0)=weight head := by
      refine Eq.trans ?_ (sum_map_single_weight (finListing (bound+1)).nodup index ((finListing (bound+1)).complete index) (weight head))
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      dsimp only
      by_cases same : i.val=head
      · rw [ite_eq_left same,ite_eq_left (show i=index from Fin.ext same)]
      · rw [ite_eq_right same,ite_eq_right (fun full : i=index => same (congrArg Fin.val full))]
    have rows : NatPrefixSum (bound+1) (fun length => (head::tail).count length*weight length) =
      NatPrefixSum (bound+1) (fun length => if length=head then weight head else 0) +
        NatPrefixSum (bound+1) (fun length => tail.count length*weight length) := by
      refine Eq.trans ?_ (sum_map_add_weights (finListing (bound+1)).elements
        (fun i => if i.val=head then weight head else 0) (fun i => tail.count i.val*weight i.val))
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      dsimp only
      by_cases same : head=i.val
      · subst head
        simp only [List.count_cons_self,ite_true,Nat.add_mul,Nat.one_mul,Nat.add_comm]
      · rw [List.count_cons_of_ne same,ite_eq_right (Ne.symm same),Nat.zero_add]
    rw [rows,single,ih (fun length member => bounded length (List.mem_cons_of_mem head member))]
    rfl

/-- The complete physical inventory gcd exponent is EXACTLY the
source's `_ms_kappa(V,K) = sum(gcd(p,q) for p in V for q in K)`.
Repeated occurrences in BOTH words remain independent. -/
theorem election_word_inventory_ENTIRE_literal_ms_kappa (left right : List Nat) (leftBound rightBound : Nat)
    (leftBounded : ∀ length,length ∈ left → length≤leftBound)
    (rightBounded : ∀ length,length ∈ right → length≤rightBound) :
    OrbitInventoryEdgeKernel leftBound rightBound left.count right.count=unrestrictedCycleCross left right := by
  unfold OrbitInventoryEdgeKernel
  have rows : NatPrefixSum (leftBound+1) (fun length => NatPrefixSum (rightBound+1)
      (fun other => left.count length*(right.count other*Nat.gcd length other))) =
    NatPrefixSum (leftBound+1) (fun length => left.count length*(right.map (fun other => Nat.gcd length other)).sum) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro length _
    exact (sum_map_mul_left_nat (finListing (rightBound+1)).elements (left.count length.val)
      (fun other => right.count other.val*Nat.gcd length.val other.val)).trans
      (congrArg (fun n : Nat => left.count length.val*n)
        (election_word_inventory_ENTIRE_prefix_weight right rightBound rightBounded (fun other => Nat.gcd length.val other)))
  exact rows.trans (election_word_inventory_ENTIRE_prefix_weight left leftBound leftBounded
    (fun length => (right.map (fun other => Nat.gcd length other)).sum))

noncomputable def electionOrbitUnmarkedColorWord {I : Type u} (orbits : List I) (period : I → Nat) (colors : I → Bool) : List Nat :=
  sortedMassList ((orbits.filter (fun orbit => !(colors orbit))).map period)

theorem election_orbit_unmarked_word_ENTIRE_inventory {I : Type u} (orbits : List I) (period : I → Nat)
    (colors : I → Bool) :
    (electionOrbitUnmarkedColorWord orbits period colors).count =
      fun length => (orbits.map (fun orbit => if colors orbit=true then 0 else if period orbit=length then 1 else 0)).sum := by
  funext length
  unfold electionOrbitUnmarkedColorWord
  rw [(sorted_mass_list_permutation _).count_eq]
  induction orbits with
  | nil => rfl
  | cons orbit tail ih =>
    cases marked : colors orbit <;> by_cases same : period orbit=length <;> simp [marked,same,ih,Nat.add_comm]

noncomputable def electionMixedAssemblyDataWord (vertices : FiniteListing V) {permutation : LabelIso V V}
    (data : ElectionMixedAssemblyData permutation) : List Nat :=
  electionOrbitUnmarkedColorWord (equivariantPartitionBlockOrbitListing vertices data.fst).elements
    (StrongSetBlockCyclePeriod vertices data.fst) data.snd

/-- Every physical mixed key has its genuine complete positive sorted
word, retaining ALL unmarked component orbits and their periods. -/
theorem election_mixed_assembly_data_word_ENTIRE_original_inventory (vertices : FiniteListing V)
    {permutation : LabelIso V V} (data : ElectionMixedAssemblyData permutation) :
    (electionMixedAssemblyDataWord vertices data).count=electionMixedAssemblyDataInventory vertices data :=
  election_orbit_unmarked_word_ENTIRE_inventory _ _ _

theorem election_mixed_assembly_data_word_ENTIRE_original_alphabet (vertices : FiniteListing V)
    {permutation : LabelIso V V} (data : ElectionMixedAssemblyData permutation) :
    (∀ length,length ∈ electionMixedAssemblyDataWord vertices data → 0<length ∧ length≤vertices.elements.length) ∧
      (electionMixedAssemblyDataWord vertices data).Pairwise (· ≤ ·) := by
  refine ⟨?_,sorted_mass_list_ordered _⟩
  intro length member
  have original := (sorted_mass_list_permutation
    (((equivariantPartitionBlockOrbitListing vertices data.fst).elements.filter (fun orbit => !(data.snd orbit))).map
      (StrongSetBlockCyclePeriod vertices data.fst))).mem_iff.mp member
  obtain ⟨orbit,_,same⟩ := List.mem_map.mp original
  subst length
  exact ⟨finite_orbit_period_positive (quotientListing vertices data.fst.val)
    (equivariantPartitionBlockPermutation data.fst) orbit,
    Nat.le_trans (finite_orbit_period_bounded (quotientListing vertices data.fst.val)
      (equivariantPartitionBlockPermutation data.fst) orbit) (set_partition_block_listing_bound vertices data.fst.val)⟩

/-- Every actual remaining physical mixed key has the LITERAL source
_ms_kappa exponent against the ENTIRE selected vertex cycle word. -/
theorem election_mixed_assembly_ENTIRE_actual_key_literal_ms_kappa (selected : NumericCycleProfile)
    (vertices : FiniteListing V) {permutation : LabelIso V V} (data : ElectionMixedAssemblyData permutation) :
    OrbitInventoryEdgeKernel (numericCycleProfileWeight selected) vertices.elements.length
      selected.multiplicity (electionMixedAssemblyDataInventory vertices data) =
      unrestrictedCycleCross (unrestrictedCycleProfileWord selected) (electionMixedAssemblyDataWord vertices data) := by
  have left : (unrestrictedCycleProfileWord selected).count=selected.multiplicity :=
    funext (unrestricted_profile_word_multiplicity selected)
  have right := election_mixed_assembly_data_word_ENTIRE_original_inventory vertices data
  rw [←left,←right]
  apply election_word_inventory_ENTIRE_literal_ms_kappa
  · intro length member
    exact Nat.le_trans (nat_member_le_list_sum member) (Nat.le_of_eq (unrestricted_profile_word_weight selected))
  · intro length member
    exact (election_mixed_assembly_data_word_ENTIRE_original_alphabet vertices data).1 length member |>.2

/-- Literal sorted key concatenation preserves the COMPLETE sum of
both inventories; no output-key prefix or nonzero assumption is used. -/
theorem election_mixed_assembly_ENTIRE_sorted_key_merge (left right : List Nat) :
    (sortedMassList (left++right)).count=addOrbitInventories left.count right.count := by
  funext length
  rw [(sorted_mass_list_permutation _).count_eq,List.count_append]
  rfl


/-- A genuine complete positive sorted word for EVERY actual mixed
inventory fiber. Choice selects only an original physical representative;
the complete count inventory and sorted-word uniqueness are proved. -/
noncomputable def electionMixedInventoryKeyWord (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : FiniteTagImage (electionMixedAssemblyDataInventory vertices (permutation := permutation))) : List Nat :=
  electionMixedAssemblyDataWord vertices (Classical.choose inventory.property)

theorem election_mixed_inventory_key_word_ENTIRE_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : FiniteTagImage (electionMixedAssemblyDataInventory vertices (permutation := permutation))) :
    (electionMixedInventoryKeyWord vertices permutation inventory).count=inventory.val :=
  (election_mixed_assembly_data_word_ENTIRE_original_inventory vertices (Classical.choose inventory.property)).trans
    (Classical.choose_spec inventory.property)

theorem election_mixed_inventory_key_word_ENTIRE_alphabet (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : FiniteTagImage (electionMixedAssemblyDataInventory vertices (permutation := permutation))) :
    (∀ length,length ∈ electionMixedInventoryKeyWord vertices permutation inventory → 0<length ∧ length≤vertices.elements.length) ∧
      (electionMixedInventoryKeyWord vertices permutation inventory).Pairwise (· ≤ ·) :=
  election_mixed_assembly_data_word_ENTIRE_original_alphabet vertices (Classical.choose inventory.property)

/-- Actual key reconstruction is injective over the ENTIRE finite
image; distinct original inventories never collide under sorting. -/
theorem election_mixed_inventory_key_word_ENTIRE_injective (vertices : FiniteListing V) (permutation : LabelIso V V)
    (first second : FiniteTagImage (electionMixedAssemblyDataInventory vertices (permutation := permutation)))
    (same : electionMixedInventoryKeyWord vertices permutation first=electionMixedInventoryKeyWord vertices permutation second) :
    first=second :=
  Subtype.ext ((election_mixed_inventory_key_word_ENTIRE_inventory vertices permutation first).symm.trans
    ((congrArg (fun word : List Nat => word.count) same).trans (election_mixed_inventory_key_word_ENTIRE_inventory vertices permutation second)))

theorem election_numeric_mixed_key_ENTIRE_literal_ms_kappa (selected remainder : NumericCycleProfile)
    (inventory : FiniteTagImage (electionMixedAssemblyDataInventory (numericCycleProfileVertexListing remainder)
      (permutation := numericCycleProfilePermutation remainder))) :
    OrbitInventoryEdgeKernel (numericCycleProfileWeight selected) (numericCycleProfileWeight remainder)
      selected.multiplicity inventory.val =
    unrestrictedCycleCross (unrestrictedCycleProfileWord selected)
      (electionMixedInventoryKeyWord (numericCycleProfileVertexListing remainder) (numericCycleProfilePermutation remainder) inventory) := by
  have actual := election_mixed_assembly_ENTIRE_actual_key_literal_ms_kappa selected
    (numericCycleProfileVertexListing remainder) (Classical.choose inventory.property)
  rw [numeric_cycle_profile_vertex_weight,Classical.choose_spec inventory.property] at actual
  exact actual

/-- FULL original source/assembly cell on its actual key words: literal
sorted concatenation and literal _ms_kappa replace the complete inventory
operations on EVERY physical key. This still sums the complete physical
key image; sparse source dictionaries are joined separately. -/
theorem election_mixed_assembly_word_convolution_ENTIRE_original_literal_key_cell (selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) :
    electionMixedAssemblyWordConvolution (unrestrictedCycleProfileWord selected) (unrestrictedCycleProfileWord remainder) inventory =
      if 0<numericCycleProfileWeight selected then
        ((finiteTagImageListing (electionMixedAssemblyDataListing (numericCycleProfileVertexListing selected)
          (numericCycleProfilePermutation selected))
          (electionMixedAssemblyDataInventory (numericCycleProfileVertexListing selected))).elements.map (fun leftKey =>
          ((finiteTagImageListing (electionMixedAssemblyDataListing (numericCycleProfileVertexListing remainder)
            (numericCycleProfilePermutation remainder))
            (electionMixedAssemblyDataInventory (numericCycleProfileVertexListing remainder))).elements.map (fun rightKey =>
              electionMixedSourceWordStock (unrestrictedCycleProfileWord selected) leftKey.val *
              electionMixedAssemblyWordStock (unrestrictedCycleProfileWord remainder) rightKey.val *
              (if (sortedMassList
                  (electionMixedInventoryKeyWord (numericCycleProfileVertexListing selected) (numericCycleProfilePermutation selected) leftKey ++
                    electionMixedInventoryKeyWord (numericCycleProfileVertexListing remainder) (numericCycleProfilePermutation remainder) rightKey)).count=inventory then
                (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord selected)
                  (electionMixedInventoryKeyWord (numericCycleProfileVertexListing remainder) (numericCycleProfilePermutation remainder) rightKey) : Nat)
              else 0))).sum)).sum
      else 0 := by
  rw [election_mixed_assembly_word_convolution_ENTIRE_numeric_profiles]
  unfold electionNumericMixedAssemblySourceConvolution
  by_cases filled : 0<numericCycleProfileWeight selected
  · rw [ite_eq_left filled,ite_eq_left filled]
    apply congrArg List.sum
    apply List.map_congr_left
    intro leftKey _
    apply congrArg List.sum
    apply List.map_congr_left
    intro rightKey _
    have keys : (sortedMassList
        (electionMixedInventoryKeyWord (numericCycleProfileVertexListing selected) (numericCycleProfilePermutation selected) leftKey ++
          electionMixedInventoryKeyWord (numericCycleProfileVertexListing remainder) (numericCycleProfilePermutation remainder) rightKey)).count =
        addOrbitInventories leftKey.val rightKey.val := by
      rw [election_mixed_assembly_ENTIRE_sorted_key_merge,
        election_mixed_inventory_key_word_ENTIRE_inventory,election_mixed_inventory_key_word_ENTIRE_inventory]
    rw [election_mixed_source_word_ENTIRE_numeric_profile,election_mixed_assembly_word_ENTIRE_numeric_profile,keys]
    unfold electionNumericMixedAssemblyCrossCoefficient
    dsimp only
    by_cases same : addOrbitInventories leftKey.val rightKey.val=inventory
    · rw [ite_eq_left same,ite_eq_left same,election_numeric_mixed_key_ENTIRE_literal_ms_kappa selected remainder rightKey]
    · simp only [same,ite_false,Int.natCast_zero]
  · rw [ite_eq_right filled,ite_eq_right filled]

end ReducibleFlow.Formal


-- FR741: ENTIRE literal sparse assembly body/unfuelled evaluator/actual getters/WHOLE original fixed-graph count; V_all implementation/cache/Burnside/PROGRAM joins remain open.
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u w z
variable {V : Type u}
open Classical

/-- Equality of EVERY full signed fiber determines EVERY observation
of two finite populations, even with repeated, zero or negative rows.
The finite tag universe is the actual union of BOTH full populations. -/
theorem election_finite_signed_fibers_ENTIRE_observation {A : Type u} {B : Type w} {C : Type z}
    (first : List A) (second : List B) (firstTag : A → C) (secondTag : B → C)
    (firstWeight : A → Int) (secondWeight : B → Int)
    (fibers : ∀ key,(first.map (fun a => if firstTag a=key then firstWeight a else 0)).sum =
      (second.map (fun b => if secondTag b=key then secondWeight b else 0)).sum)
    (observe : C → Int) :
    (first.map (fun a => firstWeight a*observe (firstTag a))).sum =
      (second.map (fun b => secondWeight b*observe (secondTag b))).sum := by
  let left : FiniteListing {a // a ∈ first} := listingFromCover first.attach (fun a => List.mem_attach _ a)
  let right : FiniteListing {b // b ∈ second} := listingFromCover second.attach (fun b => List.mem_attach _ b)
  let tag : Sum {a // a ∈ first} {b // b ∈ second} → C := Sum.elim (fun a => firstTag a.val) (fun b => secondTag b.val)
  let tags := finiteTagImageListing (sumListing left right) tag
  let firstImage := fun a : {a // a ∈ first} => finiteTagImageTag tag (Sum.inl a)
  let secondImage := fun b : {b // b ∈ second} => finiteTagImageTag tag (Sum.inr b)
  have firstGrouped := weighted_tag_grouping_integer first.attach tags firstImage (fun a => firstWeight a.val) (fun key => observe key.val)
  have secondGrouped := weighted_tag_grouping_integer second.attach tags secondImage (fun b => secondWeight b.val) (fun key => observe key.val)
  change (first.attach.map (fun a => firstWeight a.val*observe (firstTag a.val))).sum = _ at firstGrouped
  change (second.attach.map (fun b => secondWeight b.val*observe (secondTag b.val))).sum = _ at secondGrouped
  rw [List.attach_map_val (f := fun a => firstWeight a*observe (firstTag a))] at firstGrouped
  rw [List.attach_map_val (f := fun b => secondWeight b*observe (secondTag b))] at secondGrouped
  refine firstGrouped.trans (Eq.trans ?_ secondGrouped.symm)
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  have leftFiber : (first.attach.map (fun a => @ite Int (firstImage a=key) (Classical.propDecidable _) (firstWeight a.val) 0)).sum =
    (first.map (fun a => if firstTag a=key.val then firstWeight a else 0)).sum := by
    refine Eq.trans (b := (first.attach.map (fun a => if firstTag a.val=key.val then firstWeight a.val else 0)).sum) ?_ ?_
    · apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      by_cases same : firstTag a.val=key.val
      · rw [ite_eq_left same,ite_eq_left (show firstImage a=key from Subtype.ext same)]
      · rw [ite_eq_right same,ite_eq_right (fun full : firstImage a=key => same (congrArg Subtype.val full))]
    · rw [List.attach_map_val (f := fun a => if firstTag a=key.val then firstWeight a else 0)]
  have rightFiber : (second.attach.map (fun b => @ite Int (secondImage b=key) (Classical.propDecidable _) (secondWeight b.val) 0)).sum =
    (second.map (fun b => if secondTag b=key.val then secondWeight b else 0)).sum := by
    refine Eq.trans (b := (second.attach.map (fun b => if secondTag b.val=key.val then secondWeight b.val else 0)).sum) ?_ ?_
    · apply congrArg List.sum
      apply List.map_congr_left
      intro b _
      by_cases same : secondTag b.val=key.val
      · rw [ite_eq_left same,ite_eq_left (show secondImage b=key from Subtype.ext same)]
      · rw [ite_eq_right same,ite_eq_right (fun full : secondImage b=key => same (congrArg Subtype.val full))]
    · rw [List.attach_map_val (f := fun b => if secondTag b=key.val then secondWeight b else 0)]
  exact congrArg (fun n : Int => n*observe key.val) (leftFiber.trans ((fibers key.val).trans rightFiber.symm))

/-- A total representation utility. On every actual sorted key this
returns THAT exact key, as proved below; it supplies no graph grammar. -/
noncomputable def electionInventoryCanonicalWord (inventory : Nat → Nat) : List Nat :=
  if represented : ∃ word : List Nat,word.count=inventory then sortedMassList (Classical.choose represented) else []

theorem election_sorted_words_ENTIRE_count_injective (first second : List Nat)
    (firstOrdered : first.Pairwise (· ≤ ·)) (secondOrdered : second.Pairwise (· ≤ ·)) (same : first.count=second.count) :
    first=second :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ one two => Nat.le_antisymm one two) firstOrdered secondOrdered
    (List.perm_iff_count.mpr (fun length => congrFun same length))

theorem election_inventory_canonical_word_ENTIRE_original_sorted_key (word : List Nat) (ordered : word.Pairwise (· ≤ ·)) :
    electionInventoryCanonicalWord word.count=word := by
  have represented : ∃ candidate : List Nat,candidate.count=word.count := ⟨word,rfl⟩
  unfold electionInventoryCanonicalWord
  rw [dite_eq_left represented]
  apply election_sorted_words_ENTIRE_count_injective _ word (sorted_mass_list_ordered _) ordered
  funext length
  exact ((sorted_mass_list_permutation _).count_eq length).trans (congrFun (Classical.choose_spec represented) length)

/-- Canonical words coincide with the ENTIRE actual physical mixed key,
not a chosen prefix or a surrogate inventory domain. -/
theorem election_inventory_canonical_word_ENTIRE_physical_key (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : FiniteTagImage (electionMixedAssemblyDataInventory vertices (permutation := permutation))) :
    electionInventoryCanonicalWord inventory.val=electionMixedInventoryKeyWord vertices permutation inventory := by
  have key := election_mixed_inventory_key_word_ENTIRE_inventory vertices permutation inventory
  rw [←key]
  exact election_inventory_canonical_word_ENTIRE_original_sorted_key _
    (election_mixed_inventory_key_word_ENTIRE_alphabet vertices permutation inventory).2

/-- ALL signed sparse-table inventory coefficients transport to an
independent finite original graph population for EVERY observation. -/
theorem election_sparse_table_ENTIRE_original_fiber_observation {A : Type w}
    (table : FiniteWeightedTable (List Nat)) (population : List A) (tag : A → Nat → Nat) (weight : A → Int)
    (model : ∀ inventory,weightedTableObservation table (electionSourceInventoryObservation inventory) =
      (population.map (fun a => if tag a=inventory then weight a else 0)).sum)
    (observe : (Nat → Nat) → Int) :
    weightedTableObservation table (fun key => observe key.count) =
      (population.map (fun a => weight a*observe (tag a))).sum := by
  apply election_finite_signed_fibers_ENTIRE_observation table population (fun entry => entry.fst.count) tag Prod.snd weight
  intro inventory
  refine Eq.trans ?_ (model inventory)
  unfold weightedTableObservation electionSourceInventoryObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  by_cases same : entry.fst.count=inventory
  · rw [ite_eq_left same,ite_eq_left same,Int.mul_one]
  · rw [ite_eq_right same,ite_eq_right same,Int.mul_zero]


/-- Weighted grouping over the COMPLETE actual image of a finite
population, keeping every signed fiber and every tag value. -/
theorem election_finite_image_ENTIRE_signed_observation {A : Type u} {C : Type w}
    (population : FiniteListing A) (tag : A → C) (weight : A → Int) (observe : C → Int) :
    (population.elements.map (fun a => weight a*observe (tag a))).sum =
      ((finiteTagImageListing population tag).elements.map (fun key =>
        (population.elements.map (fun a => if tag a=key.val then weight a else 0)).sum*observe key.val)).sum := by
  have grouped := weighted_tag_grouping_integer population.elements (finiteTagImageListing population tag)
    (finiteTagImageTag tag) weight (fun key => observe key.val)
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  apply congrArg (fun n : Int => n*observe key.val)
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases same : tag a=key.val
  · rw [ite_eq_left same,ite_eq_left (show finiteTagImageTag tag a=key from Subtype.ext same)]
  · rw [ite_eq_right same,ite_eq_right (fun full : finiteTagImageTag tag a=key => same (congrArg Subtype.val full))]

/-- A sparse dictionary with ALL correct original coefficients realizes
EVERY signed observation of the TRUE source stock, over its whole
physical mixed inventory image. No key-support premise is supplied. -/
theorem election_source_sparse_table_ENTIRE_inventory_observation (vertices : FiniteListing V) (permutation : LabelIso V V)
    (table : FiniteWeightedTable (List Nat))
    (model : ∀ inventory,weightedTableObservation table (electionSourceInventoryObservation inventory)=
      electionMixedSignedSourceContent vertices permutation inventory) (observe : (Nat → Nat) → Int) :
    weightedTableObservation table (fun key => observe key.count) =
      electionMixedInventorySum vertices permutation (fun inventory => electionMixedSignedSourceContent vertices permutation inventory*observe inventory) := by
  have physical := election_sparse_table_ENTIRE_original_fiber_observation table
    (electionMixedAssemblyDataListing vertices permutation).elements (electionMixedAssemblyDataInventory vertices)
    (electionMixedSourceDataWeight vertices) (fun inventory => (model inventory).trans
      (election_mixed_source_ENTIRE_actual_data_inventory_fiber vertices permutation inventory).symm) observe
  refine physical.trans ((election_finite_image_ENTIRE_signed_observation
    (electionMixedAssemblyDataListing vertices permutation) (electionMixedAssemblyDataInventory vertices)
    (electionMixedSourceDataWeight vertices) observe).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [election_mixed_source_ENTIRE_actual_data_inventory_fiber]

/-- The same full observation bridge for the independently defined
remaining assembly graph stock, including every zero/negative fiber. -/
theorem election_assembly_sparse_table_ENTIRE_inventory_observation (vertices : FiniteListing V) (permutation : LabelIso V V)
    (table : FiniteWeightedTable (List Nat))
    (model : ∀ inventory,weightedTableObservation table (electionSourceInventoryObservation inventory)=
      electionMixedAssemblyStock vertices permutation inventory) (observe : (Nat → Nat) → Int) :
    weightedTableObservation table (fun key => observe key.count) =
      electionMixedInventorySum vertices permutation (fun inventory => electionMixedAssemblyStock vertices permutation inventory*observe inventory) := by
  have physical := election_sparse_table_ENTIRE_original_fiber_observation table
    (electionMixedAssemblyDataListing vertices permutation).elements (electionMixedAssemblyDataInventory vertices)
    (electionMixedAssemblyDataWeight vertices) model observe
  exact physical.trans (election_finite_image_ENTIRE_signed_observation
    (electionMixedAssemblyDataListing vertices permutation) (electionMixedAssemblyDataInventory vertices)
    (electionMixedAssemblyDataWeight vertices) observe)

/-- Whole scalar dictionary addition uses actual get(default0), then
ASSIGNMENT. Collisions and signed cancellation preserve all observations. -/
theorem election_dictionary_add_ENTIRE_observation (entries table : FiniteWeightedTable (List Nat)) (observe : List Nat → Int) :
    weightedTableObservation (entries.foldl (fun out entry => standaloneCfgDictionaryWrite
      (entry.fst,standaloneCfgDictionaryRead out entry.fst+entry.snd) out) table) observe =
      weightedTableObservation table observe+weightedTableObservation entries observe := by
  induction entries generalizing table with
  | nil => simp only [List.foldl_nil,weightedTableObservation,List.map_nil,List.sum_nil,Int.add_zero]
  | cons head tail ih =>
    rw [List.foldl_cons,ih,standalone_cfg_dictionary_assignment_as_increment,weighted_table_insert_observation]
    change weightedTableObservation table observe+head.snd*observe head.fst+weightedTableObservation tail observe =
      weightedTableObservation table observe+(head.snd*observe head.fst+weightedTableObservation tail observe)
    omega

def electionAssemblyDictionaryTerms (blocks assembly : List Nat → FiniteWeightedTable (List Nat))
    (word : List Nat) : FiniteWeightedTable (List Nat) :=
  (standaloneUnlabeledMsSubs word).flatMap (fun selected => if selected=[] then [] else
    let remainder := standaloneUnlabeledMsSub word selected
    let choice := standaloneUnlabeledMsChoice word selected
    (blocks selected).flatMap (fun left => (assembly remainder).map (fun right =>
      (sortedMassList (left.fst++right.fst),(choice : Int)*left.snd*right.snd*
        (2^unrestrictedCycleCross selected right.fst : Nat)))))

/-- Literal _election_eq_assemble_unmarked: whole subset/item loops,
sorted output key, get(default0)+choice*b*d*(1<<_ms_kappa) assignment,
then zero filtering. Empty source tuple returns exactly {():1}. -/
def electionAssemblyDictionaryRow (blocks assembly : List Nat → FiniteWeightedTable (List Nat))
    (word : List Nat) : FiniteWeightedTable (List Nat) :=
  if word=[] then [([],1)] else weightedTableRemoveZeros
    ((electionAssemblyDictionaryTerms blocks assembly word).foldl (fun out entry =>
      standaloneCfgDictionaryWrite (entry.fst,standaloneCfgDictionaryRead out entry.fst+entry.snd) out) [])

def electionAssemblyDictionaryLoopValue (blocks assembly : List Nat → FiniteWeightedTable (List Nat))
    (word : List Nat) (observe : List Nat → Int) : Int :=
  if word=[] then observe [] else
    ((standaloneUnlabeledMsSubs word).map (fun selected => if selected=[] then 0 else
      (standaloneUnlabeledMsChoice word selected : Int)*
        weightedTableObservation (blocks selected) (fun left =>
          weightedTableObservation (assembly (standaloneUnlabeledMsSub word selected)) (fun right =>
            (2^unrestrictedCycleCross selected right : Nat)*observe (sortedMassList (left++right)))))).sum

/-- BOTH literal item loops, full sorted keys and literal gcd factor,
with no coefficient-nonzero or output-support assumption. -/
theorem election_assembly_dictionary_ENTIRE_item_loops (left right : FiniteWeightedTable (List Nat))
    (selected : List Nat) (choice : Nat) (observe : List Nat → Int) :
    weightedTableObservation (left.flatMap (fun a => right.map (fun b =>
      (sortedMassList (a.fst++b.fst),(choice : Int)*a.snd*b.snd*(2^unrestrictedCycleCross selected b.fst : Nat))))) observe =
    (choice : Int)*weightedTableObservation left (fun a => weightedTableObservation right
      (fun b => (2^unrestrictedCycleCross selected b : Nat)*observe (sortedMassList (a++b)))) := by
  unfold weightedTableObservation
  rw [flat_map_weight_sum_integer,←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [List.map_map,←sum_map_mul_left_integer,←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  dsimp only [Function.comp_apply]
  ac_rfl

/-- ENTIRE actual additive sparse writer and final zero filter realize
EVERY observation of the literal full source assembly loop. -/
theorem election_assembly_dictionary_ENTIRE_whole_observation (blocks assembly : List Nat → FiniteWeightedTable (List Nat))
    (word : List Nat) (observe : List Nat → Int) :
    weightedTableObservation (electionAssemblyDictionaryRow blocks assembly word) observe =
      electionAssemblyDictionaryLoopValue blocks assembly word observe := by
  unfold electionAssemblyDictionaryRow electionAssemblyDictionaryLoopValue
  by_cases empty : word=[]
  · rw [ite_eq_left empty,ite_eq_left empty]
    change (1 : Int)*observe []+0=observe []
    rw [Int.one_mul,Int.add_zero]
  · rw [ite_eq_right empty,ite_eq_right empty,weighted_table_remove_zeros_observation,election_dictionary_add_ENTIRE_observation]
    change (0 : Int)+weightedTableObservation (electionAssemblyDictionaryTerms blocks assembly word) observe = _
    rw [Int.zero_add]
    unfold electionAssemblyDictionaryTerms weightedTableObservation
    rw [flat_map_weight_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    by_cases emptySelected : selected=[]
    · rw [ite_eq_left emptySelected,ite_eq_left emptySelected]
      rfl
    · rw [ite_eq_right emptySelected,ite_eq_right emptySelected]
      exact election_assembly_dictionary_ENTIRE_item_loops _ _ selected _ observe


theorem election_source_sparse_table_ENTIRE_numeric_inventory_observation (profile : NumericCycleProfile)
    (table : FiniteWeightedTable (List Nat))
    (model : ∀ inventory,weightedTableObservation table (electionSourceInventoryObservation inventory)=
      electionMixedSourceWordStock (unrestrictedCycleProfileWord profile) inventory) (observe : (Nat → Nat) → Int) :
    weightedTableObservation table (fun key => observe key.count) =
      electionNumericMixedInventorySum profile (fun inventory => electionNumericMixedSourceStock profile inventory*observe inventory) :=
  election_source_sparse_table_ENTIRE_inventory_observation (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) table
    (fun inventory => (model inventory).trans (election_mixed_source_word_ENTIRE_numeric_profile profile inventory)) observe

theorem election_assembly_sparse_table_ENTIRE_numeric_inventory_observation (profile : NumericCycleProfile)
    (table : FiniteWeightedTable (List Nat))
    (model : ∀ inventory,weightedTableObservation table (electionSourceInventoryObservation inventory)=
      electionMixedAssemblyWordStock (unrestrictedCycleProfileWord profile) inventory) (observe : (Nat → Nat) → Int) :
    weightedTableObservation table (fun key => observe key.count) =
      electionNumericMixedInventorySum profile (fun inventory => electionNumericMixedAssemblyStock profile inventory*observe inventory) :=
  election_assembly_sparse_table_ENTIRE_inventory_observation (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) table
    (fun inventory => (model inventory).trans (election_mixed_assembly_word_ENTIRE_numeric_profile profile inventory)) observe

noncomputable def electionAssemblyInventoryKeyKernel (selected : List Nat) (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  (2^unrestrictedCycleCross selected (electionInventoryCanonicalWord rightInventory) : Nat)*
    electionSourceInventoryObservation inventory
      (sortedMassList (electionInventoryCanonicalWord leftInventory++electionInventoryCanonicalWord rightInventory))

theorem election_table_ENTIRE_observation_congr (table : FiniteWeightedTable (List Nat)) (first second : List Nat → Int)
    (same : ∀ entry,entry ∈ table → first entry.fst=second entry.fst) :
    weightedTableObservation table first=weightedTableObservation table second :=
  congrArg List.sum (List.map_congr_left (fun entry member => congrArg (fun n : Int => entry.snd*n) (same entry member)))

/-- BOTH actual item-key observations are functions of their COMPLETE
inventories. Sorted reconstruction is proved for every actual item. -/
theorem election_assembly_dictionary_ENTIRE_literal_kernel_observation (left right : FiniteWeightedTable (List Nat))
    (leftOrdered : ∀ entry,entry ∈ left → entry.fst.Pairwise (· ≤ ·))
    (rightOrdered : ∀ entry,entry ∈ right → entry.fst.Pairwise (· ≤ ·)) (selected : List Nat) (inventory : Nat → Nat) :
    weightedTableObservation left (fun a => weightedTableObservation right
      (fun b => (2^unrestrictedCycleCross selected b : Nat)*electionSourceInventoryObservation inventory (sortedMassList (a++b)))) =
    weightedTableObservation left (fun a => weightedTableObservation right
      (fun b => electionAssemblyInventoryKeyKernel selected inventory a.count b.count)) := by
  apply election_table_ENTIRE_observation_congr
  intro a memberA
  apply election_table_ENTIRE_observation_congr
  intro b memberB
  unfold electionAssemblyInventoryKeyKernel
  rw [election_inventory_canonical_word_ENTIRE_original_sorted_key a.fst (leftOrdered a memberA),
    election_inventory_canonical_word_ENTIRE_original_sorted_key b.fst (rightOrdered b memberB)]

theorem election_signed_pair_ENTIRE_delta_factor (a b : Int) (factor : Nat) (condition : Prop) :
    a*(b*((factor : Int)*(if condition then 1 else 0))) =
      a*b*((if condition then factor else 0 : Nat) : Int) := by
  by_cases holds : condition
  · rw [ite_eq_left holds,ite_eq_left holds,Int.mul_one]
    ac_rfl
  · rw [ite_eq_right holds,ite_eq_right holds,Int.mul_zero,Int.mul_zero,Int.mul_zero]
    rw [Int.natCast_zero,Int.mul_zero]

/-- The ENTIRE literal nested source/remaining item cell equals the
TRUE original mixed source/assembly convolution. All actual sparse
coefficients, negative/zero/missing keys, sorted merge and _ms_kappa
are joined to BOTH complete physical stocks. -/
theorem election_assembly_dictionary_ENTIRE_original_numeric_item_cell (selected remainder : NumericCycleProfile)
    (left right : FiniteWeightedTable (List Nat))
    (leftModel : ∀ inventory,weightedTableObservation left (electionSourceInventoryObservation inventory)=
      electionMixedSourceWordStock (unrestrictedCycleProfileWord selected) inventory)
    (rightModel : ∀ inventory,weightedTableObservation right (electionSourceInventoryObservation inventory)=
      electionMixedAssemblyWordStock (unrestrictedCycleProfileWord remainder) inventory)
    (leftOrdered : ∀ entry,entry ∈ left → entry.fst.Pairwise (· ≤ ·))
    (rightOrdered : ∀ entry,entry ∈ right → entry.fst.Pairwise (· ≤ ·))
    (nonempty : unrestrictedCycleProfileWord selected≠[]) (inventory : Nat → Nat) :
    weightedTableObservation left (fun a => weightedTableObservation right
      (fun b => (2^unrestrictedCycleCross (unrestrictedCycleProfileWord selected) b : Nat)*
        electionSourceInventoryObservation inventory (sortedMassList (a++b)))) =
      electionMixedAssemblyWordConvolution (unrestrictedCycleProfileWord selected) (unrestrictedCycleProfileWord remainder) inventory := by
  let kernel := electionAssemblyInventoryKeyKernel (unrestrictedCycleProfileWord selected) inventory
  have literal := election_assembly_dictionary_ENTIRE_literal_kernel_observation left right leftOrdered rightOrdered
    (unrestrictedCycleProfileWord selected) inventory
  have rightRows (leftInventory : Nat → Nat) := election_assembly_sparse_table_ENTIRE_numeric_inventory_observation remainder right rightModel
    (kernel leftInventory)
  have replaced : weightedTableObservation left (fun a => weightedTableObservation right (fun b => kernel a.count b.count)) =
    weightedTableObservation left (fun a => electionNumericMixedInventorySum remainder
      (fun rightInventory => electionNumericMixedAssemblyStock remainder rightInventory*kernel a.count rightInventory)) :=
    election_table_ENTIRE_observation_congr left _ _ (fun a _ => rightRows a.fst.count)
  have counted := election_source_sparse_table_ENTIRE_numeric_inventory_observation selected left leftModel
    (fun leftInventory => electionNumericMixedInventorySum remainder
      (fun rightInventory => electionNumericMixedAssemblyStock remainder rightInventory*kernel leftInventory rightInventory))
  have lengthPositive : 0<(unrestrictedCycleProfileWord selected).length := by
    cases same : unrestrictedCycleProfileWord selected with
    | nil => exact False.elim (nonempty same)
    | cons _ _ => simp only [List.length_cons]; omega
  have bounded := unrestricted_cycle_positive_size (unrestrictedCycleProfileWord selected) (unrestricted_profile_word_positive selected)
  have filled : 0<numericCycleProfileWeight selected := by
    rw [unrestricted_profile_word_weight] at bounded
    omega
  have original := election_mixed_assembly_word_convolution_ENTIRE_original_literal_key_cell selected remainder inventory
  rw [ite_eq_left filled] at original
  refine literal.trans (replaced.trans (counted.trans (Eq.trans ?_ original.symm)))
  unfold electionNumericMixedInventorySum electionMixedInventorySum
  apply congrArg List.sum
  apply List.map_congr_left
  intro leftKey _
  dsimp only
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rightKey _
  unfold kernel electionAssemblyInventoryKeyKernel
  rw [election_inventory_canonical_word_ENTIRE_physical_key,election_inventory_canonical_word_ENTIRE_physical_key,
    election_mixed_source_word_ENTIRE_numeric_profile,election_mixed_assembly_word_ENTIRE_numeric_profile]
  unfold electionSourceInventoryObservation
  exact election_signed_pair_ENTIRE_delta_factor _ _ _ _


/-- EVERY actual positive sorted pair of recursive source words, not
merely a canonical profile representative, has the whole literal cell. -/
theorem election_assembly_dictionary_ENTIRE_original_word_item_cell (selected remainder : List Nat)
    (selectedPositive : ∀ length,length ∈ selected → 0<length) (selectedOrdered : selected.Pairwise (· ≤ ·))
    (remainderPositive : ∀ length,length ∈ remainder → 0<length) (remainderOrdered : remainder.Pairwise (· ≤ ·))
    (left right : FiniteWeightedTable (List Nat))
    (leftModel : ∀ inventory,weightedTableObservation left (electionSourceInventoryObservation inventory)=electionMixedSourceWordStock selected inventory)
    (rightModel : ∀ inventory,weightedTableObservation right (electionSourceInventoryObservation inventory)=electionMixedAssemblyWordStock remainder inventory)
    (leftOrdered : ∀ entry,entry ∈ left → entry.fst.Pairwise (· ≤ ·))
    (rightOrdered : ∀ entry,entry ∈ right → entry.fst.Pairwise (· ≤ ·)) (nonempty : selected≠[]) (inventory : Nat → Nat) :
    weightedTableObservation left (fun a => weightedTableObservation right
      (fun b => (2^unrestrictedCycleCross selected b : Nat)*electionSourceInventoryObservation inventory (sortedMassList (a++b)))) =
        electionMixedAssemblyWordConvolution selected remainder inventory := by
  let first := standaloneUnlabeledWordProfile selected selectedPositive
  let second := standaloneUnlabeledWordProfile remainder remainderPositive
  have firstWord : unrestrictedCycleProfileWord first=selected :=
    (standalone_unlabeled_word_profile_sorted selected selectedPositive).trans
      (election_sorted_words_ENTIRE_count_injective _ selected (sorted_mass_list_ordered _) selectedOrdered
        (funext ((sorted_mass_list_permutation selected).count_eq)))
  have secondWord : unrestrictedCycleProfileWord second=remainder :=
    (standalone_unlabeled_word_profile_sorted remainder remainderPositive).trans
      (election_sorted_words_ENTIRE_count_injective _ remainder (sorted_mass_list_ordered _) remainderOrdered
        (funext ((sorted_mass_list_permutation remainder).count_eq)))
  have original := election_assembly_dictionary_ENTIRE_original_numeric_item_cell first second left right
    (fun inventory => by rw [firstWord];exact leftModel inventory)
    (fun inventory => by rw [secondWord];exact rightModel inventory) leftOrdered rightOrdered
    (fun empty => nonempty (firstWord.symm.trans empty)) inventory
  rw [firstWord,secondWord] at original
  exact original

/-- Actual Counter subset choices retain positive sorted words. -/
theorem election_assembly_ENTIRE_actual_subset_alphabet (word selected : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (member : selected ∈ standaloneUnlabeledMsSubs word) :
    (∀ length,length ∈ selected → 0<length) ∧ selected.Pairwise (· ≤ ·) := by
  obtain ⟨counts,same⟩ := (standalone_unlabeled_ms_subs_support word selected).mp member
  subst selected
  exact ⟨fun length present => positive length (standalone_unlabeled_ms_selected_support word counts length present),
    sorted_mass_list_ordered _⟩

/-- EVERY actual nonempty source choice strictly reduces the recursive
remaining word mass; derived from original complete Counter supports. -/
theorem election_assembly_ENTIRE_actual_remaining_strict (word selected : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·))
    (member : selected ∈ standaloneUnlabeledMsSubs word) (nonempty : selected≠[]) :
    (standaloneUnlabeledMsSub word selected).sum<word.sum := by
  let profile := standaloneUnlabeledWordProfile word positive
  have canonical : unrestrictedCycleProfileWord profile=word :=
    (standalone_unlabeled_word_profile_sorted word positive).trans
      (election_sorted_words_ENTIRE_count_injective _ word (sorted_mass_list_ordered _) ordered
        (funext ((sorted_mass_list_permutation word).count_eq)))
  have original := standalone_unlabeled_nonempty_source_remainder_decreases profile selected
    (canonical ▸ member) nonempty
  rw [canonical,standalone_unlabeled_word_profile_mass] at original
  exact original

theorem election_dictionary_add_ENTIRE_key_property (entries table : FiniteWeightedTable (List Nat)) (property : List Nat → Prop)
    (newKeys : ∀ entry,entry ∈ entries → property entry.fst) (oldKeys : ∀ entry,entry ∈ table → property entry.fst) :
    ∀ entry,entry ∈ entries.foldl (fun out added => standaloneCfgDictionaryWrite
      (added.fst,standaloneCfgDictionaryRead out added.fst+added.snd) out) table → property entry.fst := by
  induction entries generalizing table with
  | nil => exact oldKeys
  | cons head tail ih =>
    have next : ∀ entry,entry ∈ standaloneCfgDictionaryWrite
        (head.fst,standaloneCfgDictionaryRead table head.fst+head.snd) table → property entry.fst := by
      rw [standalone_cfg_dictionary_assignment_as_increment]
      exact weighted_table_insert_preserves_key_property head table property (newKeys head List.mem_cons_self) oldKeys
    exact ih _ (fun entry member => newKeys entry (List.mem_cons_of_mem head member)) next

/-- Every literal assembly output key is globally sorted, independently
of all child coefficients, missing entries or collisions. -/
theorem election_assembly_dictionary_ENTIRE_key_order (blocks assembly : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) :
    ∀ entry,entry ∈ electionAssemblyDictionaryRow blocks assembly word → entry.fst.Pairwise (· ≤ ·) := by
  have terms : ∀ entry,entry ∈ electionAssemblyDictionaryTerms blocks assembly word → entry.fst.Pairwise (· ≤ ·) := by
    intro entry member
    obtain ⟨selected,_,inside⟩ := List.mem_flatMap.mp member
    by_cases empty : selected=[]
    · rw [ite_eq_left empty] at inside
      cases inside
    · rw [ite_eq_right empty] at inside
      obtain ⟨left,_,remaining⟩ := List.mem_flatMap.mp inside
      obtain ⟨right,_,same⟩ := List.mem_map.mp remaining
      subst entry
      exact sorted_mass_list_ordered _
  unfold electionAssemblyDictionaryRow
  by_cases empty : word=[]
  · rw [ite_eq_left empty]
    intro entry member
    have same : entry=([],1) := List.mem_singleton.mp member
    rw [same]
    exact List.Pairwise.nil
  · rw [ite_eq_right empty]
    exact weighted_table_remove_zeros_preserves_key_property _ _
      (election_dictionary_add_ENTIRE_key_property _ [] _ terms (fun _ member => False.elim (List.not_mem_nil member)))

/-- The ACTUAL recursive assembly dictionary. All well-founded guards
are later proved to pass on EVERY literal positive-domain call. -/
noncomputable def electionAssemblyDictionaryEvaluate (word : List Nat) : FiniteWeightedTable (List Nat) :=
  electionAssemblyDictionaryRow electionMixedSourceDictionaryEvaluate
    (fun child => if _smaller : child.sum<word.sum then electionAssemblyDictionaryEvaluate child else []) word
termination_by word.sum

theorem election_assembly_dictionary_evaluate_ENTIRE_key_order (word : List Nat) :
    ∀ entry,entry ∈ electionAssemblyDictionaryEvaluate word → entry.fst.Pairwise (· ≤ ·) := by
  rw [electionAssemblyDictionaryEvaluate]
  exact election_assembly_dictionary_ENTIRE_key_order _ _ word

/-- EVERY original coefficient of the full literal sparse assembly body
agrees with the WHOLE graph-derived stock once its strictly smaller
actual child coefficients do. Source-block calls use the proved complete
source evaluator; no full-stock oracle or assumed grammar is supplied. -/
theorem election_assembly_dictionary_ENTIRE_original_body_count
    (assembly : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·))
    (children : ∀ child,child.sum<word.sum → (∀ length,length ∈ child → 0<length) → child.Pairwise (· ≤ ·) →
      ∀ inventory,weightedTableObservation (assembly child) (electionSourceInventoryObservation inventory)=electionMixedAssemblyWordStock child inventory)
    (childOrdered : ∀ child,∀ entry,entry ∈ assembly child → entry.fst.Pairwise (· ≤ ·)) (inventory : Nat → Nat) :
    weightedTableObservation (electionAssemblyDictionaryRow electionMixedSourceDictionaryEvaluate assembly word)
      (electionSourceInventoryObservation inventory)=electionMixedAssemblyWordStock word inventory := by
  rw [election_assembly_dictionary_ENTIRE_whole_observation]
  unfold electionAssemblyDictionaryLoopValue
  by_cases empty : word=[]
  · subst word
    rw [ite_eq_left rfl,election_mixed_assembly_word_stock_ENTIRE_empty_dictionary]
    rfl
  · rw [ite_eq_right empty,election_mixed_assembly_stock_ENTIRE_all_positive_sorted_word_recursion word positive ordered empty inventory]
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected member
    by_cases noSource : selected=[]
    · rw [ite_eq_left noSource,noSource,election_mixed_assembly_word_convolution_ENTIRE_empty_selected,Int.mul_zero]
    · rw [ite_eq_right noSource]
      have alphabet := election_assembly_ENTIRE_actual_subset_alphabet word selected positive member
      let remaining := standaloneUnlabeledMsSub word selected
      have remainingPositive := standalone_unlabeled_ms_sub_positive word selected positive
      have remainingOrdered : remaining.Pairwise (· ≤ ·) := sorted_mass_list_ordered _
      have childModel := children remaining (election_assembly_ENTIRE_actual_remaining_strict word selected positive ordered member noSource)
        remainingPositive remainingOrdered
      apply congrArg (fun n : Int => (standaloneUnlabeledMsChoice word selected : Int)*n)
      exact election_assembly_dictionary_ENTIRE_original_word_item_cell selected remaining alphabet.1 alphabet.2
        remainingPositive remainingOrdered (electionMixedSourceDictionaryEvaluate selected) (assembly remaining)
        (election_mixed_source_dictionary_evaluate_ENTIRE_original_stock selected alphabet.1 alphabet.2) childModel
        (fun entry present => (election_mixed_source_dictionary_evaluate_ENTIRE_key_alphabet selected entry present).2)
        (childOrdered remaining) noSource inventory

/-- ENTIRE unfuelled literal sparse assembly evaluator counts the TRUE
original mixed graph stock for EVERY positive sorted source tuple and
EVERY complete inventory. ALL actual recursive coefficient and sorted-key
premises are discharged by strict mass descent and the literal writer. -/
theorem election_assembly_dictionary_evaluate_ENTIRE_original_stock (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·)) (inventory : Nat → Nat) :
    weightedTableObservation (electionAssemblyDictionaryEvaluate word) (electionSourceInventoryObservation inventory)=
      electionMixedAssemblyWordStock word inventory := by
  rw [electionAssemblyDictionaryEvaluate]
  apply election_assembly_dictionary_ENTIRE_original_body_count _ word positive ordered
  · intro child smaller childPositive childOrdered key
    rw [dite_eq_left smaller]
    exact election_assembly_dictionary_evaluate_ENTIRE_original_stock child childPositive childOrdered key
  · intro child entry member
    by_cases smaller : child.sum<word.sum
    · rw [dite_eq_left smaller] at member
      exact election_assembly_dictionary_evaluate_ENTIRE_key_order child entry member
    · rw [dite_eq_right smaller] at member
      cases member
termination_by word.sum


theorem election_list_ENTIRE_flat_map_congr {A : Type u} {B : Type w} (labels : List A) (first second : A → List B)
    (same : ∀ a,a ∈ labels → first a=second a) : labels.flatMap first=labels.flatMap second := by
  induction labels with
  | nil => rfl
  | cons a tail ih =>
    rw [List.flatMap_cons,List.flatMap_cons,same a List.mem_cons_self,
      ih (fun b member => same b (List.mem_cons_of_mem a member))]

/-- On EVERY original positive sorted input, all actual recursive call
checks pass, so the unfuelled evaluator executes the literal UNGUARDED
complete assembly body. No source branch or recursive fuel is inserted. -/
theorem election_assembly_dictionary_evaluate_ENTIRE_literal_body (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·)) :
    electionAssemblyDictionaryEvaluate word =
      electionAssemblyDictionaryRow electionMixedSourceDictionaryEvaluate electionAssemblyDictionaryEvaluate word := by
  rw [electionAssemblyDictionaryEvaluate]
  have terms : electionAssemblyDictionaryTerms electionMixedSourceDictionaryEvaluate
      (fun child => if _smaller : child.sum<word.sum then electionAssemblyDictionaryEvaluate child else []) word =
    electionAssemblyDictionaryTerms electionMixedSourceDictionaryEvaluate electionAssemblyDictionaryEvaluate word := by
    unfold electionAssemblyDictionaryTerms
    apply election_list_ENTIRE_flat_map_congr
    intro selected member
    by_cases empty : selected=[]
    · rw [ite_eq_left empty,ite_eq_left empty]
    · rw [ite_eq_right empty,ite_eq_right empty]
      dsimp only
      rw [dite_eq_left (election_assembly_ENTIRE_actual_remaining_strict word selected positive ordered member empty)]
  unfold electionAssemblyDictionaryRow
  rw [terms]

theorem election_dictionary_add_ENTIRE_unique (entries table : FiniteWeightedTable (List Nat))
    (unique : (table.map Prod.fst).Nodup) :
    ((entries.foldl (fun out entry => standaloneCfgDictionaryWrite
      (entry.fst,standaloneCfgDictionaryRead out entry.fst+entry.snd) out) table).map Prod.fst).Nodup := by
  induction entries generalizing table with
  | nil => exact unique
  | cons head tail ih =>
    rw [List.foldl_cons]
    exact ih _ (standalone_cfg_dictionary_write_unique _ table unique)

theorem election_assembly_dictionary_ENTIRE_unique_keys (blocks assembly : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) :
    ((electionAssemblyDictionaryRow blocks assembly word).map Prod.fst).Nodup := by
  unfold electionAssemblyDictionaryRow
  by_cases empty : word=[]
  · rw [ite_eq_left empty]
    simp only [List.map_cons,List.map_nil,List.nodup_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_self]
  · rw [ite_eq_right empty]
    exact election_source_dictionary_ENTIRE_remove_zeros_unique _ (election_dictionary_add_ENTIRE_unique _ [] List.nodup_nil)

theorem election_assembly_dictionary_evaluate_ENTIRE_unique_keys (word : List Nat) :
    ((electionAssemblyDictionaryEvaluate word).map Prod.fst).Nodup := by
  rw [electionAssemblyDictionaryEvaluate]
  exact election_assembly_dictionary_ENTIRE_unique_keys _ _ word

/-- Actual sparse getters, with complete original sorted-key/inventory
identification. Missing keys return exactly zero in the original stock. -/
theorem election_assembly_dictionary_evaluate_ENTIRE_actual_getter (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·))
    (key : List Nat) (keyOrdered : key.Pairwise (· ≤ ·)) :
    standaloneCfgDictionaryRead (electionAssemblyDictionaryEvaluate word) key=electionMixedAssemblyWordStock word key.count := by
  rw [standalone_cfg_dictionary_read_whole_lookup _ (election_assembly_dictionary_evaluate_ENTIRE_unique_keys word)]
  refine Eq.trans ?_ (election_assembly_dictionary_evaluate_ENTIRE_original_stock word positive ordered key.count)
  unfold weightedTableLookup weightedTableObservation electionSourceInventoryObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry member
  dsimp only
  have entryOrdered := election_assembly_dictionary_evaluate_ENTIRE_key_order word entry member
  by_cases same : entry.fst=key
  · rw [ite_eq_left same,ite_eq_left (congrArg (fun tuple : List Nat => tuple.count) same)]
  · have different : entry.fst.count≠key.count := fun equal => same
      (election_sorted_words_ENTIRE_count_injective entry.fst key entryOrdered keyOrdered equal)
    rw [ite_eq_right same,ite_eq_right different]

theorem election_dictionary_ENTIRE_filtered_nonzero (table : FiniteWeightedTable (List Nat)) :
    ∀ entry,entry ∈ weightedTableRemoveZeros table → entry.snd≠0 := by
  induction table with
  | nil => intro entry member;cases member
  | cons head tail ih =>
    intro entry member
    by_cases zero : head.snd=0
    · rw [weightedTableRemoveZeros,ite_eq_left zero] at member
      exact ih entry member
    · rw [weightedTableRemoveZeros,ite_eq_right zero] at member
      rcases List.mem_cons.mp member with same | remaining
      · exact same ▸ zero
      · exact ih entry remaining

theorem election_assembly_dictionary_evaluate_ENTIRE_nonzero_entries (word : List Nat) :
    ∀ entry,entry ∈ electionAssemblyDictionaryEvaluate word → entry.snd≠0 := by
  rw [electionAssemblyDictionaryEvaluate]
  unfold electionAssemblyDictionaryRow
  by_cases empty : word=[]
  · rw [ite_eq_left empty]
    intro entry member
    have same : entry=([],1) := List.mem_singleton.mp member
    rw [same]
    decide
  · rw [ite_eq_right empty]
    exact election_dictionary_ENTIRE_filtered_nonzero _

/-- The literal _election_eq_fixed sum of ALL assembly dictionary values. -/
noncomputable def electionFixedDictionaryEvaluate (word : List Nat) : Int :=
  ((electionAssemblyDictionaryEvaluate word).map Prod.snd).sum

/-- WHOLE actual fixed every-election graph count, through the literal
source/assembly sparse evaluators and actual sum-of-values fixed getter,
for ANY original vertex action with the given complete numeric profile.
The separate source V_all cycle-index implementation/cache is still open. -/
theorem election_fixed_dictionary_evaluate_ENTIRE_original_graph_count {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    electionFixedDictionaryEvaluate (unrestrictedCycleProfileWord profile) =
      (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) := by
  have model (inventory : Nat → Nat) :
      weightedTableObservation (electionAssemblyDictionaryEvaluate (unrestrictedCycleProfileWord profile))
        (electionSourceInventoryObservation inventory)=electionMixedAssemblyStock vertices permutation inventory :=
    (election_assembly_dictionary_evaluate_ENTIRE_original_stock _ (unrestricted_profile_word_positive profile)
      (ggf_profile_word_ordered profile) inventory).trans
      ((election_mixed_assembly_word_ENTIRE_numeric_profile profile inventory).trans
        (election_mixed_assembly_stock_ENTIRE_numeric_profile_model vertices permutation profile same inventory).symm)
  have observed := election_assembly_sparse_table_ENTIRE_inventory_observation vertices permutation
    (electionAssemblyDictionaryEvaluate (unrestrictedCycleProfileWord profile)) model (fun _ => 1)
  have reduced : weightedTableObservation (electionAssemblyDictionaryEvaluate (unrestrictedCycleProfileWord profile)) (fun _ => 1)=
      electionFixedDictionaryEvaluate (unrestrictedCycleProfileWord profile) := by
    unfold weightedTableObservation electionFixedDictionaryEvaluate
    simp only [Int.mul_one]
  have sumStock : electionMixedInventorySum vertices permutation (fun inventory => electionMixedAssemblyStock vertices permutation inventory*1)=
      (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) := by
    simp only [Int.mul_one]
    exact (election_mixed_assembly_ENTIRE_original_fixed_graph_inventory_sum vertices permutation).symm
  exact reduced.symm.trans (observed.trans sumStock)


/-- Positive original child key alphabets are preserved by every
literal concatenation/sort/addition/filter operation. -/
theorem election_assembly_dictionary_ENTIRE_key_alphabet (blocks assembly : List Nat → FiniteWeightedTable (List Nat))
    (word : List Nat)
    (blockKeys : ∀ child entry,entry ∈ blocks child → ∀ length,length ∈ entry.fst → 0<length)
    (remainingKeys : ∀ child entry,entry ∈ assembly child → ∀ length,length ∈ entry.fst → 0<length) :
    ∀ entry,entry ∈ electionAssemblyDictionaryRow blocks assembly word →
      (∀ length,length ∈ entry.fst → 0<length) ∧ entry.fst.Pairwise (· ≤ ·) := by
  have terms : ∀ entry,entry ∈ electionAssemblyDictionaryTerms blocks assembly word → ∀ length,length ∈ entry.fst → 0<length := by
    intro entry member
    obtain ⟨selected,_,inside⟩ := List.mem_flatMap.mp member
    by_cases empty : selected=[]
    · rw [ite_eq_left empty] at inside
      cases inside
    · rw [ite_eq_right empty] at inside
      obtain ⟨left,leftMember,remaining⟩ := List.mem_flatMap.mp inside
      obtain ⟨right,rightMember,same⟩ := List.mem_map.mp remaining
      subst entry
      intro length present
      have original := (sorted_mass_list_permutation (left.fst++right.fst)).mem_iff.mp present
      rcases List.mem_append.mp original with leftPresent | rightPresent
      · exact blockKeys selected left leftMember length leftPresent
      · exact remainingKeys (standaloneUnlabeledMsSub word selected) right rightMember length rightPresent
  have positive : ∀ entry,entry ∈ electionAssemblyDictionaryRow blocks assembly word → ∀ length,length ∈ entry.fst → 0<length := by
    unfold electionAssemblyDictionaryRow
    by_cases empty : word=[]
    · rw [ite_eq_left empty]
      intro entry member
      have same : entry=([],1) := List.mem_singleton.mp member
      rw [same]
      intro length impossible
      cases impossible
    · rw [ite_eq_right empty]
      exact weighted_table_remove_zeros_preserves_key_property _ (fun key : List Nat => ∀ length,length ∈ key → 0<length)
        (election_dictionary_add_ENTIRE_key_property (electionAssemblyDictionaryTerms blocks assembly word) []
          (fun key : List Nat => ∀ length,length ∈ key → 0<length) terms (fun _ member => False.elim (List.not_mem_nil member)))
  exact fun entry member => ⟨positive entry member,election_assembly_dictionary_ENTIRE_key_order blocks assembly word entry member⟩

/-- The ACTUAL unfuelled evaluator has the full positive sorted key
alphabet on every input. All recursive alphabet premises are discharged. -/
theorem election_assembly_dictionary_evaluate_ENTIRE_key_alphabet (word : List Nat) :
    ∀ entry,entry ∈ electionAssemblyDictionaryEvaluate word →
      (∀ length,length ∈ entry.fst → 0<length) ∧ entry.fst.Pairwise (· ≤ ·) := by
  rw [electionAssemblyDictionaryEvaluate]
  apply election_assembly_dictionary_ENTIRE_key_alphabet
  · intro child entry member
    exact (election_mixed_source_dictionary_evaluate_ENTIRE_key_alphabet child entry member).1
  · intro child entry member
    by_cases smaller : child.sum<word.sum
    · rw [dite_eq_left smaller] at member
      exact (election_assembly_dictionary_evaluate_ENTIRE_key_alphabet child entry member).1
    · rw [dite_eq_right smaller] at member
      cases member
termination_by word.sum

end ReducibleFlow.Formal


-- FR742: ENTIRE original fixed-root derived graph maps/literal Counter centralizer/extraction/ALL-order fixed-point Burnside contribution. Flat-SESE cycle-index producer and derangement block construction remain OPEN.
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u
variable {V W : Type u}
open Classical

/-- The ORIGINAL vertex-rooted all-valid graph population. The root is
an actual fixed distinguished label, excluded from the nonroot action;
no edge or reducibility predicate is deleted or replaced. -/
noncomputable def electionRootedAllValidFixedNumber (vertices : FiniteListing V) (permutation : LabelIso V V) : Nat :=
  actualAllValidStrongFixedNumber (optionListing vertices) (protectedOptionLabels permutation)

/-- BOTH whole original all-valid graph maps split a fixed vertex into
the actual distinguished root and its complete nonroot permutation. -/
noncomputable def electionAllValidFixedRootSplitLabels (vertices : FiniteListing V) (permutation : LabelIso V V)
    (root : V) (fixed : permutation.forward root=root) :
    LabelIso (AllValidStrongInvariantAtom permutation)
      (AllValidStrongInvariantAtom (protectedOptionLabels (fixedRootComplementPermutation permutation root fixed))) :=
  allValidStrongInvariantTransportLabels vertices (optionListing (subtypeListing vertices (fun v => v≠root)))
    (splitRootLabels root) permutation (protectedOptionLabels (fixedRootComplementPermutation permutation root fixed))
    (split_fixed_root_permutation_commutes permutation root fixed)

theorem election_all_valid_ENTIRE_fixed_root_derived_graph_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (root : V) (fixed : permutation.forward root=root) :
    actualAllValidStrongFixedNumber vertices permutation =
      electionRootedAllValidFixedNumber (subtypeListing vertices (fun v => v≠root))
        (fixedRootComplementPermutation permutation root fixed) :=
  actual_all_valid_strong_fixed_number_ENTIRE_relabel vertices (optionListing (subtypeListing vertices (fun v => v≠root)))
    (splitRootLabels root) permutation (protectedOptionLabels (fixedRootComplementPermutation permutation root fixed))
    (split_fixed_root_permutation_commutes permutation root fixed)

/-- Original root/ALL graph edges and all nonroot labels survive
physical conjugacy in BOTH directions. -/
theorem election_rooted_all_valid_ENTIRE_original_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) :
    electionRootedAllValidFixedNumber source first=electionRootedAllValidFixedNumber target second := by
  apply actual_all_valid_strong_fixed_number_ENTIRE_relabel (optionListing source) (optionListing target)
    (protectedOptionLabels labels) (protectedOptionLabels first) (protectedOptionLabels second)
  intro vertex
  cases vertex with
  | none => rfl
  | some v => exact congrArg some (commutes v)

noncomputable def electionNumericRootedAllValidFixedNumber (profile : NumericCycleProfile) : Nat :=
  electionRootedAllValidFixedNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)

theorem election_rooted_all_valid_ENTIRE_numeric_profile_model {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    electionRootedAllValidFixedNumber vertices permutation=electionNumericRootedAllValidFixedNumber profile :=
  election_rooted_all_valid_ENTIRE_original_relabel vertices (numericCycleProfileVertexListing profile)
    (numericCycleProfileSourceLabels vertices permutation profile same) permutation (numericCycleProfilePermutation profile)
    (numeric_cycle_profile_source_labels_commutes vertices permutation profile same)

theorem election_numeric_rooted_all_valid_ENTIRE_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity=second.multiplicity) :
    electionNumericRootedAllValidFixedNumber first=electionNumericRootedAllValidFixedNumber second :=
  election_rooted_all_valid_ENTIRE_numeric_profile_model (numericCycleProfileVertexListing first)
    (numericCycleProfilePermutation first) second ((numeric_cycle_profile_permutation_inventory first).trans same)

/-- ANY original action with an actual fixed vertex has exactly the
rooted derived count on the complete one-unit-deleted cycle inventory. -/
theorem election_all_valid_ENTIRE_original_fixed_vertex_numeric_derived {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) (root : V) (fixed : permutation.forward root=root) :
    actualAllValidStrongFixedNumber vertices permutation=electionNumericRootedAllValidFixedNumber (numericCycleProfileRemoveUnit profile) :=
  (election_all_valid_ENTIRE_fixed_root_derived_graph_count vertices permutation root fixed).trans
    (election_rooted_all_valid_ENTIRE_numeric_profile_model _ _ (numericCycleProfileRemoveUnit profile)
      (numeric_unit_cycle_removal_complement_profile vertices permutation profile same root fixed))

/-- Choosing one fixed vertex introduces NO fixed-point multiplicity:
the original unpointed graph count is the derived rooted class count. -/
theorem election_numeric_all_valid_ENTIRE_unit_removed_derived_count (profile : NumericCycleProfile)
    (present : 0<profile.multiplicity 1) :
    electionNumericAllValidStrongCount profile=electionNumericRootedAllValidFixedNumber (numericCycleProfileRemoveUnit profile) := by
  obtain ⟨root,fixed⟩ := numeric_unit_cycle_fixed_vertex profile present
  exact election_all_valid_ENTIRE_original_fixed_vertex_numeric_derived _ _ profile
    (numeric_cycle_profile_permutation_inventory profile) root fixed

/-- Actual cycle centralizers are nonempty, including the empty nonroot
domain. This justifies exact normalization without a denominator premise. -/
theorem election_numeric_centralizer_ENTIRE_positive (profile : NumericCycleProfile) :
    0<numericCycleCentralizerFactor profile := by
  have positive := finite_listing_positive (numericCycleCentralizerListing profile) ⟨LabelIso.identity _,fun _ => rfl⟩
  rw [numeric_cycle_centralizer_count] at positive
  exact positive

/-- The normalized coefficient of the ACTUAL original rooted all-valid
class. Identification with the literal flat/SESE cycle-index algorithm
and its species equations is a separate, still-open obligation. -/
noncomputable def electionOriginalRootedCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionNumericRootedAllValidFixedNumber profile : Int) (numericCycleCentralizerFactor profile)

theorem election_normalized_integer_ENTIRE_centralizer_cancel (value : Int) (denominator : Nat) (nonzero : denominator≠0) :
    mkRat value denominator*(denominator : Rat)=(value : Rat) := by
  have cast : (denominator : Rat)=mkRat (denominator : Int) 1 := (mk_rat_integer (denominator : Int)).symm
  rw [cast,Rat.mkRat_mul_mkRat,Nat.mul_one]
  have cancel := Rat.mkRat_mul_right (n := value) (d := 1) nonzero
  simpa only [Nat.one_mul,mk_rat_integer] using cancel

/-- The literal multiply-by-z extraction of the TRUE rooted coefficient
recovers the ENTIRE original fixed all-valid graph count. -/
theorem election_all_valid_ENTIRE_fixed_vertex_normalized_extraction {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) (root : V) (fixed : permutation.forward root=root) :
    electionOriginalRootedCycleCoefficient (numericCycleProfileRemoveUnit profile)*
      (numericCycleCentralizerFactor (numericCycleProfileRemoveUnit profile) : Rat) =
        (actualAllValidStrongFixedNumber vertices permutation : Rat) := by
  unfold electionOriginalRootedCycleCoefficient
  rw [election_normalized_integer_ENTIRE_centralizer_cancel _ _
    (Nat.ne_of_gt (election_numeric_centralizer_ENTIRE_positive (numericCycleProfileRemoveUnit profile)))]
  rw [election_all_valid_ENTIRE_original_fixed_vertex_numeric_derived vertices permutation profile same root fixed]
  simp only [Rat.intCast_natCast]


/-- Literal Counter-key centralizer used by _election_eq_z, including
EVERY repeated cycle occurrence and its independent factorial factor. -/
def electionSourceCycleCentralizer (word : List Nat) : Nat :=
  ((uniqueTermKeys word).map (fun length => length^(word.count length)*Factorial (word.count length))).prod

/-- Completing a Counter product adds only proved unit factors. -/
theorem election_counter_ENTIRE_supported_product (word keys : List Nat) (unique : keys.Nodup)
    (supported : ∀ length,length ∈ word → length ∈ keys) (factor : Nat → Nat)
    (absent : ∀ length,word.count length=0 → factor length=1) :
    ((uniqueTermKeys word).map factor).prod=(keys.map factor).prod := by
  let selected := keys.filter (fun length => decide (word.count length≠0))
  have selectedUnique := List.Pairwise.filter (fun length => decide (word.count length≠0)) unique
  have permutation : (uniqueTermKeys word).Perm selected := by
    apply (List.perm_ext_iff_of_nodup (unique_term_keys_nodup word) selectedUnique).mpr
    intro length
    rw [mem_unique_term_keys]
    constructor
    · intro present
      exact List.mem_filter.mpr ⟨supported length present,decide_eq_true_iff.mpr (Nat.ne_of_gt (List.count_pos_iff.mpr present))⟩
    · intro present
      exact List.count_pos_iff.mp (Nat.pos_of_ne_zero (decide_eq_true_iff.mp (List.mem_filter.mp present).2))
  have completed (labels : List Nat) :
      ((labels.filter (fun length => decide (word.count length≠0))).map factor).prod=(labels.map factor).prod := by
    induction labels with
    | nil => rfl
    | cons length labels ih =>
      by_cases zero : word.count length=0
      · simp only [List.filter_cons,zero,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,
          List.map_cons,List.prod_cons,absent length zero,Nat.one_mul,ih]
      · simp only [List.filter_cons,zero,ne_eq,not_false_eq_true,decide_true,ite_true,List.map_cons,List.prod_cons,ih]
  exact (permutation_product_nat (permutation.map factor)).trans (completed _)

theorem election_numeric_centralizer_ENTIRE_compound_product (profile : NumericCycleProfile) :
    numericCycleCentralizerFactor profile =
      ((List.finRange (profile.bound+1)).map (fun length =>
        length.val^(profile.multiplicity length.val)*Factorial (profile.multiplicity length.val))).prod := by
  have split (labels : List (Fin (profile.bound+1))) :
      (labels.map (fun length => length.val^(profile.multiplicity length.val)*Factorial (profile.multiplicity length.val))).prod =
      (labels.map (fun length => Factorial (profile.multiplicity length.val))).prod *
        (labels.map (fun length => length.val^(profile.multiplicity length.val))).prod := by
    induction labels with
    | nil => rfl
    | cons length labels ih =>
      simp only [List.map_cons,List.prod_cons,ih]
      ac_rfl
  exact (split _).symm

/-- Literal _election_eq_z is the cardinality of the ACTUAL cycle
centralizer for every complete positive numeric source word. -/
theorem election_source_cycle_centralizer_ENTIRE_numeric_profile (profile : NumericCycleProfile) :
    electionSourceCycleCentralizer (unrestrictedCycleProfileWord profile)=numericCycleCentralizerFactor profile := by
  let keys := (List.finRange (profile.bound+1)).map Fin.val
  have unique : keys.Nodup := nodup_map_on (finListing _).nodup (fun _ _ _ _ same => Fin.ext same)
  have supported : ∀ length,length ∈ unrestrictedCycleProfileWord profile → length ∈ keys := by
    intro length member
    have present := List.count_pos_iff.mpr member
    rw [unrestricted_profile_word_multiplicity] at present
    have bound : length≤profile.bound := by
      by_cases within : length≤profile.bound
      · exact within
      · have zero := profile.outside length (by omega)
        omega
    exact List.mem_map.mpr ⟨⟨length,Nat.lt_succ_of_le bound⟩,(finListing _).complete _,rfl⟩
  have completed := election_counter_ENTIRE_supported_product (unrestrictedCycleProfileWord profile) keys unique supported
    (fun length => length^((unrestrictedCycleProfileWord profile).count length)*Factorial ((unrestrictedCycleProfileWord profile).count length))
    (fun length zero => by rw [zero,Nat.pow_zero,Factorial,Nat.one_mul])
  unfold electionSourceCycleCentralizer
  rw [completed,election_numeric_centralizer_ENTIRE_compound_product]
  simp only [keys,List.map_map,Function.comp_def,unrestricted_profile_word_multiplicity]

/-- One changed Counter factor, with no dropped repeated occurrences. -/
theorem election_product_ENTIRE_one_factor_ratio {A : Type u} [DecidableEq A]
    (labels : List A) (unique : labels.Nodup) (anchor : A) (member : anchor ∈ labels)
    (first second : A → Nat) (scale : Nat) (here : first anchor=scale*second anchor)
    (elsewhere : ∀ a,a≠anchor → first a=second a) :
    (labels.map first).prod=scale*(labels.map second).prod := by
  induction labels with
  | nil => cases member
  | cons a tail ih =>
    obtain ⟨fresh,tailUnique⟩ := List.nodup_cons.mp unique
    by_cases same : a=anchor
    · subst a
      have rest : tail.map first=tail.map second := List.map_congr_left (fun b present =>
        elsewhere b (fun equal => fresh (equal ▸ present)))
      simp only [List.map_cons,List.prod_cons,here,rest]
      ac_rfl
    · have tailMember := (List.mem_cons.mp member).resolve_left (Ne.symm same)
      rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,elsewhere a same,ih tailUnique tailMember]
      ac_rfl

/-- EXACT z_lambda=m_1(lambda)*z_mu after deleting ONE actual unit
cycle, derived from all independent cycle factors. -/
theorem election_numeric_centralizer_ENTIRE_remove_one_unit (profile : NumericCycleProfile) (present : 0<profile.multiplicity 1) :
    numericCycleCentralizerFactor profile=profile.multiplicity 1*numericCycleCentralizerFactor (numericCycleProfileRemoveUnit profile) := by
  have bound : 1≤profile.bound := by
    by_cases within : 1≤profile.bound
    · exact within
    · have zero := profile.outside 1 (by omega)
      omega
  let anchor : Fin (profile.bound+1) := ⟨1,Nat.lt_succ_of_le bound⟩
  rw [election_numeric_centralizer_ENTIRE_compound_product,election_numeric_centralizer_ENTIRE_compound_product]
  apply election_product_ENTIRE_one_factor_ratio (List.finRange (profile.bound+1)) (finListing _).nodup anchor
    ((finListing _).complete anchor) _ _ (profile.multiplicity 1)
  · change 1^(profile.multiplicity 1)*Factorial (profile.multiplicity 1) =
      profile.multiplicity 1*(1^((numericCycleProfileRemoveUnit profile).multiplicity 1)*Factorial ((numericCycleProfileRemoveUnit profile).multiplicity 1))
    have count : profile.multiplicity 1=(profile.multiplicity 1-1)+1 := by omega
    simp only [numericCycleProfileRemoveUnit,removeOrbitInventory,ite_true,Nat.one_pow,Nat.one_mul]
    conv => lhs;rw [count,Factorial]
    congr 1
    omega
  · intro index different
    have notUnit : 1≠index.val := fun same => different (Fin.ext same.symm)
    simp only [numericCycleProfileRemoveUnit,removeOrbitInventory,ite_eq_right notUnit]

theorem election_original_rooted_coefficient_ENTIRE_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity=second.multiplicity) :
    electionOriginalRootedCycleCoefficient first=electionOriginalRootedCycleCoefficient second := by
  unfold electionOriginalRootedCycleCoefficient
  rw [election_numeric_rooted_all_valid_ENTIRE_profile_invariant first second same,
    numeric_centralizer_factor_profile_invariant first second same]

noncomputable def electionOriginalRootedWordCoefficient (word : List Nat) : Rat :=
  if positive : ∀ length,length ∈ word → 0<length then
    electionOriginalRootedCycleCoefficient (standaloneUnlabeledWordProfile word positive) else 0

theorem election_original_rooted_word_coefficient_ENTIRE_numeric_profile (profile : NumericCycleProfile) :
    electionOriginalRootedWordCoefficient (unrestrictedCycleProfileWord profile)=electionOriginalRootedCycleCoefficient profile := by
  unfold electionOriginalRootedWordCoefficient
  rw [dite_eq_left (unrestricted_profile_word_positive profile)]
  exact election_original_rooted_coefficient_ENTIRE_profile_invariant _ profile (funext (unrestricted_profile_word_multiplicity profile))

/-- Literal fixed-vertex branch normalization using the ACTUAL rooted
cycle-index coefficient. The flat/SESE producer implementation of that
coefficient remains a separate obligation, never an assumed premise. -/
noncomputable def electionOriginalFixedVertexSourceFraction (word : List Nat) : Rat :=
  let remaining := standaloneUnlabeledMsSub word [1]
  electionOriginalRootedWordCoefficient remaining*(electionSourceCycleCentralizer remaining : Rat)

/-- EVERY positive sorted tuple with a fixed vertex has its ENTIRE
original V_all count under the literal remove-unit/coefficient/z branch. -/
theorem election_original_fixed_vertex_source_ENTIRE_all_positive_sorted_words (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·)) (unit : 1 ∈ word) :
    electionOriginalFixedVertexSourceFraction word=(electionAllValidSourceWordCount word : Rat) := by
  let profile := standaloneUnlabeledWordProfile word positive
  have canonical : unrestrictedCycleProfileWord profile=word :=
    (standalone_unlabeled_word_profile_sorted word positive).trans
      (election_sorted_words_ENTIRE_count_injective _ word (sorted_mass_list_ordered _) ordered
        (funext ((sorted_mass_list_permutation word).count_eq)))
  have present : 0<profile.multiplicity 1 := List.count_pos_iff.mpr unit
  obtain ⟨root,fixed⟩ := numeric_unit_cycle_fixed_vertex profile present
  have extraction := election_all_valid_ENTIRE_fixed_vertex_normalized_extraction
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) profile
    (numeric_cycle_profile_permutation_inventory profile) root fixed
  unfold electionOriginalFixedVertexSourceFraction
  rw [←canonical,standalone_unlabeled_remove_unit_native_word]
  dsimp only
  rw [election_original_rooted_word_coefficient_ENTIRE_numeric_profile,election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_all_valid_source_word_ENTIRE_numeric_profile]
  exact extraction

/-- The actual Fraction denominator assertion and exact integer getter
hold for EVERY original fixed-vertex source tuple. -/
theorem election_original_fixed_vertex_source_ENTIRE_integral_numerator (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·)) (unit : 1 ∈ word) :
    (electionOriginalFixedVertexSourceFraction word).den=1 ∧
      (electionOriginalFixedVertexSourceFraction word).num=(electionAllValidSourceWordCount word : Int) := by
  rw [election_original_fixed_vertex_source_ENTIRE_all_positive_sorted_words word positive ordered unit,←Rat.intCast_natCast,
    Rat.den_intCast,Rat.num_intCast]
  exact ⟨rfl,rfl⟩

noncomputable def electionOriginalUnrootedCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionNumericAllValidStrongCount profile : Int) (numericCycleCentralizerFactor profile)

/-- EVERY fixed-point cycle type has EXACT normalized Burnside term
D_mu/(m_1(mu)+1), for the TRUE original rooted graph coefficient. -/
theorem election_original_fixed_point_ENTIRE_cycle_index_contribution (profile : NumericCycleProfile) (present : 0<profile.multiplicity 1) :
    electionOriginalUnrootedCycleCoefficient profile =
      electionOriginalRootedCycleCoefficient (numericCycleProfileRemoveUnit profile)*
        mkRat 1 ((numericCycleProfileRemoveUnit profile).multiplicity 1+1) := by
  unfold electionOriginalUnrootedCycleCoefficient electionOriginalRootedCycleCoefficient
  rw [election_numeric_all_valid_ENTIRE_unit_removed_derived_count profile present,
    election_numeric_centralizer_ENTIRE_remove_one_unit profile present,Rat.mkRat_mul_mkRat,Int.mul_one]
  have count : (numericCycleProfileRemoveUnit profile).multiplicity 1+1=profile.multiplicity 1 := by
    change (profile.multiplicity 1-1)+1=profile.multiplicity 1
    omega
  rw [count,Nat.mul_comm (profile.multiplicity 1)]


/-- Any complete positive word with its exact mass gives the ORIGINAL
cycle-partition object; no auxiliary class domain replaces it. -/
def electionCyclePartitionFromWord (size : Nat) (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (mass : word.sum=size) : CyclePartition size := by
  refine ⟨word.count,?_,?_,?_⟩
  · exact List.count_eq_zero_of_not_mem (fun member => Nat.lt_irrefl 0 (positive 0 member))
  · intro length beyond
    exact List.count_eq_zero_of_not_mem (fun member => Nat.not_le_of_gt beyond
      (Nat.le_trans (nat_member_le_list_sum member) (Nat.le_of_eq mass)))
  · exact (python_partition_word_count_weight size word
      (fun length member => Nat.le_trans (nat_member_le_list_sum member) (Nat.le_of_eq mass))).trans mass

def electionAddUnitCyclePartition (size : Nat) (partition : CyclePartition size) : CyclePartition (size+1) :=
  electionCyclePartitionFromWord (size+1) (1::unrestrictedCycleProfileWord (cyclePartitionNumericProfile size partition))
    (fun length member => by
      rcases List.mem_cons.mp member with same | present
      · subst length;exact Nat.zero_lt_succ 0
      · exact unrestricted_profile_word_positive _ length present)
    (by rw [List.sum_cons,unrestricted_profile_word_weight,cycle_partition_numeric_profile_weight,Nat.add_comm])

theorem election_add_unit_cycle_partition_ENTIRE_inventory (size : Nat) (partition : CyclePartition size) :
    (electionAddUnitCyclePartition size partition).val=addOrbitInventories (singletonOrbitInventory 1) partition.val := by
  funext length
  change (1::unrestrictedCycleProfileWord (cyclePartitionNumericProfile size partition)).count length = _
  by_cases unit : 1=length
  · subst length
    simp only [List.count_cons_self,unrestricted_profile_word_multiplicity,cyclePartitionNumericProfile,
      addOrbitInventories,singletonOrbitInventory,ite_true,Nat.add_comm]
  · simp only [List.count_cons_of_ne unit,unrestricted_profile_word_multiplicity,cyclePartitionNumericProfile,
      addOrbitInventories,singletonOrbitInventory,ite_eq_right unit,Nat.zero_add]

theorem election_add_unit_cycle_partition_ENTIRE_fixed_point (size : Nat) (partition : CyclePartition size) :
    0<(electionAddUnitCyclePartition size partition).val 1 := by
  rw [congrFun (election_add_unit_cycle_partition_ENTIRE_inventory size partition) 1]
  change 0<1+partition.val 1
  omega

abbrev ElectionFixedPointCyclePartition (size : Nat) := {partition : CyclePartition (size+1) // 0<partition.val 1}

def electionRemoveUnitCyclePartition (size : Nat) (partition : ElectionFixedPointCyclePartition size) : CyclePartition size :=
  let profile := numericCycleProfileRemoveUnit (cyclePartitionNumericProfile (size+1) partition.val)
  electionCyclePartitionFromWord size (unrestrictedCycleProfileWord profile) (unrestricted_profile_word_positive profile)
    ((unrestricted_profile_word_weight profile).trans
      ((numeric_unit_cycle_removal_weight (cyclePartitionNumericProfile (size+1) partition.val) partition.property).trans
        (by rw [cycle_partition_numeric_profile_weight];omega)))

theorem election_remove_unit_cycle_partition_ENTIRE_inventory (size : Nat) (partition : ElectionFixedPointCyclePartition size) :
    (electionRemoveUnitCyclePartition size partition).val=removeOrbitInventory partition.val.val 1 :=
  funext (unrestricted_profile_word_multiplicity (numericCycleProfileRemoveUnit (cyclePartitionNumericProfile (size+1) partition.val)))

/-- BOTH original cycle-type maps delete/restore exactly ONE fixed
label, retaining all repeated cycles and the exact order decrement. -/
def electionFixedPointCyclePartitionRemoveLabels (size : Nat) :
    LabelIso (ElectionFixedPointCyclePartition size) (CyclePartition size) where
  forward := electionRemoveUnitCyclePartition size
  backward partition := ⟨electionAddUnitCyclePartition size partition,election_add_unit_cycle_partition_ENTIRE_fixed_point size partition⟩
  left_inverse partition := by
    apply Subtype.ext
    apply Subtype.ext
    rw [election_add_unit_cycle_partition_ENTIRE_inventory,election_remove_unit_cycle_partition_ENTIRE_inventory]
    exact (singleton_orbit_inventory_add_iff _ _ 1).mpr ⟨partition.property,rfl⟩
  right_inverse partition := by
    apply Subtype.ext
    rw [election_remove_unit_cycle_partition_ENTIRE_inventory,election_add_unit_cycle_partition_ENTIRE_inventory]
    funext length
    by_cases unit : 1=length
    · subst length
      simp only [removeOrbitInventory,addOrbitInventories,singletonOrbitInventory,ite_true]
      omega
    · simp only [removeOrbitInventory,addOrbitInventories,singletonOrbitInventory,ite_eq_right unit,Nat.zero_add]

/-- The ENTIRE fixed-point part of the original normalized Burnside
sum, at EVERY order, is EXACTLY the manuscript's sum over ALL derived
cycle types d_mu/(m_1(mu)+1). Here d_mu is the true original rooted
coefficient; its flat/SESE cycle-index producer remains separate. -/
theorem election_original_rooted_ENTIRE_fixed_point_burnside_contribution (size : Nat) :
    ((subtypeListing (oeisArithmeticCyclePartitionListing (size+1)) (fun partition => 0<partition.val 1)).elements.map
      (fun partition => electionOriginalUnrootedCycleCoefficient (cyclePartitionNumericProfile (size+1) partition.val))).sum =
    ((oeisArithmeticCyclePartitionListing size).elements.map (fun partition =>
      electionOriginalRootedCycleCoefficient (cyclePartitionNumericProfile size partition)*mkRat 1 (partition.val 1+1))).sum := by
  apply weighted_sum_relabel_rational
    (subtypeListing (oeisArithmeticCyclePartitionListing (size+1)) (fun partition => 0<partition.val 1))
    (oeisArithmeticCyclePartitionListing size) (electionFixedPointCyclePartitionRemoveLabels size)
  intro partition
  have same : (numericCycleProfileRemoveUnit (cyclePartitionNumericProfile (size+1) partition.val)).multiplicity =
      (cyclePartitionNumericProfile size (electionRemoveUnitCyclePartition size partition)).multiplicity :=
    (election_remove_unit_cycle_partition_ENTIRE_inventory size partition).symm
  rw [election_original_fixed_point_ENTIRE_cycle_index_contribution _ partition.property,
    election_original_rooted_coefficient_ENTIRE_profile_invariant _ _ same,congrFun same 1]
  rfl


/-- The literal rooted-cycle-index request has EXACT degree n-1 after
removing ONE fixed label from every actual positive sorted source tuple. -/
theorem election_original_fixed_vertex_source_ENTIRE_literal_remaining_degree (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·)) (unit : 1 ∈ word) :
    (standaloneUnlabeledMsSub word [1]).sum=word.sum-1 := by
  let profile := standaloneUnlabeledWordProfile word positive
  have canonical : unrestrictedCycleProfileWord profile=word :=
    (standalone_unlabeled_word_profile_sorted word positive).trans
      (election_sorted_words_ENTIRE_count_injective _ word (sorted_mass_list_ordered _) ordered
        (funext ((sorted_mass_list_permutation word).count_eq)))
  have present : 0<profile.multiplicity 1 := List.count_pos_iff.mpr unit
  rw [←canonical,standalone_unlabeled_remove_unit_native_word,unrestricted_profile_word_weight,
    numeric_unit_cycle_removal_weight profile present,unrestricted_profile_word_weight]

end ReducibleFlow.Formal


-- FR743: BOTH whole original SESE/flat compile-extract naturality and fixed graph/data counts; cycle-index operator evaluation/literal producer remains OPEN.
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u
variable {V W : Type u}
open Classical

/-- BOTH physical SESE atom maps carry actual entries, including the
root singleton, under the independently supplied vertex relabeling. -/
def electionSeseAtomRelabelLabels {h : V} {j : W} (labels : LabelIso V W) (roots : labels.forward h=j)
    (partition : PointedPartition V h) :
    LabelIso (SesePartitionAtom partition) (SesePartitionAtom (transportPointedPartition labels roots partition)) where
  forward q := ⟨labels.forward q.val,by
    change labels.forward (partition.owner (labels.backward (labels.forward q.val)))=labels.forward q.val
    rw [labels.left_inverse,q.property]⟩
  backward q := ⟨labels.backward q.val,by
    have same := congrArg labels.backward q.property
    change labels.backward (labels.forward (partition.owner (labels.backward q.val)))=labels.backward q.val at same
    simpa only [labels.left_inverse] using same⟩
  left_inverse q := Subtype.ext (labels.left_inverse q.val)
  right_inverse q := Subtype.ext (labels.right_inverse q.val)

theorem election_sese_atom_ENTIRE_owner_coordinate {h : V} {j : W} (labels : LabelIso V W) (roots : labels.forward h=j)
    (partition : PointedPartition V h) (v : V) :
    (electionSeseAtomRelabelLabels labels roots partition).forward (sesePartitionLabel partition v) =
      sesePartitionLabel (transportPointedPartition labels roots partition) (labels.forward v) := by
  apply Subtype.ext
  change labels.forward (partition.owner v)=labels.forward (partition.owner (labels.backward (labels.forward v)))
  rw [labels.left_inverse]

theorem election_sese_atom_ENTIRE_backward_owner_coordinate {h : V} {j : W} (labels : LabelIso V W) (roots : labels.forward h=j)
    (partition : PointedPartition V h) (v : W) :
    sesePartitionLabel (transportPointedPartition labels roots partition) v =
      (electionSeseAtomRelabelLabels labels roots partition).forward (sesePartitionLabel partition (labels.backward v)) := rfl

theorem election_sese_atom_ENTIRE_root_coordinate {h : V} {j : W} (labels : LabelIso V W) (roots : labels.forward h=j)
    (partition : PointedPartition V h) :
    (electionSeseAtomRelabelLabels labels roots partition).forward (sesePartitionRoot partition) =
      sesePartitionRoot (transportPointedPartition labels roots partition) := Subtype.ext roots

/-- BOTH full physical cell maps, retaining the actual target atom. -/
def electionSeseFiberRelabelLabels {h : V} {j : W} (labels : LabelIso V W) (roots : labels.forward h=j)
    (partition : PointedPartition V h) (q : SesePartitionAtom (transportPointedPartition labels roots partition)) :
    LabelIso {v // sesePartitionLabel partition v=(electionSeseAtomRelabelLabels labels roots partition).backward q}
      {w // sesePartitionLabel (transportPointedPartition labels roots partition) w=q} :=
  restrictedLabelIso labels _ _ (fun v => by
    constructor
    · intro same
      exact (election_sese_atom_ENTIRE_owner_coordinate labels roots partition v).symm.trans
        ((congrArg (electionSeseAtomRelabelLabels labels roots partition).forward same).trans
          ((electionSeseAtomRelabelLabels labels roots partition).right_inverse q))
    · intro same
      apply label_iso_injective (electionSeseAtomRelabelLabels labels roots partition)
      exact (election_sese_atom_ENTIRE_owner_coordinate labels roots partition v).trans
        (same.trans ((electionSeseAtomRelabelLabels labels roots partition).right_inverse q).symm))

def electionSeseFiberGraphRelabelIso {h : V} {j : W} (labels : LabelIso V W) (roots : labels.forward h=j)
    (partition : PointedPartition V h) (internal : V → V → Prop)
    (q : SesePartitionAtom (transportPointedPartition labels roots partition)) :
    GraphIso (inducedRelation internal (fun v => sesePartitionLabel partition v=(electionSeseAtomRelabelLabels labels roots partition).backward q))
      (inducedRelation (transportedRelation labels internal) (fun w => sesePartitionLabel (transportPointedPartition labels roots partition) w=q)) where
  forward := (electionSeseFiberRelabelLabels labels roots partition q).forward
  backward := (electionSeseFiberRelabelLabels labels roots partition q).backward
  left_inverse := (electionSeseFiberRelabelLabels labels roots partition q).left_inverse
  right_inverse := (electionSeseFiberRelabelLabels labels roots partition q).right_inverse
  edge_iff a b := by
    change internal a.val b.val ↔ internal (labels.backward (labels.forward a.val)) (labels.backward (labels.forward b.val))
    rw [labels.left_inverse,labels.left_inverse]

theorem election_sese_fiber_ENTIRE_original_strong {h : V} (partition : PointedPartition V h)
    (internal : V → V → Prop) (fibers : StrongFibers internal (sesePartitionLabel partition)) (q : SesePartitionAtom partition) :
    Strong (inducedRelation internal (fun v => sesePartitionLabel partition v=q)) := by
  intro a b
  have path := fibers a.val b.val (a.property.trans b.property.symm)
  rw [a.property] at path
  exact reach_subtype_lift (S := fun v => sesePartitionLabel partition v=q) a.property b.property path

noncomputable def electionSeseTransportExit {h : V} {j : W} (labels : LabelIso V W) (roots : labels.forward h=j)
    (partition : PointedPartition V h)
    (exits : ∀ q : SesePartitionAtom partition,{x // sesePartitionLabel partition x=q})
    (q : SesePartitionAtom (transportPointedPartition labels roots partition)) :
    {w // sesePartitionLabel (transportPointedPartition labels roots partition) w=q} :=
  (electionSeseFiberRelabelLabels labels roots partition q).forward (exits ((electionSeseAtomRelabelLabels labels roots partition).backward q))

theorem election_sese_strong_fibers_ENTIRE_relabel {h : V} {j : W} (labels : LabelIso V W) (roots : labels.forward h=j)
    (partition : PointedPartition V h) (internal : V → V → Prop) (fibers : StrongFibers internal (sesePartitionLabel partition)) :
    StrongFibers (transportedRelation labels internal) (sesePartitionLabel (transportPointedPartition labels roots partition)) := by
  intro a b same
  let atoms := electionSeseAtomRelabelLabels labels roots partition
  have original : sesePartitionLabel partition (labels.backward a)=sesePartitionLabel partition (labels.backward b) := by
    apply label_iso_injective atoms
    rw [←election_sese_atom_ENTIRE_backward_owner_coordinate,←election_sese_atom_ENTIRE_backward_owner_coordinate]
    exact same
  have source := fibers (labels.backward a) (labels.backward b) original
  have mapped := reach_map labels.forward (fun x y edge =>
    (show inside (transportedRelation labels internal)
      (fun w => sesePartitionLabel (transportPointedPartition labels roots partition) w=
        sesePartitionLabel (transportPointedPartition labels roots partition) a) (labels.forward x) (labels.forward y) from by
      refine ⟨?_,?_,?_⟩
      · dsimp only
        rw [←election_sese_atom_ENTIRE_owner_coordinate,election_sese_atom_ENTIRE_backward_owner_coordinate]
        exact congrArg atoms.forward edge.1
      · dsimp only
        rw [←election_sese_atom_ENTIRE_owner_coordinate,election_sese_atom_ENTIRE_backward_owner_coordinate]
        exact congrArg atoms.forward edge.2.1
      · simpa only [transportedRelation,labels.left_inverse] using edge.2.2)) source
  simpa only [labels.right_inverse] using mapped

/-- Independently relabel every SESE return cell and its actual entry/
exit. The augmented root is fixed; all original physical return edges
and all-root collapse certificates are retained. -/
theorem election_sese_cell_ENTIRE_return_relabel {h : V} {j : W} (labels : LabelIso V W)
    (target : FiniteListing W) (roots : labels.forward h=j) (partition : PointedPartition V h)
    (internal : V → V → Prop) (fibers : StrongFibers internal (sesePartitionLabel partition))
    (exits : ∀ q : SesePartitionAtom partition,{x // sesePartitionLabel partition x=q})
    (blocks : ∀ q,q≠sesePartitionLabel partition h → ∀ root,T1T2Collapse
      (attachReturn (inducedRelation internal (fun x => sesePartitionLabel partition x=q))
        (exits q) ⟨q.val,sese_partition_entry_label partition q⟩) root)
    (q : SesePartitionAtom (transportPointedPartition labels roots partition))
    (different : q≠sesePartitionLabel (transportPointedPartition labels roots partition) j) :
    ∀ root,T1T2Collapse (attachReturn
      (inducedRelation (transportedRelation labels internal) (fun w => sesePartitionLabel (transportPointedPartition labels roots partition) w=q))
      (electionSeseTransportExit labels roots partition exits q)
      ⟨q.val,sese_partition_entry_label (transportPointedPartition labels roots partition) q⟩) root := by
  let atoms := electionSeseAtomRelabelLabels labels roots partition
  let sourceAtom := atoms.backward q
  let cells := electionSeseFiberRelabelLabels labels roots partition q
  have originalDifferent : sourceAtom≠sesePartitionLabel partition h := by
    intro same
    apply different
    exact (atoms.right_inverse q).symm.trans ((congrArg atoms.forward same).trans
      ((election_sese_atom_ENTIRE_owner_coordinate labels roots partition h).trans
        (congrArg (sesePartitionLabel (transportPointedPartition labels roots partition)) roots)))
  let sourceRelation := inducedRelation internal (fun x => sesePartitionLabel partition x=sourceAtom)
  let targetRelation := inducedRelation (transportedRelation labels internal)
    (fun w => sesePartitionLabel (transportPointedPartition labels roots partition) w=q)
  let entry : {v // sesePartitionLabel partition v=sourceAtom} := ⟨sourceAtom.val,sese_partition_entry_label partition sourceAtom⟩
  have inner : transportedRelation cells sourceRelation=targetRelation := rfl
  have entryAt : cells.forward entry=⟨q.val,sese_partition_entry_label (transportPointedPartition labels roots partition) q⟩ :=
    Subtype.ext (labels.right_inverse q.val)
  have moved := seseAttachReturnIso cells sourceRelation (exits sourceAtom) entry
  rw [inner,entryAt] at moved
  have sourceStrong := election_sese_fiber_ENTIRE_original_strong partition internal fibers sourceAtom
  apply graph_iso_every_header (optionListing (subtypeListing target
    (fun w => sesePartitionLabel (transportPointedPartition labels roots partition) w=q))) moved
  · intro root
    exact attach_return_strong sourceStrong root
  · exact blocks sourceAtom originalDifferent


/-- INDEPENDENT action on the original physical substitution data:
pointed owner partition, all internal edges, every actual exit and the
complete outer flat graph. No compilation/extraction is used to define it. -/
noncomputable def electionSeseNormalizedTransport {h : V} {j : W} (labels : LabelIso V W)
    (target : FiniteListing W) (roots : labels.forward h=j) (data : SeseNormalizedAssembly V h) : SeseNormalizedAssembly W j := by
  let partition := transportPointedPartition labels roots data.fst
  let atoms := electionSeseAtomRelabelLabels labels roots data.fst
  let internal := transportedRelation labels data.snd.val.1
  let exits := electionSeseTransportExit labels roots data.fst data.snd.val.2.1
  let outer := transportFlatGraphAt atoms (sesePartitionAtomListing target partition)
    (election_sese_atom_ENTIRE_root_coordinate labels roots data.fst) data.snd.val.2.2
  refine ⟨partition,⟨(internal,exits,outer),?_,?_,?_,?_⟩⟩
  · intro a b edge
    rw [election_sese_atom_ENTIRE_backward_owner_coordinate,election_sese_atom_ENTIRE_backward_owner_coordinate]
    exact congrArg atoms.forward (data.snd.property.1 (labels.backward a) (labels.backward b) edge)
  · intro v
    exact data.snd.property.2.1 (labels.backward v)
  · exact election_sese_strong_fibers_ENTIRE_relabel labels roots data.fst data.snd.val.1 data.snd.property.2.2.1
  · exact election_sese_cell_ENTIRE_return_relabel labels target roots data.fst data.snd.val.1 data.snd.property.2.2.1
      data.snd.val.2.1 data.snd.property.2.2.2

/-- Actual physical partition, before ANY graph inverse is used. -/
theorem election_sese_normalized_ENTIRE_partition_relabel {h : V} {j : W} (labels : LabelIso V W)
    (target : FiniteListing W) (roots : labels.forward h=j) (data : SeseNormalizedAssembly V h) :
    (electionSeseNormalizedTransport labels target roots data).fst=transportPointedPartition labels roots data.fst := rfl

theorem election_sese_normalized_ENTIRE_exit_coordinate {h : V} {j : W} (labels : LabelIso V W)
    (target : FiniteListing W) (roots : labels.forward h=j) (data : SeseNormalizedAssembly V h)
    (q : SesePartitionAtom (transportPointedPartition labels roots data.fst)) :
    (((electionSeseNormalizedTransport labels target roots data).snd.val.2.1 q).val) =
      labels.forward ((data.snd.val.2.1 ((electionSeseAtomRelabelLabels labels roots data.fst).backward q)).val) := rfl

/-- The WHOLE original substituted relation commutes with arbitrary
physical relabeling, including permutation of isomorphic child cells. -/
theorem election_sese_normalized_ENTIRE_forward_relation {h : V} {j : W} (labels : LabelIso V W)
    (target : FiniteListing W) (roots : labels.forward h=j) (data : SeseNormalizedAssembly V h) (a b : V) :
    seseNormalizedRelation (electionSeseNormalizedTransport labels target roots data) (labels.forward a) (labels.forward b) ↔
      seseNormalizedRelation data a b := by
  let atoms := electionSeseAtomRelabelLabels labels roots data.fst
  let moved := electionSeseNormalizedTransport labels target roots data
  have owners (v : V) : sesePartitionLabel moved.fst (labels.forward v)=
      atoms.forward (sesePartitionLabel data.fst v) := (election_sese_atom_ENTIRE_owner_coordinate labels roots data.fst v).symm
  have exits (q : SesePartitionAtom data.fst) : (moved.snd.val.2.1 (atoms.forward q)).val =
      labels.forward (data.snd.val.2.1 q).val := by
    change labels.forward (data.snd.val.2.1 (atoms.backward (atoms.forward q))).val=labels.forward (data.snd.val.2.1 q).val
    rw [atoms.left_inverse]
  have entries (q : SesePartitionAtom data.fst) : (atoms.forward q).val=labels.forward q.val := rfl
  have outer (q r : SesePartitionAtom data.fst) : moved.snd.val.2.2.val (atoms.forward q) (atoms.forward r)=data.snd.val.2.2.val q r := by
    change data.snd.val.2.2.val (atoms.backward (atoms.forward q)) (atoms.backward (atoms.forward r))=data.snd.val.2.2.val q r
    rw [atoms.left_inverse,atoms.left_inverse]
  have inner : moved.snd.val.1 (labels.forward a) (labels.forward b)=data.snd.val.1 a b := by
    change data.snd.val.1 (labels.backward (labels.forward a)) (labels.backward (labels.forward b))=data.snd.val.1 a b
    rw [labels.left_inverse,labels.left_inverse]
  have injective (x y : V) : labels.forward x=labels.forward y ↔ x=y :=
    ⟨label_iso_injective labels,congrArg labels.forward⟩
  have atomInjective (x y : SesePartitionAtom data.fst) : atoms.forward x=atoms.forward y ↔ x=y :=
    ⟨label_iso_injective atoms,congrArg atoms.forward⟩
  change seseSubstitutionRelation moved.snd.val.1 (sesePartitionLabel moved.fst) Subtype.val
    (fun q => (moved.snd.val.2.1 q).val) moved.snd.val.2.2.val (labels.forward a) (labels.forward b) ↔ _
  unfold seseSubstitutionRelation seseNormalizedRelation
  dsimp only
  rw [owners a,owners b,exits,entries,outer,inner]
  apply or_congr
  · exact and_congr (atomInjective _ _) Iff.rfl
  · exact and_congr (not_congr (atomInjective _ _))
      (and_congr (injective _ _) (and_congr (injective _ _) Iff.rfl))

/-- The full relation equality is independent of any listings or graph
extraction choices; only actual physical relabeling acts on its fields. -/
theorem election_sese_normalized_ENTIRE_relation_relabel {h : V} {j : W} (labels : LabelIso V W)
    (target : FiniteListing W) (roots : labels.forward h=j) (data : SeseNormalizedAssembly V h) :
    seseNormalizedRelation (electionSeseNormalizedTransport labels target roots data)=transportedRelation labels (seseNormalizedRelation data) := by
  funext a b
  have edges := election_sese_normalized_ENTIRE_forward_relation labels target roots data (labels.backward a) (labels.backward b)
  rw [labels.right_inverse,labels.right_inverse] at edges
  exact propext edges


/-- Original all-valid graph relabeling, with the complete graph and
ALL root-collapse conditions retained. -/
noncomputable def electionEverywhereGraphTransport (labels : LabelIso V W) (target : FiniteListing W)
    (graph : RootSubsetGraph V (fun _ => True)) : RootSubsetGraph W (fun _ => True) :=
  ⟨transportedRelation labels graph.val,graph_iso_strong (transportedRelationIso labels graph.val) graph.property.1,
    (fun v => graph.property.2.1 (labels.backward v)),
    (fun root _ => graph_iso_every_header target (transportedRelationIso labels graph.val) graph.property.1
      (fun v => graph.property.2.2 v True.intro) root)⟩

/-- BOTH independent graph/code maps commute with arbitrary physical
label transport on the WHOLE original SESE substitution. -/
theorem election_sese_normalized_ENTIRE_compile_natural {h : V} {j : W} (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W) (roots : labels.forward h=j) (data : SeseNormalizedAssembly V h) :
    compileSeseNormalizedAssembly target (electionSeseNormalizedTransport labels target roots data) =
      electionEverywhereGraphTransport labels target (compileSeseNormalizedAssembly source data) :=
  Subtype.ext (election_sese_normalized_ENTIRE_relation_relabel labels target roots data)

theorem election_sese_normalized_ENTIRE_extract_natural {h : V} {j : W} (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W) (roots : labels.forward h=j)
    (graph : RootSubsetGraph V (fun _ => True)) :
    extractSeseNormalizedAssembly target j (electionEverywhereGraphTransport labels target graph) =
      electionSeseNormalizedTransport labels target roots (extractSeseNormalizedAssembly source h graph) := by
  apply sese_normalized_assembly_injective target
  have targetRecovered := congrArg Subtype.val (sese_normalized_compile_extract target j (electionEverywhereGraphTransport labels target graph))
  have sourceRecovered := congrArg Subtype.val (sese_normalized_compile_extract source h graph)
  exact targetRecovered.trans ((congrArg (transportedRelation labels) sourceRecovered.symm).trans
    (election_sese_normalized_ENTIRE_relation_relabel labels target roots (extractSeseNormalizedAssembly source h graph)).symm)

/-- BOTH independent substitution-data maps are inverses. Injectivity
of the proved ORIGINAL reconstruction establishes the structural equality. -/
theorem election_sese_normalized_ENTIRE_transport_roundtrip {h : V} {j : W} (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W) (roots : labels.forward h=j) (data : SeseNormalizedAssembly V h) :
    electionSeseNormalizedTransport labels.symm source (label_iso_backward_root labels roots)
      (electionSeseNormalizedTransport labels target roots data)=data := by
  apply sese_normalized_assembly_injective source
  have outer := election_sese_normalized_ENTIRE_relation_relabel labels.symm source (label_iso_backward_root labels roots)
    (electionSeseNormalizedTransport labels target roots data)
  have inner := election_sese_normalized_ENTIRE_relation_relabel labels target roots data
  exact outer.trans ((congrArg (transportedRelation labels.symm) inner).trans
    (transported_relation_roundtrip labels (seseNormalizedRelation data)))

noncomputable def electionSeseNormalizedRelabelLabels {h : V} {j : W} (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W) (roots : labels.forward h=j) :
    LabelIso (SeseNormalizedAssembly V h) (SeseNormalizedAssembly W j) where
  forward := electionSeseNormalizedTransport labels target roots
  backward := electionSeseNormalizedTransport labels.symm source (label_iso_backward_root labels roots)
  left_inverse := election_sese_normalized_ENTIRE_transport_roundtrip labels source target roots
  right_inverse := election_sese_normalized_ENTIRE_transport_roundtrip labels.symm target source (label_iso_backward_root labels roots)

theorem election_sese_normalized_ENTIRE_transport_identity (vertices : FiniteListing V) (h : V) (data : SeseNormalizedAssembly V h) :
    electionSeseNormalizedTransport (LabelIso.identity V) vertices rfl data=data := by
  apply sese_normalized_assembly_injective vertices
  rw [election_sese_normalized_ENTIRE_relation_relabel]
  rfl

/-- The independent componentwise maps form an ACTUAL relabeling
operation, including all parent/child permutation compositions. -/
theorem election_sese_normalized_ENTIRE_transport_composition {U : Type u} {h : V} {j : W} {k : U}
    (first : LabelIso V W) (second : LabelIso W U) (middle : FiniteListing W) (target : FiniteListing U)
    (firstRoot : first.forward h=j) (secondRoot : second.forward j=k) (data : SeseNormalizedAssembly V h) :
    electionSeseNormalizedTransport second target secondRoot (electionSeseNormalizedTransport first middle firstRoot data) =
      electionSeseNormalizedTransport (first.trans second) target ((congrArg second.forward firstRoot).trans secondRoot) data := by
  apply sese_normalized_assembly_injective target
  have outer := election_sese_normalized_ENTIRE_relation_relabel second target secondRoot
    (electionSeseNormalizedTransport first middle firstRoot data)
  have inner := election_sese_normalized_ENTIRE_relation_relabel first middle firstRoot data
  have direct := election_sese_normalized_ENTIRE_relation_relabel (first.trans second) target
    ((congrArg second.forward firstRoot).trans secondRoot) data
  exact outer.trans ((congrArg (transportedRelation second) inner).trans direct.symm)

/-- Literal physical permutation invariance is exactly equality under
the complete transported relation, with no graph grammar premise. -/
theorem election_relation_ENTIRE_invariant_iff_transport_fixed (permutation : LabelIso V V) (relation : V → V → Prop) :
    PermutationInvariant permutation relation ↔ transportedRelation permutation relation=relation := by
  constructor
  · intro invariant
    funext a b
    have same := invariant (permutation.backward a) (permutation.backward b)
    rw [permutation.right_inverse,permutation.right_inverse] at same
    exact propext same
  · intro fixed a b
    have same := congrArg (fun edges => edges (permutation.forward a) (permutation.forward b)) fixed
    change relation (permutation.backward (permutation.forward a)) (permutation.backward (permutation.forward b)) =
      relation (permutation.forward a) (permutation.forward b) at same
    rw [permutation.left_inverse,permutation.left_inverse] at same
    exact Iff.of_eq same

/-- Fixed original graphs correspond EXACTLY to fixed full independent
SESE data under the actual componentwise relabeling action. -/
theorem election_sese_normalized_ENTIRE_invariant_iff_data_fixed (vertices : FiniteListing V) (permutation : LabelIso V V)
    (root : V) (fixed : permutation.forward root=root) (data : SeseNormalizedAssembly V root) :
    PermutationInvariant permutation (seseNormalizedRelation data) ↔
      electionSeseNormalizedTransport permutation vertices fixed data=data := by
  have natural := election_sese_normalized_ENTIRE_relation_relabel permutation vertices fixed data
  constructor
  · intro invariant
    apply sese_normalized_assembly_injective vertices
    exact natural.trans ((election_relation_ENTIRE_invariant_iff_transport_fixed permutation _).mp invariant)
  · intro same
    apply (election_relation_ENTIRE_invariant_iff_transport_fixed permutation _).mpr
    exact natural.symm.trans (congrArg seseNormalizedRelation same)

/-- BOTH fixed-graph/fixed-data maps are restrictions of the original
whole reconstruction/extraction bijection, justified by full naturality. -/
noncomputable def electionSeseNormalizedFixedGraphLabels (vertices : FiniteListing V) (permutation : LabelIso V V)
    (root : V) (fixed : permutation.forward root=root) :
    LabelIso {graph : RootSubsetGraph V (fun _ => True) // PermutationInvariant permutation graph.val}
      {data : SeseNormalizedAssembly V root // electionSeseNormalizedTransport permutation vertices fixed data=data} :=
  restrictedLabelIso (seseNormalizedGraphLabels vertices root) _ _ (fun graph => by
    have recovered := congrArg Subtype.val (sese_normalized_compile_extract vertices root graph)
    change seseNormalizedRelation (extractSeseNormalizedAssembly vertices root graph)=graph.val at recovered
    have equiv := election_sese_normalized_ENTIRE_invariant_iff_data_fixed vertices permutation root fixed
      (extractSeseNormalizedAssembly vertices root graph)
    rw [recovered] at equiv
    exact equiv)

noncomputable def electionSeseNormalizedFixedListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (root : V) (fixed : permutation.forward root=root) :
    FiniteListing {data : SeseNormalizedAssembly V root // electionSeseNormalizedTransport permutation vertices fixed data=data} :=
  subtypeListing (seseNormalizedAssemblyListing vertices root) _

/-- ENTIRE ORIGINAL fixed all-valid graph count equals ALL fixed
physical SESE substitutions. Their independent partitions, internal graph
cells, entries/exits and outer flat graph remain in the exact population. -/
theorem election_all_valid_ENTIRE_original_fixed_SESE_substitution_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (root : V) (fixed : permutation.forward root=root) :
    actualAllValidStrongFixedNumber vertices permutation =
      finiteCardinality ⟨electionSeseNormalizedFixedListing vertices permutation root fixed⟩ := by
  let labels := electionSeseNormalizedFixedGraphLabels vertices permutation root fixed
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- WHOLE ORIGINAL rooted V_all coefficient numerator, for an arbitrary
nonroot action, is the ENTIRE equivariant Flat(C) physical substitution
population. No cycle-index operator identity is assumed. -/
theorem election_rooted_all_valid_ENTIRE_original_fixed_SESE_substitution_count (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionRootedAllValidFixedNumber vertices permutation =
      finiteCardinality ⟨electionSeseNormalizedFixedListing (optionListing vertices) (protectedOptionLabels permutation) none rfl⟩ :=
  election_all_valid_ENTIRE_original_fixed_SESE_substitution_count (optionListing vertices) (protectedOptionLabels permutation) none rfl

/-- The ACTUAL normalized rooted graph coefficient is transferred to
ALL fixed independent physical SESE substitution data. The remaining
SET/product/substitution cycle-index evaluation is a separate join. -/
theorem election_original_rooted_cycle_coefficient_ENTIRE_fixed_SESE_population (profile : NumericCycleProfile) :
    electionOriginalRootedCycleCoefficient profile = mkRat
      (finiteCardinality ⟨electionSeseNormalizedFixedListing (optionListing (numericCycleProfileVertexListing profile))
        (protectedOptionLabels (numericCycleProfilePermutation profile)) none rfl⟩ : Int)
      (numericCycleCentralizerFactor profile) := by
  unfold electionOriginalRootedCycleCoefficient electionNumericRootedAllValidFixedNumber
  rw [election_rooted_all_valid_ENTIRE_original_fixed_SESE_substitution_count]


/-- The actual resolved UP targets transport from the original parent/
focus fields. They remain DERIVED targets, with no extra decoder choices. -/
def electionFlatResolvedTransport {h : V} {j : W} (labels : LabelIso V W) (roots : labels.forward h=j)
    (data : FlatGrammarData V h) (resolved : ResolvedTreeFocus data.tree data.focus) :
    ResolvedTreeFocus (transportFlatGrammarAt labels roots data).tree (transportFlatGrammarAt labels roots data).focus where
  target v := labels.forward (resolved.target (labels.backward v))
  root := by rw [label_iso_backward_root labels roots,resolved.root,roots]
  some x y different focused := by
    have notOld : labels.backward x≠h := fun wrong => different
      ((labels.right_inverse x).symm.trans ((congrArg labels.forward wrong).trans roots))
    rw [transported_grammar_focus] at focused
    have old := (relabeled_grammar_focus_some labels data.focus x y).mp focused
    exact (congrArg labels.forward (resolved.some (labels.backward x) (labels.backward y) notOld old)).trans (labels.right_inverse y)
  up x different focused := by
    have notOld : labels.backward x≠h := fun wrong => different
      ((labels.right_inverse x).symm.trans ((congrArg labels.forward wrong).trans roots))
    rw [transported_grammar_focus] at focused
    have old := (relabeled_grammar_focus_absent labels data.focus x).mp focused
    have parent : labels.backward ((transportFlatGrammarAt labels roots data).tree.parent x)=data.tree.parent (labels.backward x) :=
      (congrArg labels.backward (congrFun (transported_grammar_parent labels roots data) x)).trans
        (labels.left_inverse (data.tree.parent (labels.backward x)))
    rw [parent]
    exact congrArg labels.forward (resolved.up (labels.backward x) notOld old)

/-- WHOLE original flat-grammar compilation commutes with physical
relabeling: parent, focus, direct/escape bits AND derived return targets.
Arbitrary permutations of isomorphic child cones are included. -/
theorem election_flat_grammar_ENTIRE_compile_relation_natural {h : V} {j : W} (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W) (roots : labels.forward h=j) (data : FlatGrammarData V h) :
    compileFlatGrammar (transportFlatGrammarAt labels roots data) target.elements target.complete =
      transportedRelation labels (compileFlatGrammar data source.elements source.complete) := by
  cases roots
  let resolved := resolveTreeFocus data.tree source.elements source.complete data.focus
  let carried := electionFlatResolvedTransport labels rfl data resolved
  have independent := grammar_resolution_independent (transportFlatGrammarAt labels rfl data) target.elements target.complete
    (resolveTreeFocus (transportFlatGrammarAt labels rfl data).tree target.elements target.complete
      (transportFlatGrammarAt labels rfl data).focus) carried
  refine independent.trans ?_
  funext a b
  apply propext
  have targetEq (x : V) : b=labels.forward x ↔ labels.backward b=x := by
    constructor
    · intro same
      exact (congrArg labels.backward same).trans (labels.left_inverse x)
    · intro same
      exact (labels.right_inverse b).symm.trans (congrArg labels.forward same)
  change (TreeChild (transportParentTree labels data.tree) a b ∧ data.direct (labels.backward b)) ∨
      (a≠labels.forward h ∧ data.escape (labels.backward a) ∧ b=labels.forward (resolved.target (labels.backward a))) ↔
    (TreeChild data.tree (labels.backward a) (labels.backward b) ∧ data.direct (labels.backward b)) ∨
      (labels.backward a≠h ∧ data.escape (labels.backward a) ∧ labels.backward b=resolved.target (labels.backward a))
  exact or_congr (and_congr (relabeled_tree_child_iff labels data.tree a b) Iff.rfl)
    (and_congr (label_iso_nonroot labels a) (and_congr Iff.rfl (targetEq _)))

/-- Equality of compiled ORIGINAL flat graphs determines all original
physical grammar fields, by the protected two-sided inverse theorem. -/
theorem election_flat_grammar_ENTIRE_compile_injective {h : V} (vertices : FiniteListing V)
    (first second : FlatGrammarData V h)
    (same : compileFlatGrammar first vertices.elements vertices.complete=compileFlatGrammar second vertices.elements vertices.complete) :
    first=second := by
  have graphs : grammarToFlatGraph vertices.elements vertices.complete first=grammarToFlatGraph vertices.elements vertices.complete second :=
    Subtype.ext same
  have codes := congrArg (flatGraphToGrammar vertices.elements vertices.complete) graphs
  rw [(flat_grammar_bijection vertices.elements vertices.complete).1 first,
    (flat_grammar_bijection vertices.elements vertices.complete).1 second] at codes
  exact codes

/-- The protected original flat graph decoder is NATURAL in all labels;
canonical dominators/foci/escape targets are recovered after transport. -/
theorem election_flat_grammar_ENTIRE_extract_natural {h : V} {j : W} (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W) (roots : labels.forward h=j) (graph : ValidFlatGraph V h) :
    flatGraphToGrammar target.elements target.complete (transportFlatGraphAt labels target roots graph) =
      transportFlatGrammarAt labels roots (flatGraphToGrammar source.elements source.complete graph) := by
  apply election_flat_grammar_ENTIRE_compile_injective target
  have targetRecovered := congrArg Subtype.val ((flat_grammar_bijection target.elements target.complete).2
    (transportFlatGraphAt labels target roots graph))
  have sourceRecovered := congrArg Subtype.val ((flat_grammar_bijection source.elements source.complete).2 graph)
  exact targetRecovered.trans ((congrArg (transportedRelation labels) sourceRecovered.symm).trans
    (election_flat_grammar_ENTIRE_compile_relation_natural labels source target roots
      (flatGraphToGrammar source.elements source.complete graph)).symm)


/-- The original protected flat graph/grammar inverse pair as actual
maps, retaining every parent/focus/direct/escape field. -/
noncomputable def electionOriginalFlatGraphGrammarLabels (vertices : FiniteListing V) (root : V) :
    LabelIso (ValidFlatGraph V root) (FlatGrammarData V root) where
  forward := flatGraphToGrammar vertices.elements vertices.complete
  backward := grammarToFlatGraph vertices.elements vertices.complete
  left_inverse := (flat_grammar_bijection vertices.elements vertices.complete).2
  right_inverse := (flat_grammar_bijection vertices.elements vertices.complete).1

/-- All fixed original flat graph edges are equivalent to fixed full
original grammar fields under the actual independent label action. -/
theorem election_flat_grammar_ENTIRE_invariant_iff_fixed (vertices : FiniteListing V) (permutation : LabelIso V V)
    (root : V) (fixed : permutation.forward root=root) (data : FlatGrammarData V root) :
    PermutationInvariant permutation (compileFlatGrammar data vertices.elements vertices.complete) ↔
      transportFlatGrammarAt permutation fixed data=data := by
  have natural := election_flat_grammar_ENTIRE_compile_relation_natural permutation vertices vertices fixed data
  constructor
  · intro invariant
    apply election_flat_grammar_ENTIRE_compile_injective vertices
    exact natural.trans ((election_relation_ENTIRE_invariant_iff_transport_fixed permutation _).mp invariant)
  · intro same
    apply (election_relation_ENTIRE_invariant_iff_transport_fixed permutation _).mpr
    exact natural.symm.trans (congrArg (fun grammar => compileFlatGrammar grammar vertices.elements vertices.complete) same)

noncomputable def electionOriginalFlatFixedGraphGrammarLabels (vertices : FiniteListing V) (permutation : LabelIso V V)
    (root : V) (fixed : permutation.forward root=root) :
    LabelIso {graph : ValidFlatGraph V root // PermutationInvariant permutation graph.val}
      {data : FlatGrammarData V root // transportFlatGrammarAt permutation fixed data=data} :=
  restrictedLabelIso (electionOriginalFlatGraphGrammarLabels vertices root) _ _ (fun graph => by
    have recovered := congrArg Subtype.val ((flat_grammar_bijection vertices.elements vertices.complete).2 graph)
    change compileFlatGrammar (flatGraphToGrammar vertices.elements vertices.complete graph) vertices.elements vertices.complete=graph.val at recovered
    have equiv := election_flat_grammar_ENTIRE_invariant_iff_fixed vertices permutation root fixed
      (flatGraphToGrammar vertices.elements vertices.complete graph)
    rw [recovered] at equiv
    exact equiv)

/-- ENTIRE ORIGINAL fixed flat graph count, over the independently
listed actual parent trees and local focus/direct/escape data. Whole
compile/extract naturality supplies BOTH fixed-population maps. -/
theorem election_flat_grammar_ENTIRE_original_fixed_graph_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (root : V) (fixed : permutation.forward root=root) :
    finiteCardinality ⟨subtypeListing (validFlatGraphListing vertices root) (fun graph => PermutationInvariant permutation graph.val)⟩ =
      finiteCardinality ⟨subtypeListing (flatGrammarListing vertices root) (fun data => transportFlatGrammarAt permutation fixed data=data)⟩ := by
  let labels := electionOriginalFlatFixedGraphGrammarLabels vertices permutation root fixed
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u w
variable {V : Type u} {W : Type w}

/-- An actual nonempty one-root focus component with ALL direct bits. -/
abbrev ElectionFocusTreeAtom (V : Type u) :=
  {assembly : FocusAssembly V // ∃ root, FocusOnlyRoot assembly.val.fst root}

abbrev ElectionFocusSetAtoms (partition : Setoid V) :=
  ∀ C : Quotient partition, ElectionFocusTreeAtom (PartitionBlock partition C)

structure ElectionFocusSetData (V : Type u) where
  partition : Setoid V
  atoms : ElectionFocusSetAtoms partition

def electionFocusSetValue (data : ElectionFocusSetData V) (v : V) : Option V :=
  Option.map Subtype.val ((data.atoms (Quotient.mk data.partition v)).val.val.fst.val ⟨v,rfl⟩)

def electionFocusSetDirect (data : ElectionFocusSetData V) (v : V) : Prop :=
  (data.atoms (Quotient.mk data.partition v)).val.val.snd.val ⟨v,rfl⟩

theorem election_focus_SET_ENTIRE_local_coordinates (data : ElectionFocusSetData V)
    (C : Quotient data.partition) (v : PartitionBlock data.partition C) :
    electionFocusSetValue data v.val = Option.map Subtype.val ((data.atoms C).val.val.fst.val v) ∧
      electionFocusSetDirect data v.val = (data.atoms C).val.val.snd.val v := by
  rcases v with ⟨v,same⟩
  cases same
  exact ⟨rfl,rfl⟩

theorem election_focus_SET_ENTIRE_arc_same (data : ElectionFocusSetData V) {a b : V}
    (edge : electionFocusSetValue data a=some b) :
    Quotient.mk data.partition a=Quotient.mk data.partition b := by
  unfold electionFocusSetValue at edge
  cases value : (data.atoms (Quotient.mk data.partition a)).val.val.fst.val ⟨a,rfl⟩ with
  | none => simp only [value,Option.map_none] at edge; contradiction
  | some x =>
    have same : x.val=b := Option.some.inj (by simpa only [value,Option.map_some] using edge)
    exact x.property.symm.trans (congrArg (Quotient.mk data.partition) same)

theorem election_focus_SET_ENTIRE_local_arc (data : ElectionFocusSetData V)
    (C : Quotient data.partition) (a b : PartitionBlock data.partition C) :
    electionFocusSetValue data a.val=some b.val ↔ ForestArc (data.atoms C).val.val.fst a b := by
  rw [(election_focus_SET_ENTIRE_local_coordinates data C a).1,option_subtype_some_iff]
  rfl

theorem election_focus_SET_ENTIRE_path_same (data : ElectionFocusSetData V) {a b : V}
    (path : Reach (fun x y => electionFocusSetValue data x=some y) a b) :
    Quotient.mk data.partition a=Quotient.mk data.partition b := by
  induction path with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (election_focus_SET_ENTIRE_arc_same data edge)

theorem election_focus_SET_ENTIRE_path_lift (data : ElectionFocusSetData V)
    (C : Quotient data.partition) (a b : PartitionBlock data.partition C)
    (path : Reach (fun x y => electionFocusSetValue data x=some y) a.val b.val) :
    Reach (ForestArc (data.atoms C).val.val.fst) a b := by
  have confined : ∀ {x y : V}, Quotient.mk data.partition x=C →
      Reach (fun x y => electionFocusSetValue data x=some y) x y →
      Reach (inside (fun x y => electionFocusSetValue data x=some y)
        (fun z => Quotient.mk data.partition z=C)) x y := by
    intro x y member route
    induction route with
    | refl => exact .refl
    | @tail x y before edge ih =>
      exact .tail ih ⟨(election_focus_SET_ENTIRE_path_same data before).symm.trans member,
        (election_focus_SET_ENTIRE_path_same data (.tail before edge)).symm.trans member,edge⟩
  exact reach_mono (fun x y edge => (election_focus_SET_ENTIRE_local_arc data C x y).mp edge)
    (reach_subtype_lift (S := fun z => Quotient.mk data.partition z=C) a.property b.property (confined a.property path))

def electionFocusSetForest (data : ElectionFocusSetData V) : RootedFocusForest V :=
  ⟨electionFocusSetValue data,by
    intro a b edge back
    let C := Quotient.mk data.partition a
    let x : PartitionBlock data.partition C := ⟨a,rfl⟩
    let y : PartitionBlock data.partition C := ⟨b,(election_focus_SET_ENTIRE_arc_same data edge).symm⟩
    exact (data.atoms C).val.val.fst.property x y
      ((election_focus_SET_ENTIRE_local_arc data C x y).mp edge)
      (election_focus_SET_ENTIRE_path_lift data C y x back)⟩

def electionFocusSetForestDirect (data : ElectionFocusSetData V) :
    ForestDirectSet (electionFocusSetForest data) :=
  ⟨electionFocusSetDirect data,by
    intro v
    let C := Quotient.mk data.partition v
    let x : PartitionBlock data.partition C := ⟨v,rfl⟩
    rcases (data.atoms C).val.val.snd.property x with direct | branch
    · exact Or.inl direct
    · obtain ⟨a,b,different,first,second⟩ := branch
      exact Or.inr ⟨a.val,b.val,fun same => different (Subtype.ext same),
        (election_focus_SET_ENTIRE_local_arc data C a x).mpr first,
        (election_focus_SET_ENTIRE_local_arc data C b x).mpr second⟩⟩

noncomputable def electionFocusSetCompile (vertices : FiniteListing V) (data : ElectionFocusSetData V) :
    FocusAssembly V :=
  focusAssemblyFromPair vertices ⟨electionFocusSetForest data,electionFocusSetForestDirect data⟩

noncomputable def electionFocusOwner (vertices : FiniteListing V) (forest : RootedFocusForest V) : V → V :=
  (resolveForestOwners (focusParentForest forest) vertices).owner

noncomputable def electionFocusPartition (vertices : FiniteListing V) (forest : RootedFocusForest V) : Setoid V where
  r a b := electionFocusOwner vertices forest a=electionFocusOwner vertices forest b
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

theorem election_focus_owner_ENTIRE_absent (vertices : FiniteListing V) (forest : RootedFocusForest V) (v : V) :
    forest.val (electionFocusOwner vertices forest v)=none :=
  Classical.byContradiction ((resolveForestOwners (focusParentForest forest) vertices).root v)

theorem election_focus_owner_ENTIRE_fixed (vertices : FiniteListing V) (forest : RootedFocusForest V)
    (v : V) (absent : forest.val v=none) : electionFocusOwner vertices forest v=v :=
  (resolveForestOwners (focusParentForest forest) vertices).fixed v (fun present => present absent)

theorem election_focus_owner_ENTIRE_root_path (vertices : FiniteListing V) (forest : RootedFocusForest V) (v : V) :
    Reach (ForestArc forest) v (electionFocusOwner vertices forest v) := by
  apply (focus_component_iff_root_path vertices forest _ (election_focus_owner_ENTIRE_absent vertices forest v) v).mp
  rfl

theorem election_focus_partition_ENTIRE_closed (vertices : FiniteListing V) (forest : RootedFocusForest V)
    (C : Quotient (electionFocusPartition vertices forest)) :
    FocusCutClosed forest (fun v => Quotient.mk (electionFocusPartition vertices forest) v=C) := by
  intro a b edge
  have owners := (focus_component_closed vertices forest (electionFocusOwner vertices forest a)) a b edge
  have same : (electionFocusPartition vertices forest).r a b := (owners.mp rfl).symm
  exact ⟨fun member => (Quotient.sound same).symm.trans member,
    fun member => (Quotient.sound same).trans member⟩

noncomputable def electionFocusSetExtract (vertices : FiniteListing V) (assembly : FocusAssembly V) :
    ElectionFocusSetData V where
  partition := electionFocusPartition vertices assembly.val.fst
  atoms C := ⟨restrictFocusAssembly vertices assembly
    (fun v => Quotient.mk (electionFocusPartition vertices assembly.val.fst) v=C)
    (election_focus_partition_ENTIRE_closed vertices assembly.val.fst C),by
      induction C using Quotient.inductionOn with
      | h v =>
        let owner := electionFocusOwner vertices assembly.val.fst v
        have absent := election_focus_owner_ENTIRE_absent vertices assembly.val.fst v
        have member : Quotient.mk (electionFocusPartition vertices assembly.val.fst) owner=
            Quotient.mk (electionFocusPartition vertices assembly.val.fst) v :=
          Quotient.sound (election_focus_owner_ENTIRE_fixed vertices assembly.val.fst owner absent)
        refine ⟨⟨owner,member⟩,?_,?_⟩
        · exact (restricted_focus_absent _ _ _ _).mpr absent
        · intro x localAbsent
          have fixed := election_focus_owner_ENTIRE_fixed vertices assembly.val.fst x.val
            ((restricted_focus_absent _ _ _ x).mp localAbsent)
          have owners := Quotient.exact x.property
          exact Subtype.ext (fixed.symm.trans owners)⟩

theorem election_focus_SET_ENTIRE_compile_extract (vertices : FiniteListing V) (assembly : FocusAssembly V) :
    electionFocusSetCompile vertices (electionFocusSetExtract vertices assembly)=assembly := by
  apply focus_assembly_ext
  · funext v
    exact restricted_focus_projection assembly.val.fst
      (fun z => Quotient.mk (electionFocusPartition vertices assembly.val.fst) z=
        Quotient.mk (electionFocusPartition vertices assembly.val.fst) v)
      (election_focus_partition_ENTIRE_closed vertices assembly.val.fst _) ⟨v,rfl⟩
  · rfl

theorem election_focus_SET_ENTIRE_canonical_partition (vertices : FiniteListing V) (data : ElectionFocusSetData V) :
    electionFocusPartition vertices (electionFocusSetForest data)=data.partition := by
  apply partition_ext
  intro a b
  constructor
  · intro owners
    have first := election_focus_SET_ENTIRE_path_same data
      (election_focus_owner_ENTIRE_root_path vertices (electionFocusSetForest data) a)
    have second := election_focus_SET_ENTIRE_path_same data
      (election_focus_owner_ENTIRE_root_path vertices (electionFocusSetForest data) b)
    exact Quotient.exact (first.trans ((congrArg (Quotient.mk data.partition) owners).trans second.symm))
  · intro same
    let C := Quotient.mk data.partition a
    let x : PartitionBlock data.partition C := ⟨a,rfl⟩
    let y : PartitionBlock data.partition C := ⟨b,(Quotient.sound same).symm⟩
    obtain ⟨root,onlyRoot⟩ := (data.atoms C).property
    have rootAbsent : (electionFocusSetForest data).val root.val=none := by
      change electionFocusSetValue data root.val=none
      rw [(election_focus_SET_ENTIRE_local_coordinates data C root).1,onlyRoot.1]
      rfl
    have path (z : PartitionBlock data.partition C) :
        Reach (ForestArc (electionFocusSetForest data)) z.val root.val :=
      reach_map Subtype.val (fun p q edge => (election_focus_SET_ENTIRE_local_arc data C p q).mpr edge)
        (only_root_focus_path (partitionBlockListing vertices data.partition C) (data.atoms C).val.val.fst
          root onlyRoot z)
    exact ((focus_component_iff_root_path vertices (electionFocusSetForest data) root.val rootAbsent a).mpr
      (path x)).trans ((focus_component_iff_root_path vertices (electionFocusSetForest data) root.val rootAbsent b).mpr
      (path y)).symm

theorem election_focus_SET_ENTIRE_compile_injective (vertices : FiniteListing V)
    (first second : ElectionFocusSetData V)
    (same : electionFocusSetCompile vertices first=electionFocusSetCompile vertices second) : first=second := by
  have partitions : first.partition=second.partition :=
    (election_focus_SET_ENTIRE_canonical_partition vertices first).symm.trans
      ((congrArg (fun assembly : FocusAssembly V => electionFocusPartition vertices assembly.val.fst) same).trans
        (election_focus_SET_ENTIRE_canonical_partition vertices second))
  rcases first with ⟨partition,first⟩
  rcases second with ⟨other,second⟩
  dsimp only at partitions
  subst other
  have atoms : first=second := by
    funext C
    apply Subtype.ext
    apply focus_assembly_ext
    · funext v
      apply option_subtype_map_injective
      exact (election_focus_SET_ENTIRE_local_coordinates ⟨partition,first⟩ C v).1.symm.trans
        ((congrArg (fun assembly : FocusAssembly V => assembly.val.fst.val v.val) same).trans
          (election_focus_SET_ENTIRE_local_coordinates ⟨partition,second⟩ C v).1)
    · funext v
      exact (election_focus_SET_ENTIRE_local_coordinates ⟨partition,first⟩ C v).2.symm.trans
        ((congrArg (fun assembly : FocusAssembly V => assembly.val.snd.val v.val) same).trans
          (election_focus_SET_ENTIRE_local_coordinates ⟨partition,second⟩ C v).2)
  subst second
  rfl

theorem election_focus_SET_ENTIRE_extract_compile (vertices : FiniteListing V) (data : ElectionFocusSetData V) :
    electionFocusSetExtract vertices (electionFocusSetCompile vertices data)=data := by
  apply election_focus_SET_ENTIRE_compile_injective vertices
  exact election_focus_SET_ENTIRE_compile_extract vertices (electionFocusSetCompile vertices data)

noncomputable def electionFocusSetLabels (vertices : FiniteListing V) :
    LabelIso (FocusAssembly V) (ElectionFocusSetData V) where
  forward := electionFocusSetExtract vertices
  backward := electionFocusSetCompile vertices
  left_inverse := election_focus_SET_ENTIRE_compile_extract vertices
  right_inverse := election_focus_SET_ENTIRE_extract_compile vertices


/-- Complete physical coordinates characterize the actual forest action. -/
theorem election_focus_assembly_ENTIRE_transport_iff (labels : LabelIso V W)
    (source : FocusAssembly V) (target : FocusAssembly W) :
    transportFocusAssembly labels source=target ↔
      (∀ v,Option.map labels.forward (source.val.fst.val v)=target.val.fst.val (labels.forward v)) ∧
      (∀ v,source.val.snd.val v=target.val.snd.val (labels.forward v)) := by
  constructor
  · intro same
    constructor
    · intro v
      have values := congrArg (fun a : FocusAssembly W => a.val.fst.val (labels.forward v)) same
      change Option.map labels.forward (source.val.fst.val (labels.backward (labels.forward v)))=_ at values
      simpa only [labels.left_inverse] using values
    · intro v
      have values := congrArg (fun a : FocusAssembly W => a.val.snd.val (labels.forward v)) same
      change source.val.snd.val (labels.backward (labels.forward v))=_ at values
      simpa only [labels.left_inverse] using values
  · rintro ⟨focus,direct⟩
    apply focus_assembly_ext
    · funext v
      exact (focus (labels.backward v)).trans (congrArg target.val.fst.val (labels.right_inverse v))
    · funext v
      exact (direct (labels.backward v)).trans (congrArg target.val.snd.val (labels.right_inverse v))

def electionFocusTreeTransport (labels : LabelIso V W) (atom : ElectionFocusTreeAtom V) :
    ElectionFocusTreeAtom W :=
  ⟨transportFocusAssembly labels atom.val,by
    obtain ⟨root,onlyRoot⟩ := atom.property
    refine ⟨labels.forward root,?_,?_⟩
    · change Option.map labels.forward (atom.val.val.fst.val (labels.backward (labels.forward root)))=none
      rw [labels.left_inverse,onlyRoot.1]
      rfl
    · intro v absent
      have original : atom.val.val.fst.val (labels.backward v)=none := by
        change Option.map labels.forward (atom.val.val.fst.val (labels.backward v))=none at absent
        cases value : atom.val.val.fst.val (labels.backward v) with
        | none => rfl
        | some a => simp only [value,Option.map_some] at absent; contradiction
      exact (labels.right_inverse v).symm.trans (congrArg labels.forward (onlyRoot.2 _ original))⟩

def electionFocusTreeStep {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (C : Quotient partition.val) :
    ElectionFocusTreeAtom (PartitionBlock partition.val C) →
      ElectionFocusTreeAtom (PartitionBlock partition.val ((equivariantPartitionBlockPermutation partition).forward C)) :=
  electionFocusTreeTransport (equivariantPartitionFiberStep partition C)

abbrev ElectionFocusTreeSection {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :=
  EquivariantSection (equivariantPartitionBlockPermutation partition)
    (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C)) (electionFocusTreeStep partition)

theorem election_focus_SET_ENTIRE_covariance_iff_fixed {permutation : LabelIso V V}
    (vertices : FiniteListing V) (partition : EquivariantSetPartition permutation)
    (atoms : ElectionFocusSetAtoms partition.val) :
    transportFocusAssembly permutation (electionFocusSetCompile vertices ⟨partition.val,atoms⟩)=
      electionFocusSetCompile vertices ⟨partition.val,atoms⟩ ↔
      ∀ C,electionFocusTreeStep partition C (atoms C)=atoms ((equivariantPartitionBlockPermutation partition).forward C) := by
  rw [election_focus_assembly_ENTIRE_transport_iff]
  constructor
  · rintro ⟨focus,direct⟩ C
    apply Subtype.ext
    apply (election_focus_assembly_ENTIRE_transport_iff (equivariantPartitionFiberStep partition C) _ _).mpr
    constructor
    · intro v
      apply option_subtype_map_injective
      change Option.map Subtype.val (Option.map (equivariantPartitionFiberStep partition C).forward
        ((atoms C).val.val.fst.val v))=_
      rw [Option.map_map]
      have whole := focus v.val
      change Option.map permutation.forward (electionFocusSetValue ⟨partition.val,atoms⟩ v.val)=
        electionFocusSetValue ⟨partition.val,atoms⟩ (permutation.forward v.val) at whole
      have sourceCoordinates := (election_focus_SET_ENTIRE_local_coordinates ⟨partition.val,atoms⟩ C v).1
      have targetCoordinates : electionFocusSetValue ⟨partition.val,atoms⟩ (permutation.forward v.val)=
          Option.map Subtype.val ((atoms ((equivariantPartitionBlockPermutation partition).forward C)).val.val.fst.val
            ((equivariantPartitionFiberStep partition C).forward v)) :=
        (election_focus_SET_ENTIRE_local_coordinates ⟨partition.val,atoms⟩ _
          ((equivariantPartitionFiberStep partition C).forward v)).1
      simpa only [Option.map_map,equivariantPartitionFiberStep,Function.comp_def] using
        (congrArg (Option.map permutation.forward) sourceCoordinates.symm).trans (whole.trans targetCoordinates)
    · intro v
      have whole := direct v.val
      change electionFocusSetDirect ⟨partition.val,atoms⟩ v.val=
        electionFocusSetDirect ⟨partition.val,atoms⟩ (permutation.forward v.val) at whole
      exact (election_focus_SET_ENTIRE_local_coordinates ⟨partition.val,atoms⟩ C v).2.symm.trans
        (whole.trans (election_focus_SET_ENTIRE_local_coordinates ⟨partition.val,atoms⟩ _
          ((equivariantPartitionFiberStep partition C).forward v)).2)
  · intro coherent
    constructor
    · intro v
      let C := Quotient.mk partition.val v
      let x : PartitionBlock partition.val C := ⟨v,rfl⟩
      have coordinates :=  (election_focus_assembly_ENTIRE_transport_iff (equivariantPartitionFiberStep partition C)
        (atoms C).val (atoms ((equivariantPartitionBlockPermutation partition).forward C)).val).mp
          (congrArg Subtype.val (coherent C)) |>.1 x
      change Option.map permutation.forward (electionFocusSetValue ⟨partition.val,atoms⟩ v)=
        electionFocusSetValue ⟨partition.val,atoms⟩ (permutation.forward v)
      have sourceCoordinates := (election_focus_SET_ENTIRE_local_coordinates ⟨partition.val,atoms⟩ C x).1
      have targetCoordinates : electionFocusSetValue ⟨partition.val,atoms⟩ (permutation.forward v)=
          Option.map Subtype.val ((atoms ((equivariantPartitionBlockPermutation partition).forward C)).val.val.fst.val
            ((equivariantPartitionFiberStep partition C).forward x)) :=
        (election_focus_SET_ENTIRE_local_coordinates ⟨partition.val,atoms⟩ _
          ((equivariantPartitionFiberStep partition C).forward x)).1
      have projected : Option.map permutation.forward (Option.map Subtype.val ((atoms C).val.val.fst.val x))=
          Option.map Subtype.val ((atoms ((equivariantPartitionBlockPermutation partition).forward C)).val.val.fst.val
            ((equivariantPartitionFiberStep partition C).forward x)) := by
        simpa only [Option.map_map,equivariantPartitionFiberStep,Function.comp_def] using congrArg (Option.map Subtype.val) coordinates
      exact (congrArg (Option.map permutation.forward) sourceCoordinates).trans (projected.trans targetCoordinates.symm)
    · intro v
      let C := Quotient.mk partition.val v
      let x : PartitionBlock partition.val C := ⟨v,rfl⟩
      have coordinates :=  (election_focus_assembly_ENTIRE_transport_iff (equivariantPartitionFiberStep partition C)
        (atoms C).val (atoms ((equivariantPartitionBlockPermutation partition).forward C)).val).mp
          (congrArg Subtype.val (coherent C)) |>.2 x
      exact coordinates

theorem election_focus_owner_ENTIRE_equivariant (vertices : FiniteListing V) (permutation : LabelIso V V)
    (assembly : FocusAssembly V) (fixed : transportFocusAssembly permutation assembly=assembly) (v : V) :
    electionFocusOwner vertices assembly.val.fst (permutation.forward v)=
      permutation.forward (electionFocusOwner vertices assembly.val.fst v) := by
  have focus := (election_focus_assembly_ENTIRE_transport_iff permutation assembly assembly).mp fixed |>.1
  let owner := electionFocusOwner vertices assembly.val.fst v
  have absent : assembly.val.fst.val (permutation.forward owner)=none := by
    exact (focus owner).symm.trans (by rw [election_focus_owner_ENTIRE_absent vertices assembly.val.fst v]; rfl)
  have path : Reach (ForestArc assembly.val.fst) (permutation.forward v) (permutation.forward owner) :=
    reach_map permutation.forward (fun a b edge => by
    change assembly.val.fst.val a=some b at edge
    have value := (focus a).symm
    rw [edge] at value
    change assembly.val.fst.val (permutation.forward a)=some (permutation.forward b)
    simpa only [Option.map_some] using value) (election_focus_owner_ENTIRE_root_path vertices assembly.val.fst v)
  exact (focus_component_iff_root_path vertices assembly.val.fst (permutation.forward owner) absent
    (permutation.forward v)).mpr path

abbrev ElectionFocusSetEquivariantData (permutation : LabelIso V V) :=
  Sigma (fun partition : EquivariantSetPartition permutation => ElectionFocusTreeSection partition)

def electionFocusSetEquivariantUnderlying {permutation : LabelIso V V}
    (data : ElectionFocusSetEquivariantData permutation) : ElectionFocusSetData V :=
  ⟨data.fst.val,data.snd.val⟩

noncomputable def electionFocusSetFixedExtract (vertices : FiniteListing V) (permutation : LabelIso V V)
    (assembly : {assembly : FocusAssembly V // transportFocusAssembly permutation assembly=assembly}) :
    ElectionFocusSetEquivariantData permutation := by
  let data := electionFocusSetExtract vertices assembly.val
  have invariant : ∀ a b,data.partition.r a b ↔
      data.partition.r (permutation.forward a) (permutation.forward b) := by
    intro a b
    change electionFocusOwner vertices assembly.val.val.fst a=electionFocusOwner vertices assembly.val.val.fst b ↔ _
    change _ ↔ electionFocusOwner vertices assembly.val.val.fst (permutation.forward a)=
      electionFocusOwner vertices assembly.val.val.fst (permutation.forward b)
    rw [election_focus_owner_ENTIRE_equivariant vertices permutation assembly.val assembly.property a,
      election_focus_owner_ENTIRE_equivariant vertices permutation assembly.val assembly.property b]
    exact ⟨congrArg permutation.forward, label_iso_injective permutation⟩
  let partition : EquivariantSetPartition permutation := ⟨data.partition,invariant⟩
  refine ⟨partition,data.atoms,?_⟩
  apply (election_focus_SET_ENTIRE_covariance_iff_fixed vertices partition data.atoms).mp
  change transportFocusAssembly permutation (electionFocusSetCompile vertices data)=electionFocusSetCompile vertices data
  rw [election_focus_SET_ENTIRE_compile_extract]
  exact assembly.property

noncomputable def electionFocusSetFixedCompile (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionFocusSetEquivariantData permutation) :
    {assembly : FocusAssembly V // transportFocusAssembly permutation assembly=assembly} :=
  ⟨electionFocusSetCompile vertices (electionFocusSetEquivariantUnderlying data),
    (election_focus_SET_ENTIRE_covariance_iff_fixed vertices data.fst data.snd.val).mpr data.snd.property⟩

theorem election_focus_SET_ENTIRE_equivariant_underlying_injective {permutation : LabelIso V V}
    (first second : ElectionFocusSetEquivariantData permutation)
    (same : electionFocusSetEquivariantUnderlying first=electionFocusSetEquivariantUnderlying second) : first=second := by
  rcases first with ⟨⟨partition,firstInvariant⟩,⟨first,firstCoherent⟩⟩
  rcases second with ⟨⟨other,secondInvariant⟩,⟨second,secondCoherent⟩⟩
  have partitions := congrArg ElectionFocusSetData.partition same
  dsimp only [electionFocusSetEquivariantUnderlying] at partitions
  subst other
  have atoms : first=second := by cases same; rfl
  subst second
  rfl

noncomputable def electionFocusSetFixedLabels (vertices : FiniteListing V) (permutation : LabelIso V V) :
    LabelIso {assembly : FocusAssembly V // transportFocusAssembly permutation assembly=assembly}
      (ElectionFocusSetEquivariantData permutation) where
  forward := electionFocusSetFixedExtract vertices permutation
  backward := electionFocusSetFixedCompile vertices permutation
  left_inverse assembly := Subtype.ext (election_focus_SET_ENTIRE_compile_extract vertices assembly.val)
  right_inverse data := election_focus_SET_ENTIRE_equivariant_underlying_injective _ data
    (election_focus_SET_ENTIRE_extract_compile vertices (electionFocusSetEquivariantUnderlying data))

noncomputable def electionFocusTreeAtomListing (vertices : FiniteListing V) : FiniteListing (ElectionFocusTreeAtom V) :=
  subtypeListing (focusAssemblyListing vertices) _

noncomputable def electionFocusTreeSectionListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    FiniteListing (ElectionFocusTreeSection partition) :=
  equivariantSectionListing (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
    (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C))
    (fun C => electionFocusTreeAtomListing (partitionBlockListing vertices partition.val C)) (electionFocusTreeStep partition)

/-- ENTIRE original fixed focus-forest population: unordered physical
partitions and ALL covariant independent one-root components. -/
theorem election_focus_SET_ENTIRE_original_fixed_partition_sum (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨subtypeListing (focusAssemblyListing vertices)
      (fun assembly => transportFocusAssembly permutation assembly=assembly)⟩ =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        finiteCardinality ⟨electionFocusTreeSectionListing vertices partition⟩)).sum := by
  let listing := sigmaListing (equivariantSetPartitionListing vertices permutation) (electionFocusTreeSectionListing vertices)
  let labels := electionFocusSetFixedLabels vertices permutation
  exact (cardinality_bijection _ ⟨listing⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (cardinality_sigma (equivariantSetPartitionListing vertices permutation)
      (fun partition => ⟨electionFocusTreeSectionListing vertices partition⟩) ⟨listing⟩)


universe z
variable {Z : Type z}

theorem election_focus_tree_transport_ENTIRE_comp (first : LabelIso V W) (second : LabelIso W Z)
    (atom : ElectionFocusTreeAtom V) :
    electionFocusTreeTransport second (electionFocusTreeTransport first atom)=
      electionFocusTreeTransport (first.trans second) atom := by
  apply Subtype.ext
  apply focus_assembly_ext
  · funext v
    change Option.map second.forward (Option.map first.forward
        (atom.val.val.fst.val (first.backward (second.backward v))))=
      Option.map (first.trans second).forward (atom.val.val.fst.val (first.backward (second.backward v)))
    cases atom.val.val.fst.val (first.backward (second.backward v)) <;> rfl
  · rfl

theorem election_focus_tree_transport_ENTIRE_identity (atom : ElectionFocusTreeAtom V) :
    electionFocusTreeTransport (LabelIso.identity V) atom=atom := by
  apply Subtype.ext
  apply focus_assembly_ext
  · funext v
    change Option.map id (atom.val.val.fst.val v)=atom.val.val.fst.val v
    cases atom.val.val.fst.val v <;> rfl
  · rfl

theorem election_focus_tree_transport_ENTIRE_roundtrip (labels : LabelIso V W) (atom : ElectionFocusTreeAtom V) :
    electionFocusTreeTransport labels.symm (electionFocusTreeTransport labels atom)=atom :=
  Subtype.ext (focus_assembly_transport_roundtrip labels atom.val)

theorem election_focus_tree_transport_ENTIRE_injective (labels : LabelIso V W)
    {first second : ElectionFocusTreeAtom V}
    (same : electionFocusTreeTransport labels first=electionFocusTreeTransport labels second) : first=second :=
  (election_focus_tree_transport_ENTIRE_roundtrip labels first).symm.trans
    ((congrArg (electionFocusTreeTransport labels.symm) same).trans
      (election_focus_tree_transport_ENTIRE_roundtrip labels second))

theorem election_focus_tree_transport_ENTIRE_fiber_equality {I : Type u} (fiber : I → Type w)
    {a b : I} (same : a=b) (atom : ElectionFocusTreeAtom (fiber a)) :
    electionFocusTreeTransport (fiberEqualityLabels fiber same) atom=same ▸ atom := by
  cases same
  exact election_focus_tree_transport_ENTIRE_identity atom

abbrev ElectionFocusCycleFiber (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (point : CyclicAtlasVertex (StrongSetBlockCyclePeriod vertices partition)) :=
  ElectionFocusTreeAtom (PartitionBlock partition.val ((strongSetBlockCycleLabels vertices partition).forward point))

noncomputable def electionFocusCycleStep (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :=
  reindexedSectionStep (strongSetBlockCycleLabels vertices partition)
    (cyclicAtlasPermutation (StrongSetBlockCyclePeriod vertices partition)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)))
    (equivariantPartitionBlockPermutation partition)
    (finite_orbit_coordinates_vertex_commutes (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition))
    (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C)) (electionFocusTreeStep partition)

abbrev ElectionFocusCycleSections (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :=
  EquivariantSection
    (cyclicAtlasPermutation (StrongSetBlockCyclePeriod vertices partition)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)))
    (ElectionFocusCycleFiber vertices partition) (electionFocusCycleStep vertices partition)

abbrev ElectionFocusOrbitFamily (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) :=
  EquivariantSection
    (cyclicPermutation (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit))
    (fun k => ElectionFocusCycleFiber vertices partition ⟨orbit, k⟩)
    (fun k => electionFocusCycleStep vertices partition ⟨orbit, k⟩)

noncomputable def electionFocusCycleReindexLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    LabelIso (ElectionFocusTreeSection partition) (ElectionFocusCycleSections vertices partition) :=
  equivariantSectionReindexLabels (strongSetBlockCycleLabels vertices partition)
    (cyclicAtlasPermutation (StrongSetBlockCyclePeriod vertices partition)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)))
    (equivariantPartitionBlockPermutation partition)
    (finite_orbit_coordinates_vertex_commutes (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition))
    (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C)) (electionFocusTreeStep partition)

def electionFocusCycleOrbitLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    LabelIso (ElectionFocusCycleSections vertices partition)
      (∀ orbit : StrongSetBlockOrbit partition, ElectionFocusOrbitFamily vertices partition orbit) where
  forward data orbit := ⟨fun k => data.val ⟨orbit, k⟩, fun k => data.property ⟨orbit, k⟩⟩
  backward families := ⟨fun point => (families point.fst).val point.snd,
    fun point => (families point.fst).property point.snd⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := funext (fun _ => Subtype.ext rfl)

noncomputable def electionFocusOrbitProductLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    LabelIso (ElectionFocusTreeSection partition)
      (∀ orbit : StrongSetBlockOrbit partition, ElectionFocusOrbitFamily vertices partition orbit) :=
  (electionFocusCycleReindexLabels vertices partition).trans (electionFocusCycleOrbitLabels vertices partition)

noncomputable def electionFocusOrbitFamilyListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) : FiniteListing (ElectionFocusOrbitFamily vertices partition orbit) :=
  equivariantSectionListing (finListing (StrongSetBlockCyclePeriod vertices partition orbit))
    (cyclicPermutation (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit))
    (fun k => ElectionFocusCycleFiber vertices partition ⟨orbit, k⟩)
    (fun k => electionFocusTreeAtomListing
      (partitionBlockListing vertices partition.val ((strongSetBlockCycleLabels vertices partition).forward ⟨orbit, k⟩)))
    (fun k => electionFocusCycleStep vertices partition ⟨orbit, k⟩)

theorem election_focus_SET_ENTIRE_whole_orbit_product (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    finiteCardinality ⟨electionFocusTreeSectionListing vertices partition⟩ =
      ((equivariantPartitionBlockOrbitListing vertices partition).elements.map (fun orbit =>
        finiteCardinality ⟨electionFocusOrbitFamilyListing vertices partition orbit⟩)).prod := by
  let indices := equivariantPartitionBlockOrbitListing vertices partition
  let fibers := electionFocusOrbitFamilyListing vertices partition
  let labels := electionFocusOrbitProductLabels vertices partition
  exact (cardinality_bijection _ ⟨generalPiListing indices fibers⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse).trans
      (cardinality_pi_general indices (fun orbit => ⟨fibers orbit⟩) ⟨generalPiListing indices fibers⟩)

theorem election_focus_SET_ENTIRE_actual_orbit_step (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) (k : Fin (StrongSetBlockCyclePeriod vertices partition orbit))
    (atom : ElectionFocusCycleFiber vertices partition ⟨orbit, k⟩) :
    electionFocusTreeTransport (strongSetOrbitPhysicalStep vertices partition orbit k) atom =
      electionFocusCycleStep vertices partition ⟨orbit, k⟩ atom := by
  let step := equivariantPartitionFiberStep partition
    ((strongSetBlockCycleLabels vertices partition).forward ⟨orbit, k⟩)
  let equality := (finite_orbit_coordinates_vertex_commutes (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition) ⟨orbit, k⟩).symm
  exact (election_focus_tree_transport_ENTIRE_comp step (fiberEqualityLabels (PartitionBlock partition.val) equality) atom).symm.trans
    (election_focus_tree_transport_ENTIRE_fiber_equality (PartitionBlock partition.val) equality (electionFocusTreeTransport step atom))

abbrev ElectionCyclicFocusSequence (returnMap : LabelIso V V) (period : Nat) (positive : 0 < period) :=
  {atoms : Fin period → ElectionFocusTreeAtom V //
    (∀ k, k.val + 1 < period → atoms ((cyclicPermutation period positive).forward k) = atoms k) ∧
    (∀ k, k.val + 1 = period → atoms ((cyclicPermutation period positive).forward k) = electionFocusTreeTransport returnMap (atoms k))}

abbrev ElectionFocusReturnFixed (returnMap : LabelIso V V) :=
  {atom : ElectionFocusTreeAtom V // electionFocusTreeTransport returnMap atom = atom}

theorem election_cyclic_focus_ENTIRE_sequence_constant (returnMap : LabelIso V V) (period : Nat)
    (positive : 0 < period) (sequence : ElectionCyclicFocusSequence returnMap period positive) (k : Fin period) :
    sequence.val k = sequence.val ⟨0, positive⟩ := by
  have all : ∀ n, ∀ bound : n < period, sequence.val ⟨n, bound⟩ = sequence.val ⟨0, positive⟩ := by
    intro n
    induction n with
    | zero => intro bound; rfl
    | succ n ih =>
      intro bound
      let previous : Fin period := ⟨n, by omega⟩
      have next : (cyclicPermutation period positive).forward previous = (⟨n + 1, bound⟩ : Fin period) := by
        apply Fin.ext
        rw [cyclic_permutation_value, Nat.mod_eq_of_lt bound]
      have same := sequence.property.1 previous bound
      rw [next] at same
      exact same.trans (ih previous.isLt)
  exact all k.val k.isLt

theorem election_cyclic_focus_ENTIRE_sequence_return_fixed (returnMap : LabelIso V V) (period : Nat)
    (positive : 0 < period) (sequence : ElectionCyclicFocusSequence returnMap period positive) :
    electionFocusTreeTransport returnMap (sequence.val ⟨0, positive⟩) = sequence.val ⟨0, positive⟩ := by
  let last : Fin period := ⟨period - 1, by omega⟩
  have final : last.val + 1 = period := by dsimp [last]; omega
  have next : (cyclicPermutation period positive).forward last = (⟨0, positive⟩ : Fin period) := by
    apply Fin.ext
    rw [cyclic_permutation_value, final, Nat.mod_self]
  have wrap := sequence.property.2 last final
  rw [next, election_cyclic_focus_ENTIRE_sequence_constant returnMap period positive sequence last] at wrap
  exact wrap.symm

def electionCyclicFocusSequenceLabels (returnMap : LabelIso V V) (period : Nat) (positive : 0 < period) :
    LabelIso (ElectionCyclicFocusSequence returnMap period positive) (ElectionFocusReturnFixed returnMap) where
  forward sequence := ⟨sequence.val ⟨0, positive⟩, election_cyclic_focus_ENTIRE_sequence_return_fixed returnMap period positive sequence⟩
  backward atom := ⟨fun _ => atom.val, (fun _ _ => rfl), (fun _ _ => atom.property.symm)⟩
  left_inverse sequence := Subtype.ext (funext (fun k =>
    (election_cyclic_focus_ENTIRE_sequence_constant returnMap period positive sequence k).symm))
  right_inverse _ := Subtype.ext rfl

noncomputable def electionFocusOrbitToSequence (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) (family : ElectionFocusOrbitFamily vertices partition orbit) :
    ElectionCyclicFocusSequence (strongSetOrbitReturn vertices partition orbit)
      (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit) := by
  let sequence := fun k => electionFocusTreeTransport (strongSetOrbitChart vertices partition orbit k).symm (family.val k)
  have back k : electionFocusTreeTransport (strongSetOrbitChart vertices partition orbit k) (sequence k) = family.val k :=
    election_focus_tree_transport_ENTIRE_roundtrip (strongSetOrbitChart vertices partition orbit k).symm (family.val k)
  have step k : electionFocusTreeTransport (strongSetOrbitPhysicalStep vertices partition orbit k) (family.val k) =
      family.val ((cyclicPermutation (StrongSetBlockCyclePeriod vertices partition orbit)
        (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit)).forward k) :=
    (election_focus_SET_ENTIRE_actual_orbit_step vertices partition orbit k (family.val k)).trans (family.property k)
  refine ⟨sequence, ?_, ?_⟩
  · intro k beforeLast
    let next := (cyclicPermutation (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit)).forward k
    apply election_focus_tree_transport_ENTIRE_injective (strongSetOrbitChart vertices partition orbit next)
    calc
      electionFocusTreeTransport (strongSetOrbitChart vertices partition orbit next) (sequence next) = family.val next := back next
      _ = electionFocusTreeTransport (strongSetOrbitPhysicalStep vertices partition orbit k) (family.val k) := (step k).symm
      _ = electionFocusTreeTransport (strongSetOrbitPhysicalStep vertices partition orbit k)
          (electionFocusTreeTransport (strongSetOrbitChart vertices partition orbit k) (sequence k)) := congrArg _ (back k).symm
      _ = _ := by rw [election_focus_tree_transport_ENTIRE_comp, strong_set_orbit_chart_next vertices partition orbit k beforeLast]
  · intro k last
    let next := (cyclicPermutation (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit)).forward k
    apply election_focus_tree_transport_ENTIRE_injective (strongSetOrbitChart vertices partition orbit next)
    calc
      electionFocusTreeTransport (strongSetOrbitChart vertices partition orbit next) (sequence next) = family.val next := back next
      _ = electionFocusTreeTransport (strongSetOrbitPhysicalStep vertices partition orbit k) (family.val k) := (step k).symm
      _ = electionFocusTreeTransport (strongSetOrbitPhysicalStep vertices partition orbit k)
          (electionFocusTreeTransport (strongSetOrbitChart vertices partition orbit k) (sequence k)) := congrArg _ (back k).symm
      _ = _ := by rw [election_focus_tree_transport_ENTIRE_comp, strong_set_orbit_chart_wrap vertices partition orbit k last,
        ← election_focus_tree_transport_ENTIRE_comp]

noncomputable def electionFocusOrbitFromSequence (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition)
    (sequence : ElectionCyclicFocusSequence (strongSetOrbitReturn vertices partition orbit)
      (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit)) :
    ElectionFocusOrbitFamily vertices partition orbit := by
  refine ⟨fun k => electionFocusTreeTransport (strongSetOrbitChart vertices partition orbit k) (sequence.val k), ?_⟩
  intro k
  refine (election_focus_SET_ENTIRE_actual_orbit_step vertices partition orbit k
    (electionFocusTreeTransport (strongSetOrbitChart vertices partition orbit k) (sequence.val k))).symm.trans ?_
  rw [election_focus_tree_transport_ENTIRE_comp]
  by_cases beforeLast : k.val + 1 < StrongSetBlockCyclePeriod vertices partition orbit
  · rw [strong_set_orbit_chart_next vertices partition orbit k beforeLast]
    exact congrArg _ (sequence.property.1 k beforeLast).symm
  · have last : k.val + 1 = StrongSetBlockCyclePeriod vertices partition orbit := by have bound := k.isLt; omega
    rw [strong_set_orbit_chart_wrap vertices partition orbit k last, ← election_focus_tree_transport_ENTIRE_comp]
    exact congrArg _ (sequence.property.2 k last).symm

theorem election_focus_orbit_ENTIRE_sequence_roundtrip (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) (family : ElectionFocusOrbitFamily vertices partition orbit) :
    electionFocusOrbitFromSequence vertices partition orbit (electionFocusOrbitToSequence vertices partition orbit family) = family := by
  apply Subtype.ext
  funext k
  exact election_focus_tree_transport_ENTIRE_roundtrip (strongSetOrbitChart vertices partition orbit k).symm (family.val k)

theorem election_focus_sequence_ENTIRE_orbit_roundtrip (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition)
    (sequence : ElectionCyclicFocusSequence (strongSetOrbitReturn vertices partition orbit)
      (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit)) :
    electionFocusOrbitToSequence vertices partition orbit (electionFocusOrbitFromSequence vertices partition orbit sequence) = sequence := by
  apply Subtype.ext
  funext k
  exact election_focus_tree_transport_ENTIRE_roundtrip (strongSetOrbitChart vertices partition orbit k) (sequence.val k)

noncomputable def electionFocusOrbitSequenceLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) :
    LabelIso (ElectionFocusOrbitFamily vertices partition orbit)
      (ElectionCyclicFocusSequence (strongSetOrbitReturn vertices partition orbit)
        (StrongSetBlockCyclePeriod vertices partition orbit)
        (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit)) where
  forward := electionFocusOrbitToSequence vertices partition orbit
  backward := electionFocusOrbitFromSequence vertices partition orbit
  left_inverse := election_focus_orbit_ENTIRE_sequence_roundtrip vertices partition orbit
  right_inverse := election_focus_sequence_ENTIRE_orbit_roundtrip vertices partition orbit

noncomputable def electionFocusOrbitMonodromyLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) :
    LabelIso (ElectionFocusOrbitFamily vertices partition orbit)
      (ElectionFocusReturnFixed (strongSetOrbitReturn vertices partition orbit)) :=
  (electionFocusOrbitSequenceLabels vertices partition orbit).trans
    (electionCyclicFocusSequenceLabels (strongSetOrbitReturn vertices partition orbit)
      (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit))


noncomputable def electionFocusReturnFixedListing (vertices : FiniteListing V) (returnMap : LabelIso V V) :
    FiniteListing (ElectionFocusReturnFixed returnMap) :=
  subtypeListing (electionFocusTreeAtomListing vertices) _

/-- The full SET product uses each ACTUAL nonempty physical component
orbit and its full-return permutation, including nontrivial component cycles. -/
theorem election_focus_SET_ENTIRE_original_fixed_return_product (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨subtypeListing (focusAssemblyListing vertices)
      (fun assembly => transportFocusAssembly permutation assembly=assembly)⟩ =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        ((equivariantPartitionBlockOrbitListing vertices partition).elements.map (fun orbit =>
          finiteCardinality ⟨electionFocusReturnFixedListing
            (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
            (strongSetOrbitReturn vertices partition orbit)⟩)).prod)).sum := by
  refine (election_focus_SET_ENTIRE_original_fixed_partition_sum vertices permutation).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  refine (election_focus_SET_ENTIRE_whole_orbit_product vertices partition).trans ?_
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  let labels := electionFocusOrbitMonodromyLabels vertices partition orbit
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse


/-- The independent rooted-tree constructor retains the physical root,
ALL parent edges and every permitted branch/direct choice. -/
abbrev ElectionDecoratedFocusTree (V : Type u) :=
  Sigma (fun root : V => Sigma (fun tree : RootedParentTree V root => TreeDirectSet tree))

noncomputable def electionDecoratedFocusTreeCompile (vertices : FiniteListing V)
    (data : ElectionDecoratedFocusTree V) : ElectionFocusTreeAtom V :=
  ⟨focusAssemblyFromPair vertices ⟨treeRootFocus data.snd.fst,treeFocusDirect data.snd.fst data.snd.snd⟩,
    data.fst,tree_root_focus_only_root data.snd.fst⟩

noncomputable def electionDecoratedFocusTreeExtract (vertices : FiniteListing V)
    (atom : ElectionFocusTreeAtom V) : ElectionDecoratedFocusTree V := by
  let root := Classical.choose atom.property
  have onlyRoot := Classical.choose_spec atom.property
  let tree := onlyRootFocusTree vertices atom.val.val.fst root onlyRoot
  refine ⟨root,tree,atom.val.val.snd.val,?_⟩
  intro v
  rcases atom.val.val.snd.property v with direct | branch
  · exact Or.inl direct
  · apply Or.inr
    apply (tree_root_focus_branch tree v).mp
    have recovered : treeRootFocus tree=atom.val.val.fst :=
      only_root_focus_tree_inverse vertices atom.val.val.fst root onlyRoot
    exact recovered.symm ▸ branch

theorem election_decorated_focus_tree_ENTIRE_compile_extract (vertices : FiniteListing V) (atom : ElectionFocusTreeAtom V) :
    electionDecoratedFocusTreeCompile vertices (electionDecoratedFocusTreeExtract vertices atom)=atom := by
  apply Subtype.ext
  apply focus_assembly_ext
  · exact congrArg Subtype.val (only_root_focus_tree_inverse vertices atom.val.val.fst
      (Classical.choose atom.property) (Classical.choose_spec atom.property))
  · rfl

theorem election_decorated_focus_tree_ENTIRE_compile_injective (vertices : FiniteListing V)
    (first second : ElectionDecoratedFocusTree V)
    (same : electionDecoratedFocusTreeCompile vertices first=electionDecoratedFocusTreeCompile vertices second) : first=second := by
  rcases first with ⟨root,tree,direct⟩
  rcases second with ⟨other,second,secondDirect⟩
  have forests : treeRootFocus tree=treeRootFocus second :=
    congrArg (fun atom : ElectionFocusTreeAtom V => atom.val.val.fst) same
  have roots : root=other := (tree_root_focus_only_root second).2 root
    (forests ▸ (tree_root_focus_only_root tree).1)
  subst other
  have trees : tree=second := by
    apply rooted_parent_tree_ext
    exact (parent_focus_total_parent (treeParentForest tree)).symm.trans
      ((congrArg focusTotalParent forests).trans (parent_focus_total_parent (treeParentForest second)))
  subst second
  have directs : direct=secondDirect :=
    Subtype.ext (congrArg (fun atom : ElectionFocusTreeAtom V => atom.val.val.snd.val) same)
  subst secondDirect
  rfl

noncomputable def electionDecoratedFocusTreeLabels (vertices : FiniteListing V) :
    LabelIso (ElectionDecoratedFocusTree V) (ElectionFocusTreeAtom V) where
  forward := electionDecoratedFocusTreeCompile vertices
  backward := electionDecoratedFocusTreeExtract vertices
  left_inverse data := election_decorated_focus_tree_ENTIRE_compile_injective vertices _ data
    (election_decorated_focus_tree_ENTIRE_compile_extract vertices (electionDecoratedFocusTreeCompile vertices data))
  right_inverse := election_decorated_focus_tree_ENTIRE_compile_extract vertices

/-- Independent action on the actual root, parent function and direct bits. -/
def electionDecoratedFocusTreeTransport (labels : LabelIso V W) (data : ElectionDecoratedFocusTree V) :
    ElectionDecoratedFocusTree W :=
  ⟨labels.forward data.fst,transportParentTree labels data.snd.fst,transportTreeDirect labels data.snd.fst data.snd.snd⟩

theorem election_decorated_focus_tree_ENTIRE_compile_natural (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (data : ElectionDecoratedFocusTree V) :
    electionDecoratedFocusTreeCompile target (electionDecoratedFocusTreeTransport labels data)=
      electionFocusTreeTransport labels (electionDecoratedFocusTreeCompile source data) := by
  classical
  apply Subtype.ext
  apply focus_assembly_ext
  · funext v
    change (@ite (Option W) (v ≠ labels.forward data.fst) (Classical.propDecidable _)
      (some (labels.forward (data.snd.fst.parent (labels.backward v)))) none)=
      Option.map labels.forward (@ite (Option V) (labels.backward v ≠ data.fst) (Classical.propDecidable _)
        (some (data.snd.fst.parent (labels.backward v))) none)
    have roots : v=labels.forward data.fst ↔ labels.backward v=data.fst :=
      ⟨fun same => (congrArg labels.backward same).trans (labels.left_inverse data.fst),
        fun same => (labels.right_inverse v).symm.trans (congrArg labels.forward same)⟩
    by_cases same : labels.backward v=data.fst
    · rw [ite_eq_right (fun different => different (roots.mpr same)),ite_eq_right (fun different => different same)]
      rfl
    · have different : v ≠ labels.forward data.fst := fun equal => same (roots.mp equal)
      rw [ite_eq_left different,ite_eq_left same]
      rfl
  · rfl

theorem election_decorated_focus_tree_ENTIRE_extract_natural (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (atom : ElectionFocusTreeAtom V) :
    electionDecoratedFocusTreeExtract target (electionFocusTreeTransport labels atom)=
      electionDecoratedFocusTreeTransport labels (electionDecoratedFocusTreeExtract source atom) := by
  apply election_decorated_focus_tree_ENTIRE_compile_injective target
  exact (election_decorated_focus_tree_ENTIRE_compile_extract target (electionFocusTreeTransport labels atom)).trans
    ((congrArg (electionFocusTreeTransport labels) (election_decorated_focus_tree_ENTIRE_compile_extract source atom).symm).trans
      (election_decorated_focus_tree_ENTIRE_compile_natural source target labels
        (electionDecoratedFocusTreeExtract source atom)).symm)

noncomputable def electionDecoratedFocusTreeListing (vertices : FiniteListing V) :
    FiniteListing (ElectionDecoratedFocusTree V) :=
  sigmaListing vertices (fun root => sigmaListing (rootedParentTreeListing vertices root) (treeDirectListing vertices))

/-- The new SET atoms are EXACTLY the original positively constructed
rooted parent trees with their complete direct choices. -/
theorem election_decorated_focus_tree_ENTIRE_original_atom_count (vertices : FiniteListing V) :
    finiteCardinality ⟨electionFocusTreeAtomListing vertices⟩=FocusTreeNumber vertices.elements.length := by
  let labels := electionDecoratedFocusTreeLabels vertices
  have codeCount := cardinality_bijection ⟨electionDecoratedFocusTreeListing vertices⟩
    ⟨electionFocusTreeAtomListing vertices⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  refine codeCount.symm.trans ?_
  have outer := cardinality_sigma vertices
    (fun root => ⟨sigmaListing (rootedParentTreeListing vertices root) (treeDirectListing vertices)⟩)
    ⟨electionDecoratedFocusTreeListing vertices⟩
  refine outer.trans (Eq.trans ?_ (weighted_focus_tree_root_sum vertices))
  apply congrArg List.sum
  apply List.map_congr_left
  intro root _
  exact cardinality_sigma (rootedParentTreeListing vertices root)
    (fun tree => ⟨treeDirectListing vertices tree⟩) _

noncomputable def electionDecoratedFocusTreeFixedLabels (vertices : FiniteListing V) (permutation : LabelIso V V) :
    LabelIso {data : ElectionDecoratedFocusTree V // electionDecoratedFocusTreeTransport permutation data=data}
      (ElectionFocusReturnFixed permutation) :=
  restrictedLabelIso (electionDecoratedFocusTreeLabels vertices) _ _ (fun data => by
    constructor
    · intro same
      exact (election_decorated_focus_tree_ENTIRE_compile_natural vertices vertices permutation data).symm.trans
        (congrArg (electionDecoratedFocusTreeCompile vertices) same)
    · intro same
      apply election_decorated_focus_tree_ENTIRE_compile_injective vertices
      exact (election_decorated_focus_tree_ENTIRE_compile_natural vertices vertices permutation data).trans same)

/-- WHOLE original fixed forest count with independent positive tree
constructor fibers, under each ACTUAL physical return action. Isomorphic
components may be permuted; every partition/orbit occurs exactly once. -/
theorem election_focus_SET_ENTIRE_original_fixed_decorated_tree_return_product
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨subtypeListing (focusAssemblyListing vertices)
      (fun assembly => transportFocusAssembly permutation assembly=assembly)⟩ =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        ((equivariantPartitionBlockOrbitListing vertices partition).elements.map (fun orbit =>
          finiteCardinality ⟨subtypeListing
            (electionDecoratedFocusTreeListing (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit)))
            (fun data => electionDecoratedFocusTreeTransport (strongSetOrbitReturn vertices partition orbit) data=data)⟩)).prod)).sum := by
  refine (election_focus_SET_ENTIRE_original_fixed_return_product vertices permutation).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  let labels := electionDecoratedFocusTreeFixedLabels
    (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
    (strongSetOrbitReturn vertices partition orbit)
  exact (cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u w
variable {V : Type u} {W : Type w}

def electionFocusTreeTransportLabels (labels : LabelIso V W) :
    LabelIso (ElectionFocusTreeAtom V) (ElectionFocusTreeAtom W) where
  forward := electionFocusTreeTransport labels
  backward := electionFocusTreeTransport labels.symm
  left_inverse := election_focus_tree_transport_ENTIRE_roundtrip labels
  right_inverse := election_focus_tree_transport_ENTIRE_roundtrip labels.symm

def electionFocusReturnTransport (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (atom : ElectionFocusReturnFixed first) : ElectionFocusReturnFixed second :=
  ⟨electionFocusTreeTransport labels atom.val,by
    have actions : labels.trans second=first.trans labels := label_iso_ext (fun v => (commutes v).symm)
    calc
      electionFocusTreeTransport second (electionFocusTreeTransport labels atom.val) =
          electionFocusTreeTransport (labels.trans second) atom.val := election_focus_tree_transport_ENTIRE_comp labels second atom.val
      _ = electionFocusTreeTransport (first.trans labels) atom.val := congrArg (fun action => electionFocusTreeTransport action atom.val) actions
      _ = electionFocusTreeTransport labels (electionFocusTreeTransport first atom.val) :=
        (election_focus_tree_transport_ENTIRE_comp first labels atom.val).symm
      _ = electionFocusTreeTransport labels atom.val := congrArg (electionFocusTreeTransport labels) atom.property⟩

def electionFocusReturnRelabelLabels (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) :
    LabelIso (ElectionFocusReturnFixed first) (ElectionFocusReturnFixed second) where
  forward := electionFocusReturnTransport labels first second commutes
  backward := electionFocusReturnTransport labels.symm second first (conjugate_backward_commutes labels first second commutes)
  left_inverse atom := Subtype.ext (election_focus_tree_transport_ENTIRE_roundtrip labels atom.val)
  right_inverse atom := Subtype.ext (election_focus_tree_transport_ENTIRE_roundtrip labels.symm atom.val)

theorem election_focus_return_ENTIRE_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) :
    finiteCardinality ⟨electionFocusReturnFixedListing source first⟩=
      finiteCardinality ⟨electionFocusReturnFixedListing target second⟩ := by
  let iso := electionFocusReturnRelabelLabels labels first second commutes
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

theorem election_focus_return_ENTIRE_count_same_inventory (source : FiniteListing V) (target : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W)
    (same : PermutationOrbitInventory source first=PermutationOrbitInventory target second) :
    finiteCardinality ⟨electionFocusReturnFixedListing source first⟩=
      finiteCardinality ⟨electionFocusReturnFixedListing target second⟩ :=
  election_focus_return_ENTIRE_count_relabel source target (actualCycleInventoryConjugacy source target first second same)
    first second (actual_cycle_inventory_conjugacy_commutes source target first second same)

noncomputable def electionNumericFocusTreeFixedNumber (profile : NumericCycleProfile) : Nat :=
  finiteCardinality ⟨electionFocusReturnFixedListing (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile)⟩

theorem election_numeric_focus_tree_ENTIRE_original_count_model (vertices : FiniteListing V) (permutation : LabelIso V V)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    finiteCardinality ⟨electionFocusReturnFixedListing vertices permutation⟩=electionNumericFocusTreeFixedNumber profile :=
  election_focus_return_ENTIRE_count_same_inventory vertices (numericCycleProfileVertexListing profile)
    permutation (numericCycleProfilePermutation profile)
    (same.trans (numeric_cycle_profile_permutation_inventory profile).symm)

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal

abbrev ElectionCyclicAssignedFocusFamily {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) :=
  {atoms : (k : Fin (length + 1)) → ElectionFocusTreeAtom (AssignmentRegion assignment k) //
    ∀ k, electionFocusTreeTransport (assignmentRegionStep assignment k) (atoms k) = atoms (k + 1)}

def electionCyclicAssignedFocusToSequence {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (family : ElectionCyclicAssignedFocusFamily assignment) :
    ElectionCyclicFocusSequence (assignmentReturnPermutation assignment) (length + 1) (Nat.zero_lt_succ length) := by
  let sequence := fun k => electionFocusTreeTransport (assignmentRegionChart assignment k).symm (family.val k)
  have back k : electionFocusTreeTransport (assignmentRegionChart assignment k) (sequence k) = family.val k :=
    election_focus_tree_transport_ENTIRE_roundtrip (assignmentRegionChart assignment k).symm (family.val k)
  refine ⟨sequence, ?_, ?_⟩
  · intro k beforeLast
    apply election_focus_tree_transport_ENTIRE_injective (assignmentRegionChart assignment (k + 1))
    calc
      _ = family.val (k + 1) := back (k + 1)
      _ = electionFocusTreeTransport (assignmentRegionStep assignment k) (family.val k) := (family.property k).symm
      _ = electionFocusTreeTransport (assignmentRegionStep assignment k)
          (electionFocusTreeTransport (assignmentRegionChart assignment k) (sequence k)) := congrArg _ (back k).symm
      _ = _ := by rw [election_focus_tree_transport_ENTIRE_comp, assignment_region_chart_next assignment k (by omega)]
  · intro k last
    apply election_focus_tree_transport_ENTIRE_injective (assignmentRegionChart assignment (k + 1))
    calc
      _ = family.val (k + 1) := back (k + 1)
      _ = electionFocusTreeTransport (assignmentRegionStep assignment k) (family.val k) := (family.property k).symm
      _ = electionFocusTreeTransport (assignmentRegionStep assignment k)
          (electionFocusTreeTransport (assignmentRegionChart assignment k) (sequence k)) := congrArg _ (back k).symm
      _ = _ := by rw [election_focus_tree_transport_ENTIRE_comp, assignment_region_chart_wrap assignment k (by omega),
        ← election_focus_tree_transport_ENTIRE_comp]

def electionCyclicAssignedFocusFromSequence {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes)
    (sequence : ElectionCyclicFocusSequence (assignmentReturnPermutation assignment) (length + 1) (Nat.zero_lt_succ length)) :
    ElectionCyclicAssignedFocusFamily assignment := by
  refine ⟨fun k => electionFocusTreeTransport (assignmentRegionChart assignment k) (sequence.val k), ?_⟩
  intro k
  rw [election_focus_tree_transport_ENTIRE_comp]
  by_cases beforeLast : k.val < length
  · rw [assignment_region_chart_next assignment k beforeLast]
    exact congrArg _ (sequence.property.1 k (by omega)).symm
  · have last : k.val = length := by have bound := k.isLt; omega
    rw [assignment_region_chart_wrap assignment k last, ← election_focus_tree_transport_ENTIRE_comp]
    exact congrArg _ (sequence.property.2 k (by omega)).symm

theorem election_cyclic_assigned_focus_ENTIRE_family_roundtrip {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (family : ElectionCyclicAssignedFocusFamily assignment) :
    electionCyclicAssignedFocusFromSequence assignment (electionCyclicAssignedFocusToSequence assignment family) = family := by
  apply Subtype.ext
  funext k
  exact election_focus_tree_transport_ENTIRE_roundtrip (assignmentRegionChart assignment k).symm (family.val k)

theorem election_cyclic_assigned_focus_ENTIRE_sequence_roundtrip {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes)
    (sequence : ElectionCyclicFocusSequence (assignmentReturnPermutation assignment) (length + 1) (Nat.zero_lt_succ length)) :
    electionCyclicAssignedFocusToSequence assignment (electionCyclicAssignedFocusFromSequence assignment sequence) = sequence := by
  apply Subtype.ext
  funext k
  exact election_focus_tree_transport_ENTIRE_roundtrip (assignmentRegionChart assignment k) (sequence.val k)

def electionCyclicAssignedFocusSequenceLabels {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) :
    LabelIso (ElectionCyclicAssignedFocusFamily assignment)
      (ElectionCyclicFocusSequence (assignmentReturnPermutation assignment) (length + 1) (Nat.zero_lt_succ length)) where
  forward := electionCyclicAssignedFocusToSequence assignment
  backward := electionCyclicAssignedFocusFromSequence assignment
  left_inverse := election_cyclic_assigned_focus_ENTIRE_family_roundtrip assignment
  right_inverse := election_cyclic_assigned_focus_ENTIRE_sequence_roundtrip assignment

def electionCyclicAssignedFocusReturnLabels {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) :
    LabelIso (ElectionCyclicAssignedFocusFamily assignment)
      (ElectionFocusReturnFixed (assignmentReturnPermutation assignment)) :=
  (electionCyclicAssignedFocusSequenceLabels assignment).trans
    (electionCyclicFocusSequenceLabels (assignmentReturnPermutation assignment) (length + 1) (Nat.zero_lt_succ length))

noncomputable def electionCyclicAssignedFocusFamilyListing {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) : FiniteListing (ElectionCyclicAssignedFocusFamily assignment) :=
  listingViaLabels (electionCyclicAssignedFocusReturnLabels assignment)
    (electionFocusReturnFixedListing (assignmentZeroRegionListing assignment) (assignmentReturnPermutation assignment))

theorem election_cyclic_assigned_focus_ENTIRE_family_count {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) :
    finiteCardinality ⟨electionCyclicAssignedFocusFamilyListing assignment⟩ =
      finiteCardinality ⟨electionFocusReturnFixedListing (returnCycleVertexListing sizes) (returnCyclePermutation sizes)⟩ := by
  let labels := electionCyclicAssignedFocusReturnLabels assignment
  exact (cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (election_focus_return_ENTIRE_count_relabel (assignmentZeroRegionListing assignment) (returnCycleVertexListing sizes)
      (assignmentBlockLabels assignment).symm (assignmentReturnPermutation assignment) (returnCyclePermutation sizes)
      (conjugate_backward_commutes (assignmentBlockLabels assignment) (returnCyclePermutation sizes)
        (assignmentReturnPermutation assignment) (assignment_block_return_commutes assignment)))

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

abbrev ElectionAssignedFocusFamily {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) :=
  {atoms : (k : Fin (length + 1)) → ElectionFocusTreeAtom (OrbitAssignedRegion assignment k) //
    ∀ k, electionFocusTreeTransport (orbitAssignedStep assignment k) (atoms k) = atoms (k + 1)}

def electionRelabelAssignedFocusFamily (labels : LabelIso V W)
    {first : LabelIso V V} {second : LabelIso W W} {length : Nat} {anchor : V} {targetAnchor : W}
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (sourceAssignment : OrbitRegionAssignment first length anchor)
    (targetAssignment : OrbitRegionAssignment second length targetAnchor)
    (positions : ∀ v, targetAssignment.val (labels.forward v) = sourceAssignment.val v)
    (family : ElectionAssignedFocusFamily sourceAssignment) : ElectionAssignedFocusFamily targetAssignment := by
  refine ⟨fun k => electionFocusTreeTransport (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions k)
    (family.val k), ?_⟩
  intro k
  rw [election_focus_tree_transport_ENTIRE_comp, orbit_assignment_fiber_step_commutes labels commutes,
    ← election_focus_tree_transport_ENTIRE_comp, family.property k]

def electionAssignedFocusFamilyRelabelLabels (labels : LabelIso V W)
    {first : LabelIso V V} {second : LabelIso W W} {length : Nat} {anchor : V} {targetAnchor : W}
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (sourceAssignment : OrbitRegionAssignment first length anchor)
    (targetAssignment : OrbitRegionAssignment second length targetAnchor)
    (positions : ∀ v, targetAssignment.val (labels.forward v) = sourceAssignment.val v) :
    LabelIso (ElectionAssignedFocusFamily sourceAssignment) (ElectionAssignedFocusFamily targetAssignment) where
  forward := electionRelabelAssignedFocusFamily labels commutes sourceAssignment targetAssignment positions
  backward := electionRelabelAssignedFocusFamily labels.symm (conjugate_backward_commutes labels first second commutes)
    targetAssignment sourceAssignment (fun w => (positions (labels.backward w)).symm.trans
      (congrArg targetAssignment.val (labels.right_inverse w)))
  left_inverse family := Subtype.ext (funext (fun k => election_focus_tree_transport_ENTIRE_roundtrip
    (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions k) (family.val k)))
  right_inverse family := Subtype.ext (funext (fun k => election_focus_tree_transport_ENTIRE_roundtrip
    (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions k).symm (family.val k)))

noncomputable def electionAssignedFocusFamilyListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) :
    FiniteListing (ElectionAssignedFocusFamily assignment) :=
  subtypeListing (generalPiListing (finListing (length + 1))
    (fun k => electionFocusTreeAtomListing (orbitAssignedRegionListing vertices assignment k))) _

noncomputable def electionAtlasAssignedFocusLabels {slots : Nat}
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (assignment : OrbitRegionAssignment permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0)))
    :
    LabelIso (ElectionAssignedFocusFamily assignment)
      (ElectionCyclicAssignedFocusFamily ((cycleAtlasAssignmentLabels permutation length sizes atlas).forward assignment)) :=
  electionAssignedFocusFamilyRelabelLabels atlas.labels atlas.commutes assignment
    ((cycleAtlasAssignmentLabels permutation length sizes atlas).forward assignment)
    (fun v => congrArg assignment.val (atlas.labels.left_inverse v))

theorem election_atlas_assigned_focus_ENTIRE_family_count {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (assignment : OrbitRegionAssignment permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0)))
    :
    finiteCardinality ⟨electionAssignedFocusFamilyListing vertices assignment⟩ =
      finiteCardinality ⟨electionFocusReturnFixedListing (returnCycleVertexListing sizes) (returnCyclePermutation sizes)⟩ := by
  let labels := electionAtlasAssignedFocusLabels permutation length sizes atlas assignment
  exact (cardinality_bijection _ ⟨electionCyclicAssignedFocusFamilyListing
    ((cycleAtlasAssignmentLabels permutation length sizes atlas).forward assignment)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (election_cyclic_assigned_focus_ENTIRE_family_count _)

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal

universe u w z
variable {I : Type u} {J : Type w} {V : Type z}

theorem election_focus_atom_ENTIRE_reindex_steps_commute (indices : LabelIso I J)
    (first : LabelIso I I) (second : LabelIso J J)
    (commutes : ∀ i, indices.forward (first.forward i) = second.forward (indices.forward i))
    (source : I → Type z) (destination : J → Type z)
    (sourceStep : ∀ i, LabelIso (source i) (source (first.forward i)))
    (destinationStep : ∀ j, LabelIso (destination j) (destination (second.forward j)))
    (labels : ∀ i, LabelIso (source i) (destination (indices.forward i)))
    (naturality : ∀ i, ((labels i).trans (destinationStep (indices.forward i))).trans
        (fiberEqualityLabels destination (commutes i).symm) =
      (sourceStep i).trans (labels (first.forward i)))
    (i : I) (atom : ElectionFocusTreeAtom (source i)) :
    reindexedSectionStep indices first second commutes
      (fun j => ElectionFocusTreeAtom (destination j))
      (fun j => electionFocusTreeTransport (destinationStep j)) i
      (electionFocusTreeTransport (labels i) atom) =
    electionFocusTreeTransport (labels (first.forward i)) (electionFocusTreeTransport (sourceStep i) atom) := by
  change (commutes i).symm ▸
    electionFocusTreeTransport (destinationStep (indices.forward i)) (electionFocusTreeTransport (labels i) atom) = _
  rw [← election_focus_tree_transport_ENTIRE_fiber_equality destination (commutes i).symm,
    election_focus_tree_transport_ENTIRE_comp, election_focus_tree_transport_ENTIRE_comp]
  change electionFocusTreeTransport
    (((labels i).trans (destinationStep (indices.forward i))).trans
      (fiberEqualityLabels destination (commutes i).symm)) atom = _
  rw [naturality, ← election_focus_tree_transport_ENTIRE_comp]

noncomputable def electionSingleOrbitFocusSectionLabels {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) :
    LabelIso (ElectionFocusTreeSection (singleOrbitEquivariantPartition partition))
      (ElectionAssignedFocusFamily (singleOrbitPartitionAssignment partition)) :=
  (equivariantSectionFiberLabels
    (equivariantPartitionBlockPermutation (singleOrbitEquivariantPartition partition))
    (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C))
    (fun C => ElectionFocusTreeAtom (OrbitAssignedRegion (singleOrbitPartitionAssignment partition)
      ((singleOrbitBlockPositionLabels partition).forward C)))
    (electionFocusTreeStep (singleOrbitEquivariantPartition partition))
    (reindexedSectionStep (singleOrbitBlockPositionLabels partition) _ _
      (single_orbit_block_positions_commute partition)
      (fun k => ElectionFocusTreeAtom (OrbitAssignedRegion (singleOrbitPartitionAssignment partition) k))
      (fun k => electionFocusTreeTransport (orbitAssignedStep (singleOrbitPartitionAssignment partition) k)))
    (fun C => electionFocusTreeTransportLabels (singleOrbitBlockFiberLabels partition C))
    (election_focus_atom_ENTIRE_reindex_steps_commute (singleOrbitBlockPositionLabels partition) _ _
      (single_orbit_block_positions_commute partition) (PartitionBlock partition.val)
      (OrbitAssignedRegion (singleOrbitPartitionAssignment partition))
      (equivariantPartitionFiberStep (singleOrbitEquivariantPartition partition))
      (orbitAssignedStep (singleOrbitPartitionAssignment partition))
      (singleOrbitBlockFiberLabels partition) (single_orbit_block_fiber_step_naturality partition))).trans
    (equivariantSectionReindexLabels (singleOrbitBlockPositionLabels partition) _ _
      (single_orbit_block_positions_commute partition)
      (fun k => ElectionFocusTreeAtom (OrbitAssignedRegion (singleOrbitPartitionAssignment partition) k))
      (fun k => electionFocusTreeTransport (orbitAssignedStep (singleOrbitPartitionAssignment partition) k))).symm

theorem election_single_orbit_focus_ENTIRE_atoms_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) :
    finiteCardinality ⟨electionFocusTreeSectionListing vertices (singleOrbitEquivariantPartition partition)⟩ =
      finiteCardinality ⟨electionAssignedFocusFamilyListing vertices (singleOrbitPartitionAssignment partition)⟩ := by
  let labels := electionSingleOrbitFocusSectionLabels partition
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

abbrev ElectionExactFocusSingleOrbitPopulation (permutation : LabelIso V V) (length : Nat) (anchor : V) :=
  Sigma (fun partition : ExactSingleBlockOrbitPartition permutation length anchor =>
    ElectionFocusTreeSection partition.val)

noncomputable def electionExactFocusSingleOrbitPopulationListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) :
    FiniteListing (ElectionExactFocusSingleOrbitPopulation permutation length anchor) :=
  sigmaListing (exactSingleBlockOrbitListing vertices permutation length anchor)
    (fun partition => electionFocusTreeSectionListing vertices partition.val)

noncomputable def electionExactFocusSingleOrbitNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) : Nat :=
  finiteCardinality ⟨electionExactFocusSingleOrbitPopulationListing vertices permutation length anchor⟩

theorem election_exact_focus_single_orbit_ENTIRE_whole_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) :
    electionExactFocusSingleOrbitNumber vertices permutation length anchor =
      ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map (fun partition =>
        finiteCardinality ⟨electionFocusTreeSectionListing vertices partition.val⟩)).sum :=
  cardinality_sigma (exactSingleBlockOrbitListing vertices permutation length anchor)
    (fun partition => ⟨electionFocusTreeSectionListing vertices partition.val⟩)
    ⟨electionExactFocusSingleOrbitPopulationListing vertices permutation length anchor⟩

theorem election_exact_focus_single_orbit_ENTIRE_anchor_independent (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (first second : V) :
    electionExactFocusSingleOrbitNumber vertices permutation length first =
      electionExactFocusSingleOrbitNumber vertices permutation length second := by
  have sums := weighted_sum_relabel (exactSingleBlockOrbitListing vertices permutation length first)
    (exactSingleBlockOrbitListing vertices permutation length second)
    (exactSingleBlockOrbitAnchorLabels permutation length first second)
    (fun partition => finiteCardinality ⟨electionFocusTreeSectionListing vertices partition.val⟩)
    (fun partition => finiteCardinality ⟨electionFocusTreeSectionListing vertices partition.val⟩)
    (fun _ => rfl)
  exact (election_exact_focus_single_orbit_ENTIRE_whole_sum vertices permutation length first).trans
    (sums.trans (election_exact_focus_single_orbit_ENTIRE_whole_sum vertices permutation length second).symm)

theorem election_exact_focus_single_orbit_ENTIRE_cycle_formula {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    :
    electionExactFocusSingleOrbitNumber vertices permutation length
      (atlas.labels.backward (orbitCycleOrigin length sizes 0)) =
      (length + 1) ^ slots * finiteCardinality ⟨electionFocusReturnFixedListing
        (returnCycleVertexListing sizes) (returnCyclePermutation sizes)⟩ := by
  let anchor := atlas.labels.backward (orbitCycleOrigin length sizes 0)
  let labels := exactSingleBlockOrbitLabels permutation length anchor
  have reindexed := weighted_sum_relabel (exactSingleBlockOrbitListing vertices permutation length anchor)
    (singleOrbitPartitionListing permutation length sizes atlas) labels
    (fun partition => finiteCardinality ⟨electionFocusTreeSectionListing vertices partition.val⟩)
    (fun partition => finiteCardinality ⟨electionFocusTreeSectionListing vertices
      (singleOrbitEquivariantPartition partition)⟩) (fun _ => rfl)
  have entries := congrArg List.sum (List.map_congr_left
    (l := (singleOrbitPartitionListing permutation length sizes atlas).elements) (fun partition _ =>
      (election_single_orbit_focus_ENTIRE_atoms_count vertices partition).trans
        (election_atlas_assigned_focus_ENTIRE_family_count vertices permutation length sizes atlas
          (singleOrbitPartitionAssignment partition))))
  have count := (election_exact_focus_single_orbit_ENTIRE_whole_sum vertices permutation length anchor).trans
    (reindexed.trans (entries.trans (sum_map_constant _ _)))
  have size := (cardinality_from_listing ⟨singleOrbitPartitionListing permutation length sizes atlas⟩
    (singleOrbitPartitionListing permutation length sizes atlas)).symm.trans
      (single_orbit_partition_count permutation length sizes atlas)
  exact count.trans (congrArg (· * _) size)

theorem election_exact_focus_single_orbit_ENTIRE_normalized_formula {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (anchor : V) :
    electionExactFocusSingleOrbitNumber vertices permutation length anchor =
      (length + 1) ^ slots * finiteCardinality ⟨electionFocusReturnFixedListing
        (returnCycleVertexListing sizes) (returnCyclePermutation sizes)⟩ :=
  (election_exact_focus_single_orbit_ENTIRE_anchor_independent vertices permutation length anchor
    (atlas.labels.backward (orbitCycleOrigin length sizes 0))).trans
      (election_exact_focus_single_orbit_ENTIRE_cycle_formula vertices permutation length sizes atlas)

theorem election_exact_focus_single_orbit_ENTIRE_general_cycle_formula (vertices : FiniteListing V) (cycles : FiniteListing I)
    (witness : I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (length : Nat)
    (divides : ∀ index, length + 1 ∣ sizes index) (anchor : V) :
    electionExactFocusSingleOrbitNumber vertices permutation length anchor =
      (length + 1) ^ (cycles.elements.length - 1) * finiteCardinality ⟨electionFocusReturnFixedListing
        (returnCycleVertexListing (normalizedCycleOffsets cycles witness sizes length))
        (returnCyclePermutation (normalizedCycleOffsets cycles witness sizes length))⟩ :=
  election_exact_focus_single_orbit_ENTIRE_normalized_formula vertices permutation length
    (normalizedCycleOffsets cycles witness sizes length)
    (normalizedCycleAtlas cycles witness permutation sizes positive atlas length divides) anchor


end ReducibleFlow.Formal

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

theorem election_numeric_focus_tree_ENTIRE_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) : electionNumericFocusTreeFixedNumber first = electionNumericFocusTreeFixedNumber second :=
  election_focus_return_ENTIRE_count_same_inventory (numericCycleProfileVertexListing first) (numericCycleProfileVertexListing second)
    (numericCycleProfilePermutation first) (numericCycleProfilePermutation second)
    ((numeric_cycle_profile_permutation_inventory first).trans
      (same.trans (numeric_cycle_profile_permutation_inventory second).symm))

theorem election_exact_focus_single_orbit_ENTIRE_profile_formula (vertices : FiniteListing V) (cycles : FiniteListing I)
    (witness : I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (length : Nat)
    (divides : ∀ index, length + 1 ∣ sizes index) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity) (anchor : V) :
    electionExactFocusSingleOrbitNumber vertices permutation length anchor =
      (length + 1) ^ (cycles.elements.length - 1) *
        electionNumericFocusTreeFixedNumber (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)) := by
  have actual := election_exact_focus_single_orbit_ENTIRE_general_cycle_formula vertices cycles witness permutation sizes positive atlas
    length divides anchor
  have model := election_numeric_focus_tree_ENTIRE_original_count_model
    (returnCycleVertexListing (normalizedCycleOffsets cycles witness sizes length))
    (returnCyclePermutation (normalizedCycleOffsets cycles witness sizes length))
    (numericNormalizedReturnProfile cycles witness sizes length) rfl
  have quotient := election_numeric_focus_tree_ENTIRE_profile_invariant
    (numericNormalizedReturnProfile cycles witness sizes length)
    (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))
    (numeric_normalized_return_quotient_profile cycles witness sizes positive length divides profile same)
  exact actual.trans (congrArg (fun count => (length + 1) ^ (cycles.elements.length - 1) * count) (model.trans quotient))

theorem election_exact_focus_single_orbit_ENTIRE_zero_of_nondvd (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor vertex : V) (n : Nat)
    (returns : (permutation.power n).forward vertex = vertex) (missing : ¬ length + 1 ∣ n) :
    electionExactFocusSingleOrbitNumber vertices permutation length anchor = 0 := by
  apply cardinality_empty ⟨electionExactFocusSingleOrbitPopulationListing vertices permutation length anchor⟩
  intro population
  exact missing (partition_block_period_divides_occupied_return population.fst.val anchor vertex (length + 1) n
    population.fst.property.2 (population.fst.property.1 (Quotient.mk population.fst.val.val vertex)) returns)

noncomputable def electionNumericFocusSingleOrbitContent (profile : NumericCycleProfile) (length : Nat) : Nat := by
  classical
  exact if numericCycleProfileCycleCount profile = 0 then 0 else
    if NumericCycleProfileDivisible profile (length + 1) then
      (length + 1) ^ (numericCycleProfileCycleCount profile - 1) *
        electionNumericFocusTreeFixedNumber (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))
    else 0

theorem election_numeric_focus_single_orbit_ENTIRE_content_model (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity) (length : Nat) (anchor : V) :
    electionExactFocusSingleOrbitNumber vertices permutation length anchor = electionNumericFocusSingleOrbitContent profile length := by
  classical
  have cycleCount := numeric_cycle_profile_atlas_cycle_count vertices cycles permutation sizes positive atlas profile same
  have present : numericCycleProfileCycleCount profile ≠ 0 := by
    rw [cycleCount]
    exact Nat.ne_of_gt (finite_listing_positive cycles (atlas.labels.forward anchor).fst)
  unfold electionNumericFocusSingleOrbitContent
  rw [ite_eq_right present]
  by_cases divisible : NumericCycleProfileDivisible profile (length + 1)
  · rw [ite_eq_left divisible, cycleCount]
    exact election_exact_focus_single_orbit_ENTIRE_profile_formula vertices cycles (atlas.labels.forward anchor).fst
      permutation sizes positive atlas length
      ((numeric_cycle_profile_divisible_model cycles sizes profile same (length + 1)).mp divisible) profile same anchor
  · rw [ite_eq_right divisible]
    have incompatible : ∃ index, ¬ length + 1 ∣ sizes index := by
      by_cases found : ∃ index, ¬ length + 1 ∣ sizes index
      · exact found
      · apply False.elim
        apply divisible
        apply (numeric_cycle_profile_divisible_model cycles sizes profile same (length + 1)).mpr
        intro index
        by_cases fits : length + 1 ∣ sizes index
        · exact fits
        · exact False.elim (found ⟨index, fits⟩)
    obtain ⟨index, missing⟩ := incompatible
    let vertex := atlas.labels.backward (cyclicAtlasOrigin sizes positive index)
    have returns := (cycle_atlas_exact_period atlas vertex).2.1
    change (permutation.power
      (sizes (atlas.labels.forward (atlas.labels.backward (cyclicAtlasOrigin sizes positive index))).fst)).forward vertex = vertex at returns
    rw [atlas.labels.right_inverse] at returns
    exact election_exact_focus_single_orbit_ENTIRE_zero_of_nondvd vertices permutation length anchor vertex (sizes index) returns missing

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
universe u w
variable {V : Type u} {I : Type w}

/-- Restrict the ACTUAL full forest/component inverse pair by a property
of its canonically recovered physical partition. -/
noncomputable def electionFocusSetPartitionRestrictionLabels (vertices : FiniteListing V) (permutation : LabelIso V V)
    (test : EquivariantSetPartition permutation → Prop) :
    LabelIso {assembly : {assembly : FocusAssembly V // transportFocusAssembly permutation assembly=assembly} //
      test (electionFocusSetFixedExtract vertices permutation assembly).fst}
      (Sigma (fun partition : {partition : EquivariantSetPartition permutation // test partition} =>
        ElectionFocusTreeSection partition.val)) where
  forward assembly := ⟨⟨(electionFocusSetFixedExtract vertices permutation assembly.val).fst,assembly.property⟩,
    (electionFocusSetFixedExtract vertices permutation assembly.val).snd⟩
  backward data := by
    let underlying : ElectionFocusSetEquivariantData permutation := ⟨data.fst.val,data.snd⟩
    refine ⟨electionFocusSetFixedCompile vertices permutation underlying,?_⟩
    have parts := congrArg Sigma.fst ((electionFocusSetFixedLabels vertices permutation).right_inverse underlying)
    change test (electionFocusSetFixedExtract vertices permutation
      (electionFocusSetFixedCompile vertices permutation underlying)).fst
    change (electionFocusSetFixedExtract vertices permutation
      (electionFocusSetFixedCompile vertices permutation underlying)).fst=underlying.fst at parts
    rw [parts]
    exact data.fst.property
  left_inverse assembly := Subtype.ext ((electionFocusSetFixedLabels vertices permutation).left_inverse assembly.val)
  right_inverse data := by
    have injective : ∀ (first second : Sigma (fun partition : {partition : EquivariantSetPartition permutation // test partition} =>
        ElectionFocusTreeSection partition.val)),
        (Sigma.mk first.fst.val first.snd : ElectionFocusSetEquivariantData permutation)=
          Sigma.mk second.fst.val second.snd → first=second := by
      intro ⟨⟨first,firstProof⟩,firstAtoms⟩ ⟨⟨second,secondProof⟩,secondAtoms⟩ same
      cases same
      rfl
    exact injective _ data ((electionFocusSetFixedLabels vertices permutation).right_inverse
      (Sigma.mk data.fst.val data.snd))

abbrev ElectionExactFocusSingleOrbitAssembly (vertices : FiniteListing V) (permutation : LabelIso V V)
    (length : Nat) (anchor : V) :=
  {assembly : {assembly : FocusAssembly V // transportFocusAssembly permutation assembly=assembly} //
    PartitionSingleBlockOrbit (electionFocusSetFixedExtract vertices permutation assembly).fst anchor ∧
      ExactPermutationPeriod (equivariantPartitionBlockPermutation (electionFocusSetFixedExtract vertices permutation assembly).fst)
        (Quotient.mk (electionFocusSetFixedExtract vertices permutation assembly).fst.val anchor) (length+1)}

noncomputable def electionExactFocusSingleOrbitAssemblyListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) :
    FiniteListing (ElectionExactFocusSingleOrbitAssembly vertices permutation length anchor) :=
  subtypeListing (subtypeListing (focusAssemblyListing vertices)
    (fun assembly => transportFocusAssembly permutation assembly=assembly)) _

/-- Exact-period count on the ORIGINAL focus forests, whose ACTUAL
components form one orbit. No component code is assumed as a premise. -/
theorem election_exact_focus_single_orbit_ENTIRE_original_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) :
    finiteCardinality ⟨electionExactFocusSingleOrbitAssemblyListing vertices permutation length anchor⟩=
      electionExactFocusSingleOrbitNumber vertices permutation length anchor := by
  let labels := electionFocusSetPartitionRestrictionLabels vertices permutation (fun partition =>
    PartitionSingleBlockOrbit partition anchor ∧ ExactPermutationPeriod (equivariantPartitionBlockPermutation partition)
      (Quotient.mk partition.val anchor) (length+1))
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

noncomputable def electionOriginalFocusTreeCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionNumericFocusTreeFixedNumber profile : Int) (numericCycleCentralizerFactor profile)

/-- Exact centralizer cancellation for the physical phase multiplicity.
The component return coefficient is scaled by ONE reciprocal period. -/
theorem election_focus_ENTIRE_phase_centralizer_cancel (period cycles den count : Nat)
    (positive : 0<period) (present : 0<cycles) :
    mkRat ((period^(cycles-1)*count : Nat) : Int) (period^cycles*den)=
      mkRat 1 period * mkRat (count : Int) den := by
  have power : period^cycles=period^(cycles-1)*period := by
    conv => lhs; rw [show cycles=(cycles-1)+1 by omega,Nat.pow_succ]
  have nonzero : period^(cycles-1) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos positive)
  rw [power,Rat.mkRat_mul_mkRat,Int.one_mul,Int.natCast_mul,Nat.mul_assoc]
  exact Rat.mkRat_mul_left nonzero

/-- TRUE original single-component-orbit coefficients are exactly the
positive 1/d Adams contribution, after the ACTUAL full centralizer. -/
theorem election_numeric_focus_single_orbit_ENTIRE_normalized_adams (profile : NumericCycleProfile) (length : Nat)
    (nonempty : numericCycleProfileCycleCount profile ≠ 0)
    (divisible : NumericCycleProfileDivisible profile (length+1)) :
    mkRat (electionNumericFocusSingleOrbitContent profile length : Int) (numericCycleCentralizerFactor profile)=
      mkRat 1 (length+1) * electionOriginalFocusTreeCycleCoefficient
        (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)) := by
  classical
  unfold electionNumericFocusSingleOrbitContent
  rw [ite_eq_right nonempty,ite_eq_left divisible,numeric_centralizer_quotient_dilation profile length nonempty divisible]
  exact election_focus_ENTIRE_phase_centralizer_cancel (length+1) (numericCycleProfileCycleCount profile)
    (numericCycleCentralizerFactor (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)))
    (electionNumericFocusTreeFixedNumber (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)))
    (Nat.zero_lt_succ length) (Nat.pos_of_ne_zero nonempty)

noncomputable def electionFocusAdamsOrbitCoefficient (profile : NumericCycleProfile) (length : Nat) : Rat := by
  classical
  exact if NumericCycleProfileDivisible profile (length+1) then
    mkRat 1 (length+1) * electionOriginalFocusTreeCycleCoefficient
      (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)) else 0

/-- ALL ORIGINAL physical forest orders, ALL exact component periods,
including nondivisible zero fibers. Both independent original/code maps
and complete phase enumeration supply the normalized Adams coefficient. -/
theorem election_exact_focus_single_orbit_ENTIRE_original_normalized_adams
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (profile : NumericCycleProfile) (same : CycleIndexLengthInventory cycles sizes=profile.multiplicity)
    (length : Nat) (anchor : V) :
    mkRat (finiteCardinality ⟨electionExactFocusSingleOrbitAssemblyListing vertices permutation length anchor⟩ : Int)
        (numericCycleCentralizerFactor profile)=electionFocusAdamsOrbitCoefficient profile length := by
  classical
  have cycleCount := numeric_cycle_profile_atlas_cycle_count vertices cycles permutation sizes positive atlas profile same
  have present : numericCycleProfileCycleCount profile ≠ 0 := by
    rw [cycleCount]
    exact Nat.ne_of_gt (finite_listing_positive cycles (atlas.labels.forward anchor).fst)
  have count := (election_exact_focus_single_orbit_ENTIRE_original_count vertices permutation length anchor).trans
    (election_numeric_focus_single_orbit_ENTIRE_content_model vertices cycles permutation sizes positive atlas profile same length anchor)
  rw [count]
  unfold electionFocusAdamsOrbitCoefficient
  by_cases divides : NumericCycleProfileDivisible profile (length+1)
  · rw [ite_eq_left divides]
    exact election_numeric_focus_single_orbit_ENTIRE_normalized_adams profile length present divides
  · rw [ite_eq_right divides]
    have zero : electionNumericFocusSingleOrbitContent profile length=0 := by
      unfold electionNumericFocusSingleOrbitContent
      rw [ite_eq_right present,ite_eq_right divides]
    rw [zero]
    exact Rat.zero_mkRat _

abbrev ElectionFocusSingleOrbitAssembly (vertices : FiniteListing V) (permutation : LabelIso V V) (anchor : V) :=
  {assembly : {assembly : FocusAssembly V // transportFocusAssembly permutation assembly=assembly} //
    PartitionSingleBlockOrbit (electionFocusSetFixedExtract vertices permutation assembly).fst anchor}

noncomputable def electionFocusSingleOrbitAssemblyListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) : FiniteListing (ElectionFocusSingleOrbitAssembly vertices permutation anchor) :=
  subtypeListing (subtypeListing (focusAssemblyListing vertices)
    (fun assembly => transportFocusAssembly permutation assembly=assembly)) _

theorem election_focus_single_orbit_ENTIRE_original_all_periods (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) :
    finiteCardinality ⟨electionFocusSingleOrbitAssemblyListing vertices permutation anchor⟩=
      ((finListing vertices.elements.length).elements.map (fun length =>
        finiteCardinality ⟨electionExactFocusSingleOrbitAssemblyListing vertices permutation length.val anchor⟩)).sum := by
  let partitions := subtypeListing (equivariantSetPartitionListing vertices permutation)
    (fun partition => PartitionSingleBlockOrbit partition anchor)
  let listing := sigmaListing partitions (fun partition => electionFocusTreeSectionListing vertices partition.val)
  let labels := electionFocusSetPartitionRestrictionLabels vertices permutation (fun partition => PartitionSingleBlockOrbit partition anchor)
  have codes := cardinality_bijection ⟨electionFocusSingleOrbitAssemblyListing vertices permutation anchor⟩
    ⟨listing⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have sums := cardinality_sigma partitions
    (fun partition => ⟨electionFocusTreeSectionListing vertices partition.val⟩) ⟨listing⟩
  refine codes.trans (sums.trans ((single_block_orbit_period_weighted_sum vertices permutation anchor
    (fun partition => finiteCardinality ⟨electionFocusTreeSectionListing vertices partition⟩)).trans ?_))
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  exact (election_exact_focus_single_orbit_ENTIRE_whole_sum vertices permutation length.val anchor).symm.trans
    (election_exact_focus_single_orbit_ENTIRE_original_count vertices permutation length.val anchor).symm

/-- The ENTIRE original single-component-orbit population, normalized,
is the full finite Adams sum at every order. The bound is derived from
the actual finite physical partition, never a finite-prefix control. -/
theorem election_focus_single_orbit_ENTIRE_original_normalized_adams_sum
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (profile : NumericCycleProfile) (same : CycleIndexLengthInventory cycles sizes=profile.multiplicity) (anchor : V) :
    mkRat (finiteCardinality ⟨electionFocusSingleOrbitAssemblyListing vertices permutation anchor⟩ : Int)
        (numericCycleCentralizerFactor profile)=
      ((finListing vertices.elements.length).elements.map (fun length => electionFocusAdamsOrbitCoefficient profile length.val)).sum := by
  rw [election_focus_single_orbit_ENTIRE_original_all_periods]
  rw [←sum_map_nat_cast]
  rw [sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  exact election_exact_focus_single_orbit_ENTIRE_original_normalized_adams vertices cycles permutation sizes positive atlas profile same
    length.val anchor

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal

universe u w

/-- Literal source Adams monomial action: tuple(i*k for i in p). -/
def electionPowerSumAdamsKey (period : Nat) (word : List Nat) : List Nat :=
  word.map (fun length => length*period)

theorem election_power_sum_adams_ENTIRE_key_weight (period : Nat) (word : List Nat) :
    (electionPowerSumAdamsKey period word).sum=word.sum*period := by
  exact (sum_map_mul_right_nat word period id).trans (by rw [List.map_id])

theorem election_power_sum_adams_ENTIRE_key_inverse (period : Nat)
    (word : List Nat) (divides : ∀ length,length ∈ word → period ∣ length) :
    electionPowerSumAdamsKey period (word.map (fun length => length/period))=word := by
  unfold electionPowerSumAdamsKey
  rw [List.map_map]
  calc
    word.map (fun length => (length/period)*period)=word.map id :=
      List.map_congr_left (fun length member => Nat.div_mul_cancel (divides length member))
    _ = word := List.map_id word

theorem election_power_sum_adams_ENTIRE_key_injective (period : Nat) (positive : 0<period)
    (first second : List Nat) (same : electionPowerSumAdamsKey period first=electionPowerSumAdamsKey period second) :
    first=second := by
  have recovery (word : List Nat) :
      (electionPowerSumAdamsKey period word).map (fun length => length/period)=word := by
    unfold electionPowerSumAdamsKey
    rw [List.map_map]
    calc
      word.map (fun length => (length*period)/period)=word.map id :=
        List.map_congr_left (fun length _ => Nat.mul_div_cancel length positive)
      _ = word := List.map_id word
  exact (recovery first).symm.trans
    ((congrArg (List.map (fun length => length/period)) same).trans (recovery second))

noncomputable def electionOriginalFocusTreeWordCoefficient (word : List Nat) : Rat :=
  if positive : ∀ length,length ∈ word → 0<length then
    electionOriginalFocusTreeCycleCoefficient (standaloneUnlabeledWordProfile word positive) else 0

theorem election_original_focus_tree_coefficient_ENTIRE_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity=second.multiplicity) :
    electionOriginalFocusTreeCycleCoefficient first=electionOriginalFocusTreeCycleCoefficient second := by
  unfold electionOriginalFocusTreeCycleCoefficient
  rw [election_numeric_focus_tree_ENTIRE_profile_invariant first second same,
    numeric_centralizer_factor_profile_invariant first second same]

theorem election_original_focus_tree_word_coefficient_ENTIRE_numeric_profile (profile : NumericCycleProfile) :
    electionOriginalFocusTreeWordCoefficient (unrestrictedCycleProfileWord profile)=electionOriginalFocusTreeCycleCoefficient profile := by
  unfold electionOriginalFocusTreeWordCoefficient
  rw [dite_eq_left (unrestricted_profile_word_positive profile)]
  exact election_original_focus_tree_coefficient_ENTIRE_profile_invariant _ profile
    (funext (unrestricted_profile_word_multiplicity profile))

/-- Literal inverse-key coefficient of scale(adams(T,d),1/d).
Positive d makes the source key map injective, so ALL coefficients have
exactly this preimage or zero; N uses the source's exact degree guard. -/
noncomputable def electionFocusAdamsSourceTerm (bound period : Nat) (word : List Nat) : Rat := by
  classical
  exact if word.sum ≤ bound ∧ (∀ length,length ∈ word → period ∣ length) then
    mkRat 1 period * electionOriginalFocusTreeWordCoefficient (standaloneUnlabeledQuotientWord period word) else 0

theorem election_focus_adams_ENTIRE_literal_source_term (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile ≤ bound) (length : Nat) :
    electionFocusAdamsSourceTerm bound (length+1) (unrestrictedCycleProfileWord profile)=
      electionFocusAdamsOrbitCoefficient profile length := by
  classical
  have weight : (unrestrictedCycleProfileWord profile).sum ≤ bound := by
    rw [unrestricted_profile_word_weight]
    exact bounded
  have compatibility : (∀ size,size ∈ unrestrictedCycleProfileWord profile → length+1 ∣ size) ↔
      NumericCycleProfileDivisible profile (length+1) := by
    constructor
    · intro divides size occupied
      apply divides size.val
      exact List.count_pos_iff.mp (by rw [unrestricted_profile_word_multiplicity]; exact occupied)
    · exact standalone_unlabeled_profile_word_divisible profile (length+1)
  unfold electionFocusAdamsSourceTerm electionFocusAdamsOrbitCoefficient
  by_cases divides : NumericCycleProfileDivisible profile (length+1)
  · rw [ite_eq_left ⟨weight,compatibility.mpr divides⟩,ite_eq_left divides,
      standalone_unlabeled_quotient_word_native profile (length+1) (Nat.zero_lt_succ length) divides,
      election_original_focus_tree_word_coefficient_ENTIRE_numeric_profile]
  · rw [ite_eq_right (fun fits => divides (compatibility.mp fits.2)),ite_eq_right divides]

/-- ENTIRE ORIGINAL one-component-orbit forest count equals the complete
literal source Adams content loop, with its actual bound and true tree
coefficients. The subsequent SET exponential is a separate obligation. -/
theorem election_focus_single_orbit_ENTIRE_original_literal_source_adams_sum
    {V : Type u} {I : Type w} (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (profile : NumericCycleProfile) (same : CycleIndexLengthInventory cycles sizes=profile.multiplicity) (anchor : V) :
    mkRat (finiteCardinality ⟨electionFocusSingleOrbitAssemblyListing vertices permutation anchor⟩ : Int)
        (numericCycleCentralizerFactor profile)=
      ((finListing vertices.elements.length).elements.map (fun length =>
        electionFocusAdamsSourceTerm vertices.elements.length (length.val+1) (unrestrictedCycleProfileWord profile))).sum := by
  refine (election_focus_single_orbit_ENTIRE_original_normalized_adams_sum vertices cycles permutation sizes positive atlas profile same anchor).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  apply (election_focus_adams_ENTIRE_literal_source_term vertices.elements.length profile _ length.val).symm
  have inventory := (permutation_orbit_inventory_atlas vertices cycles permutation sizes positive atlas).trans same
  exact Nat.le_of_eq ((numeric_cycle_profile_weight_invariant
    (actualPermutationNumericProfile vertices permutation) profile inventory).symm.trans
      (actual_permutation_numeric_profile_weight vertices permutation))

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev ElectionFocusSelectedSection {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :=
  EquivariantSection
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (equivariantPartitionBlockSelection partition selected saturated))
    (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C.val))
    (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
      (equivariantPartitionBlockSelection partition selected saturated)
      (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C))
      (electionFocusTreeStep partition))

theorem election_focus_SET_ENTIRE_restricted_steps_commute {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val)
    (C : Quotient (restrictSetPartition partition.val selected.val))
    (atom : ElectionFocusTreeAtom (PartitionBlock (restrictSetPartition partition.val selected.val) C)) :
    reindexedSectionStep (restrictedPartitionBlockLabels partition selected saturated)
      (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected))
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated))
      (restricted_partition_block_labels_commutes partition selected saturated)
      (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C.val))
      (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated)
        (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C))
        (electionFocusTreeStep partition)) C
      ((electionFocusTreeTransportLabels
        (restrictedPartitionFiberLabels partition selected saturated C)).forward atom) =
    (electionFocusTreeTransportLabels (restrictedPartitionFiberLabels partition selected saturated
      ((equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected)).forward C))).forward
      (electionFocusTreeStep (equivariantPartitionRestriction partition selected) C atom) := by
  revert atom
  induction C using Quotient.inductionOn with
  | h v =>
    intro atom
    change electionFocusTreeTransport (equivariantPartitionFiberStep partition (Quotient.mk partition.val v.val))
      (electionFocusTreeTransport (restrictedPartitionFiberLabels partition selected saturated (Quotient.mk _ v)) atom) =
      electionFocusTreeTransport (restrictedPartitionFiberLabels partition selected saturated
        (Quotient.mk _ ((invariantSubsetPermutation permutation selected).forward v)))
        (electionFocusTreeTransport (equivariantPartitionFiberStep (equivariantPartitionRestriction partition selected)
          (Quotient.mk _ v)) atom)
    let first := restrictedPartitionFiberLabels partition selected saturated (Quotient.mk _ v)
    let second := equivariantPartitionFiberStep partition (Quotient.mk partition.val v.val)
    let third := equivariantPartitionFiberStep (equivariantPartitionRestriction partition selected) (Quotient.mk _ v)
    let fourth := restrictedPartitionFiberLabels partition selected saturated
      (Quotient.mk _ ((invariantSubsetPermutation permutation selected).forward v))
    have same : first.trans second=third.trans fourth := by
      apply label_iso_ext
      intro x
      rfl
    exact (election_focus_tree_transport_ENTIRE_comp first second atom).trans
      ((congrArg (fun labels => electionFocusTreeTransport labels atom) same).trans
        (election_focus_tree_transport_ENTIRE_comp third fourth atom).symm)

noncomputable def electionFocusRestrictedSectionLabels {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :
    LabelIso (ElectionFocusTreeSection (equivariantPartitionRestriction partition selected))
      (ElectionFocusSelectedSection partition selected saturated) :=
  (equivariantSectionFiberLabels
    (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected))
    (fun C => ElectionFocusTreeAtom (PartitionBlock (restrictSetPartition partition.val selected.val) C))
    (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val
      (restrictedPartitionBlockEmbedding partition.val selected.val C)))
    (electionFocusTreeStep (equivariantPartitionRestriction partition selected))
    (reindexedSectionStep (restrictedPartitionBlockLabels partition selected saturated) _ _
      (restricted_partition_block_labels_commutes partition selected saturated)
      (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C.val))
      (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated)
        (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C))
        (electionFocusTreeStep partition)))
    (fun C => electionFocusTreeTransportLabels (restrictedPartitionFiberLabels partition selected saturated C))
    (election_focus_SET_ENTIRE_restricted_steps_commute partition selected saturated)).trans
      (equivariantSectionReindexLabels (restrictedPartitionBlockLabels partition selected saturated) _ _
        (restricted_partition_block_labels_commutes partition selected saturated)
        (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C.val))
        (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
          (equivariantPartitionBlockSelection partition selected saturated)
          (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C))
          (electionFocusTreeStep partition))).symm

noncomputable def electionFocusRestrictedSectionSplitLabels {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :
    LabelIso (ElectionFocusTreeSection partition)
      (ElectionFocusTreeSection (equivariantPartitionRestriction partition selected) ×
        ElectionFocusTreeSection (equivariantPartitionRestriction partition
          (complementInvariantPredicate permutation selected))) := by
  let selection := equivariantPartitionBlockSelection partition selected saturated
  let split := equivariantSectionSplitLabels (equivariantPartitionBlockPermutation partition) selection
    (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C)) (electionFocusTreeStep partition)
  let left := (electionFocusRestrictedSectionLabels partition selected saturated).symm
  have right : LabelIso
      (EquivariantSection
        (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
          (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) selection))
        (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C.val))
        (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
          (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) selection)
          (fun C => ElectionFocusTreeAtom (PartitionBlock partition.val C)) (electionFocusTreeStep partition)))
      (ElectionFocusTreeSection (equivariantPartitionRestriction partition
        (complementInvariantPredicate permutation selected))) := by
    have labels := (electionFocusRestrictedSectionLabels partition
      (complementInvariantPredicate permutation selected)
      (complementPartitionSaturated partition.val selected.val saturated)).symm
    unfold ElectionFocusSelectedSection at labels
    rw [equivariant_partition_block_selection_complement] at labels
    exact labels
  exact split.trans {
    forward pair := (left.forward pair.fst, right.forward pair.snd)
    backward pair := (left.backward pair.fst, right.backward pair.snd)
    left_inverse pair := Prod.ext (left.left_inverse pair.fst) (right.left_inverse pair.snd)
    right_inverse pair := Prod.ext (left.right_inverse pair.fst) (right.right_inverse pair.snd) }

theorem election_focus_SET_ENTIRE_saturated_product (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    :
    finiteCardinality ⟨electionFocusTreeSectionListing vertices partition⟩ =
      finiteCardinality ⟨electionFocusTreeSectionListing (subtypeListing vertices selected.val)
        (equivariantPartitionRestriction partition selected)⟩ *
      finiteCardinality ⟨electionFocusTreeSectionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))⟩ := by
  let left := electionFocusTreeSectionListing (subtypeListing vertices selected.val)
    (equivariantPartitionRestriction partition selected)
  let right := electionFocusTreeSectionListing (subtypeListing vertices (fun v => ¬ selected.val v))
    (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))
  let labels := electionFocusRestrictedSectionSplitLabels partition selected saturated
  exact (cardinality_bijection _ ⟨productListing left right⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse).trans (cardinality_product ⟨left⟩ ⟨right⟩ _)

end ReducibleFlow.Formal
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev ElectionFocusAnchorSplitData (permutation : LabelIso V V) (anchor : V) :=
  Sigma (fun data : EquivariantAnchorOrbitSplit permutation anchor =>
    ElectionFocusTreeSection data.snd.fst.val × ElectionFocusTreeSection data.snd.snd)

noncomputable def electionFocusAnchorSplitLabels (permutation : LabelIso V V) (anchor : V) :
    LabelIso (ElectionFocusSetEquivariantData permutation) (ElectionFocusAnchorSplitData permutation anchor) :=
  (dependentSigmaReindexLabels (equivariantAnchorOrbitSplitLabels permutation anchor).symm
    (fun partition => ElectionFocusTreeSection partition)).symm.trans
    (sigmaFiberwiseLabels
      (fun data : EquivariantAnchorOrbitSplit permutation anchor =>
        ElectionFocusTreeSection (joinEquivariantAnchorOrbitSplit permutation anchor data))
      (fun data => ElectionFocusTreeSection data.snd.fst.val × ElectionFocusTreeSection data.snd.snd)
      (fun data => by
        have labels := electionFocusRestrictedSectionSplitLabels
          (joinEquivariantPartitions permutation data.fst.val data.snd.fst.val data.snd.snd) data.fst.val
          (joined_equivariant_partition_saturated permutation data.fst.val data.snd.fst.val data.snd.snd)
        rw [restrict_join_equivariant_partition_left, restrict_join_equivariant_partition_right] at labels
        exact labels))


noncomputable def electionFocusAnchorForestLabels (vertices : FiniteListing V) (permutation : LabelIso V V) (anchor : V) :
    LabelIso {assembly : FocusAssembly V // transportFocusAssembly permutation assembly=assembly}
      (ElectionFocusAnchorSplitData permutation anchor) :=
  (electionFocusSetFixedLabels vertices permutation).trans (electionFocusAnchorSplitLabels permutation anchor)

/-- The extracted support is the ACTUAL physical component orbit of the
anchor. No partition/support witness is chosen independently of the forest. -/
theorem election_focus_anchor_ENTIRE_actual_support (vertices : FiniteListing V) (permutation : LabelIso V V) (anchor : V)
    (assembly : {assembly : FocusAssembly V // transportFocusAssembly permutation assembly=assembly}) :
    ((electionFocusAnchorForestLabels vertices permutation anchor).forward assembly).fst.fst.val.val=
      partitionAnchorOrbitSupport (electionFocusSetFixedExtract vertices permutation assembly).fst anchor := rfl

theorem election_focus_anchor_ENTIRE_reconstructed_partition (vertices : FiniteListing V) (permutation : LabelIso V V) (anchor : V)
    (data : ElectionFocusAnchorSplitData permutation anchor) :
    (electionFocusSetFixedExtract vertices permutation
      ((electionFocusAnchorForestLabels vertices permutation anchor).backward data)).fst=
      joinEquivariantAnchorOrbitSplit permutation anchor data.fst := by
  exact congrArg Sigma.fst ((electionFocusSetFixedLabels vertices permutation).right_inverse
    ((electionFocusAnchorSplitLabels permutation anchor).backward data))

noncomputable def electionFocusAnchorSplitDataListing (vertices : FiniteListing V) (permutation : LabelIso V V) (anchor : V) :
    FiniteListing (ElectionFocusAnchorSplitData permutation anchor) :=
  sigmaListing (equivariantAnchorOrbitSplitListing vertices permutation anchor) (fun data => productListing
    (electionFocusTreeSectionListing (subtypeListing vertices data.fst.val.val) data.snd.fst.val)
    (electionFocusTreeSectionListing (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd))

noncomputable def electionFocusForestFixedNumber (vertices : FiniteListing V) (permutation : LabelIso V V) : Nat :=
  finiteCardinality ⟨subtypeListing (focusAssemblyListing vertices)
    (fun assembly => transportFocusAssembly permutation assembly=assembly)⟩

theorem election_focus_anchor_ENTIRE_original_cardinality (vertices : FiniteListing V) (permutation : LabelIso V V) (anchor : V) :
    electionFocusForestFixedNumber vertices permutation=finiteCardinality ⟨electionFocusAnchorSplitDataListing vertices permutation anchor⟩ := by
  let labels := electionFocusAnchorForestLabels vertices permutation anchor
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem election_focus_anchor_ENTIRE_selected_single_orbit_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) :
    finiteCardinality ⟨electionFocusSingleOrbitAssemblyListing (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) ⟨anchor,selected.property⟩⟩=
      ((selectedSingleBlockOrbitListing vertices permutation anchor selected).elements.map (fun partition =>
        finiteCardinality ⟨electionFocusTreeSectionListing (subtypeListing vertices selected.val.val) partition.val⟩)).sum := by
  let listing := sigmaListing (selectedSingleBlockOrbitListing vertices permutation anchor selected)
    (fun partition => electionFocusTreeSectionListing (subtypeListing vertices selected.val.val) partition.val)
  let labels := electionFocusSetPartitionRestrictionLabels (subtypeListing vertices selected.val.val)
    (invariantSubsetPermutation permutation selected.val) (fun partition => PartitionSingleBlockOrbit partition ⟨anchor,selected.property⟩)
  exact (cardinality_bijection _ ⟨listing⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (cardinality_sigma (selectedSingleBlockOrbitListing vertices permutation anchor selected)
      (fun partition => ⟨electionFocusTreeSectionListing (subtypeListing vertices selected.val.val) partition.val⟩) ⟨listing⟩)

/-- ENTIRE original fixed focus forests split into ONE actual anchored
component orbit and an arbitrary independent fixed complement. Both maps
are inverse on ALL original focus/direct fields, with no crossing choices. -/
theorem election_focus_SET_ENTIRE_original_anchor_convolution (vertices : FiniteListing V) (permutation : LabelIso V V) (anchor : V) :
    electionFocusForestFixedNumber vertices permutation=
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map (fun selected : AnchoredInvariantSelection permutation anchor =>
        finiteCardinality ⟨electionFocusSingleOrbitAssemblyListing (subtypeListing vertices selected.val.val)
          (invariantSubsetPermutation permutation selected.val) ⟨anchor,selected.property⟩⟩ *
        electionFocusForestFixedNumber (subtypeListing vertices (fun v => ¬ selected.val.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)))).sum := by
  rw [election_focus_anchor_ENTIRE_original_cardinality vertices permutation anchor]
  have all := cardinality_sigma (equivariantAnchorOrbitSplitListing vertices permutation anchor)
    (fun data => ⟨productListing
      (electionFocusTreeSectionListing (subtypeListing vertices data.fst.val.val) data.snd.fst.val)
      (electionFocusTreeSectionListing (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd)⟩)
    ⟨electionFocusAnchorSplitDataListing vertices permutation anchor⟩
  have products := congrArg List.sum (List.map_congr_left
    (l := (equivariantAnchorOrbitSplitListing vertices permutation anchor).elements)
    (fun data _ => cardinality_product
      ⟨electionFocusTreeSectionListing (subtypeListing vertices data.fst.val.val) data.snd.fst.val⟩
      ⟨electionFocusTreeSectionListing (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd⟩
      ⟨productListing (electionFocusTreeSectionListing (subtypeListing vertices data.fst.val.val) data.snd.fst.val)
        (electionFocusTreeSectionListing (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd)⟩))
  refine all.trans (products.trans ?_)
  refine (weighted_sigma_sum (anchoredInvariantSelectionListing vertices permutation anchor)
    (fun selected => productListing (selectedSingleBlockOrbitListing vertices permutation anchor selected)
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))))
    (fun data : EquivariantAnchorOrbitSplit permutation anchor =>
      finiteCardinality ⟨electionFocusTreeSectionListing (subtypeListing vertices data.fst.val.val) data.snd.fst.val⟩ *
        finiteCardinality ⟨electionFocusTreeSectionListing (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd⟩)).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [weighted_product_sum]
  have inner := congrArg List.sum (List.map_congr_left
    (l := (selectedSingleBlockOrbitListing vertices permutation anchor selected).elements)
    (fun left _ => sum_map_mul_left_nat
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))).elements
      (finiteCardinality ⟨electionFocusTreeSectionListing (subtypeListing vertices selected.val.val) left.val⟩)
      (fun right => finiteCardinality ⟨electionFocusTreeSectionListing (subtypeListing vertices (fun v => ¬ selected.val.val v)) right⟩)))
  refine inner.trans ?_
  rw [sum_map_mul_right_nat,←election_focus_anchor_ENTIRE_selected_single_orbit_count]
  exact congrArg (fun count => _*count)
    (election_focus_SET_ENTIRE_original_fixed_partition_sum
      (subtypeListing vertices (fun v => ¬ selected.val.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))).symm

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
universe u w
variable {V : Type u} {W : Type w}

/-- Reconstructed physical anchor support has NO crossing focus arcs. -/
theorem election_focus_anchor_ENTIRE_reconstruction_no_crossing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (data : ElectionFocusAnchorSplitData permutation anchor) (a b : V)
    (different : ¬ (data.fst.fst.val.val a ↔ data.fst.fst.val.val b)) :
    ¬ ForestArc ((electionFocusAnchorForestLabels vertices permutation anchor).backward data).val.val.fst a b := by
  intro edge
  let assembly := (electionFocusAnchorForestLabels vertices permutation anchor).backward data
  let partition := (electionFocusSetFixedExtract vertices permutation assembly).fst
  have member := (election_focus_partition_ENTIRE_closed vertices assembly.val.val.fst
    (Quotient.mk (electionFocusPartition vertices assembly.val.val.fst) a)) a b edge
  have related : partition.val.r a b := Quotient.exact (member.mp rfl).symm
  have recovered := election_focus_anchor_ENTIRE_reconstructed_partition vertices permutation anchor data
  change partition=joinEquivariantAnchorOrbitSplit permutation anchor data.fst at recovered
  rw [recovered] at related
  exact different (joined_equivariant_partition_saturated permutation data.fst.fst.val
    data.fst.snd.fst.val data.fst.snd.snd a b related)

universe z
variable {Z : Type z}

theorem election_focus_assembly_ENTIRE_transport_comp (first : LabelIso V W) (second : LabelIso W Z)
    (assembly : FocusAssembly V) :
    transportFocusAssembly second (transportFocusAssembly first assembly)=transportFocusAssembly (first.trans second) assembly := by
  apply focus_assembly_ext
  · funext v
    change Option.map second.forward (Option.map first.forward
        (assembly.val.fst.val (first.backward (second.backward v))))=
      Option.map (first.trans second).forward (assembly.val.fst.val (first.backward (second.backward v)))
    cases assembly.val.fst.val (first.backward (second.backward v)) <;> rfl
  · rfl

def electionFocusFixedAssemblyTransport (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (assembly : {assembly : FocusAssembly V // transportFocusAssembly first assembly=assembly}) :
    {assembly : FocusAssembly W // transportFocusAssembly second assembly=assembly} :=
  ⟨transportFocusAssembly labels assembly.val,by
    have actions : labels.trans second=first.trans labels := label_iso_ext (fun v => (commutes v).symm)
    exact (election_focus_assembly_ENTIRE_transport_comp labels second assembly.val).trans
      ((congrArg (fun action => transportFocusAssembly action assembly.val) actions).trans
        ((election_focus_assembly_ENTIRE_transport_comp first labels assembly.val).symm.trans
          (congrArg (transportFocusAssembly labels) assembly.property)))⟩

def electionFocusFixedAssemblyRelabelLabels (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) :
    LabelIso {assembly : FocusAssembly V // transportFocusAssembly first assembly=assembly}
      {assembly : FocusAssembly W // transportFocusAssembly second assembly=assembly} where
  forward := electionFocusFixedAssemblyTransport labels first second commutes
  backward := electionFocusFixedAssemblyTransport labels.symm second first (conjugate_backward_commutes labels first second commutes)
  left_inverse assembly := Subtype.ext (focus_assembly_transport_roundtrip labels assembly.val)
  right_inverse assembly := Subtype.ext (focus_assembly_transport_roundtrip labels.symm assembly.val)

theorem election_focus_forest_ENTIRE_fixed_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) :
    electionFocusForestFixedNumber source first=electionFocusForestFixedNumber target second := by
  let iso := electionFocusFixedAssemblyRelabelLabels labels first second commutes
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

noncomputable def electionNumericFocusForestFixedNumber (profile : NumericCycleProfile) : Nat :=
  electionFocusForestFixedNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)

theorem election_numeric_focus_forest_ENTIRE_original_count_model (vertices : FiniteListing V) (permutation : LabelIso V V)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    electionFocusForestFixedNumber vertices permutation=electionNumericFocusForestFixedNumber profile :=
  election_focus_forest_ENTIRE_fixed_count_relabel vertices (numericCycleProfileVertexListing profile)
    (actualCycleInventoryConjugacy vertices (numericCycleProfileVertexListing profile) permutation (numericCycleProfilePermutation profile)
      (same.trans (numeric_cycle_profile_permutation_inventory profile).symm))
    permutation (numericCycleProfilePermutation profile)
    (actual_cycle_inventory_conjugacy_commutes vertices (numericCycleProfileVertexListing profile) permutation
      (numericCycleProfilePermutation profile) (same.trans (numeric_cycle_profile_permutation_inventory profile).symm))

theorem election_numeric_focus_forest_ENTIRE_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity=second.multiplicity) :
    electionNumericFocusForestFixedNumber first=electionNumericFocusForestFixedNumber second :=
  election_numeric_focus_forest_ENTIRE_original_count_model (numericCycleProfileVertexListing first)
    (numericCycleProfilePermutation first) second ((numeric_cycle_profile_permutation_inventory first).trans same)

noncomputable def electionOriginalFocusForestCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionNumericFocusForestFixedNumber profile : Int) (numericCycleCentralizerFactor profile)

noncomputable def electionActualFocusForestCycleCoefficient (vertices : FiniteListing V) (permutation : LabelIso V V) : Rat :=
  mkRat (electionFocusForestFixedNumber vertices permutation : Int)
    (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))

theorem election_focus_forest_ENTIRE_actual_numeric_coefficient (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionActualFocusForestCycleCoefficient vertices permutation=
      electionOriginalFocusForestCycleCoefficient (actualPermutationNumericProfile vertices permutation) := by
  unfold electionActualFocusForestCycleCoefficient electionOriginalFocusForestCycleCoefficient
  rw [election_numeric_focus_forest_ENTIRE_original_count_model vertices permutation
    (actualPermutationNumericProfile vertices permutation) rfl]

/-- Exact normalization of an independent product of two actual fixed
populations, retaining the full physical centralizer ratio. -/
theorem election_focus_SET_ENTIRE_product_centralizer_ratio (a b left right parent : Nat)
    (leftPositive : 0<left) (rightPositive : 0<right) :
    mkRat ((a*b : Nat) : Int) parent=
      mkRat ((left*right : Nat) : Int) parent * mkRat (a : Int) left * mkRat (b : Int) right := by
  rw [Rat.mkRat_mul_mkRat,Rat.mkRat_mul_mkRat]
  have numerator : ((left*right : Nat) : Int)*(a : Int)*(b : Int)=((left*right : Nat) : Int)*((a*b : Nat) : Int) := by
    rw [Int.natCast_mul a b,Int.mul_assoc]
  rw [numerator,show parent*left*right=(left*right)*parent by simp only [Nat.mul_comm,Nat.mul_left_comm]]
  exact (Rat.mkRat_mul_left (Nat.ne_of_gt (Nat.mul_pos leftPositive rightPositive))).symm

noncomputable def electionActualFocusAdamsContent (vertices : FiniteListing V) (permutation : LabelIso V V) : Rat :=
  ((finListing vertices.elements.length).elements.map (fun length =>
    electionFocusAdamsSourceTerm vertices.elements.length (length.val+1)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)))).sum

/-- The complete literal Adams content for each ACTUAL selected support
counts its ENTIRE one-component-orbit forest population. -/
theorem election_focus_adams_content_ENTIRE_original_model (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) :
    mkRat (finiteCardinality ⟨electionFocusSingleOrbitAssemblyListing vertices permutation anchor⟩ : Int)
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))=
      electionActualFocusAdamsContent vertices permutation :=
  election_focus_single_orbit_ENTIRE_original_literal_source_adams_sum vertices (permutationOrbitListing vertices permutation)
    permutation (finiteOrbitPeriod vertices permutation) (finite_orbit_period_positive vertices permutation)
    (finitePermutationCycleAtlas vertices permutation) (actualPermutationNumericProfile vertices permutation)
    (permutation_orbit_inventory_atlas vertices (permutationOrbitListing vertices permutation) permutation
      (finiteOrbitPeriod vertices permutation) (finite_orbit_period_positive vertices permutation)
      (finitePermutationCycleAtlas vertices permutation)).symm anchor

theorem election_focus_SET_ENTIRE_sum_common_den {A : Type u} (labels : List A)
    (weight : A → Int) (den : Nat) (nonzero : den ≠ 0) :
    mkRat (labels.map weight).sum den=(labels.map (fun a => mkRat (weight a) den)).sum := by
  induction labels with
  | nil => simp only [List.map_nil,List.sum_nil,Rat.zero_mkRat]
  | cons a labels ih =>
    simp only [List.map_cons,List.sum_cons,mk_rat_common_den_add _ _ den nonzero,ih]

/-- The WHOLE original fixed forest coefficient obeys the complete
physical SET recurrence with the genuine literal Adams content and
independent fixed complement. ALL centralizer weights/supports remain;
no exponential or cycle-index grammar is assumed. -/
theorem election_focus_SET_ENTIRE_original_normalized_source_anchor_convolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) :
    electionActualFocusForestCycleCoefficient vertices permutation=
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (fun selected : AnchoredInvariantSelection permutation anchor =>
          let left := subtypeListing vertices selected.val.val
          let leftPermutation := invariantSubsetPermutation permutation selected.val
          let right := subtypeListing vertices (fun v => ¬ selected.val.val v)
          let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)
          mkRat ((numericCycleCentralizerFactor (actualPermutationNumericProfile left leftPermutation)*
            numericCycleCentralizerFactor (actualPermutationNumericProfile right rightPermutation) : Nat) : Int)
            (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) *
            electionActualFocusAdamsContent left leftPermutation * electionActualFocusForestCycleCoefficient right rightPermutation)).sum := by
  unfold electionActualFocusForestCycleCoefficient
  rw [election_focus_SET_ENTIRE_original_anchor_convolution vertices permutation anchor,←sum_map_nat_cast]
  refine (election_focus_SET_ENTIRE_sum_common_den (anchoredInvariantSelectionListing vertices permutation anchor).elements
    (fun selected : AnchoredInvariantSelection permutation anchor =>
      ((finiteCardinality ⟨electionFocusSingleOrbitAssemblyListing (subtypeListing vertices selected.val.val)
        (invariantSubsetPermutation permutation selected.val) ⟨anchor,selected.property⟩⟩ *
      electionFocusForestFixedNumber (subtypeListing vertices (fun v => ¬ selected.val.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)) : Nat) : Int))
    (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))
    (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _))).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  let left := subtypeListing vertices selected.val.val
  let leftPermutation := invariantSubsetPermutation permutation selected.val
  let right := subtypeListing vertices (fun v => ¬ selected.val.val v)
  let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)
  have normalized := election_focus_SET_ENTIRE_product_centralizer_ratio
    (finiteCardinality ⟨electionFocusSingleOrbitAssemblyListing left leftPermutation ⟨anchor,selected.property⟩⟩)
    (electionFocusForestFixedNumber right rightPermutation)
    (numericCycleCentralizerFactor (actualPermutationNumericProfile left leftPermutation))
    (numericCycleCentralizerFactor (actualPermutationNumericProfile right rightPermutation))
    (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))
    (numeric_cycle_centralizer_factor_positive _) (numeric_cycle_centralizer_factor_positive _)
  exact normalized.trans (congrArg (fun value =>
    mkRat ((numericCycleCentralizerFactor (actualPermutationNumericProfile left leftPermutation)*
      numericCycleCentralizerFactor (actualPermutationNumericProfile right rightPermutation) : Nat) : Int)
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) * value *
      electionActualFocusForestCycleCoefficient right rightPermutation)
      (election_focus_adams_content_ENTIRE_original_model left leftPermutation ⟨anchor,selected.property⟩))

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

/-- Exact empty SET base on the ORIGINAL physical focus domain. -/
theorem election_focus_SET_ENTIRE_empty_original_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (empty : ∀ _v : V,False) : electionFocusForestFixedNumber vertices permutation=1 := by
  let lift := fun assembly : FocusAssembly V =>
    (⟨assembly,(focus_assembly_empty_unique empty (transportFocusAssembly permutation assembly)).trans
      (focus_assembly_empty_unique empty assembly).symm⟩ :
      {assembly : FocusAssembly V // transportFocusAssembly permutation assembly=assembly})
  exact (cardinality_bijection ⟨subtypeListing (focusAssemblyListing vertices)
    (fun assembly => transportFocusAssembly permutation assembly=assembly)⟩ ⟨focusAssemblyListing vertices⟩
    Subtype.val lift (fun _ => Subtype.ext rfl) (fun _ => rfl)).trans (focus_assembly_count_empty vertices empty)

theorem election_focus_SET_ENTIRE_zero_weight_original_count (profile : NumericCycleProfile)
    (zero : numericCycleProfileWeight profile=0) : electionNumericFocusForestFixedNumber profile=1 :=
  election_focus_SET_ENTIRE_empty_original_count (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) (numeric_cycle_profile_zero_weight_empty profile zero)

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
universe u

/-- The exact normalized constant required by the SET exponential,
including arbitrary zero-weight profile representations. -/
theorem election_focus_SET_ENTIRE_zero_weight_original_coefficient (profile : NumericCycleProfile)
    (zero : numericCycleProfileWeight profile=0) : electionOriginalFocusForestCycleCoefficient profile=1 := by
  have centralizer : numericCycleCentralizerFactor profile=1 :=
    (numeric_centralizer_factor_profile_invariant profile emptyNumericCycleProfile
      ((numeric_cycle_profile_weight_zero_inventory profile).mp zero)).trans rfl
  unfold electionOriginalFocusForestCycleCoefficient
  rw [election_focus_SET_ENTIRE_zero_weight_original_count profile zero,centralizer]
  rfl

/-- Literal Adams content has the exact zero constant; no extra empty
component or branch/root choice occurs in the exponent. -/
theorem election_focus_SET_ENTIRE_empty_adams_content {V : Type u} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (zero : vertices.elements.length=0) : electionActualFocusAdamsContent vertices permutation=0 := by
  unfold electionActualFocusAdamsContent
  rw [zero]
  rfl

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

/-- ALL actual component-orbit periods, with the bound derived from the
original vertex weight; no period or return profile is omitted. -/
noncomputable def electionNumericFocusSingleOrbitWholeNumber (profile : NumericCycleProfile) : Nat :=
  NatPrefixSum (numericCycleProfileWeight profile) (electionNumericFocusSingleOrbitContent profile)

theorem election_focus_single_orbit_ENTIRE_original_numeric_model (vertices : FiniteListing V)
    (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) (anchor : V) :
    finiteCardinality ⟨electionFocusSingleOrbitAssemblyListing vertices permutation anchor⟩=
      electionNumericFocusSingleOrbitWholeNumber profile := by
  have size : vertices.elements.length=numericCycleProfileWeight profile :=
    (actual_permutation_numeric_profile_weight vertices permutation).symm.trans
      (numeric_cycle_profile_weight_invariant (actualPermutationNumericProfile vertices permutation) profile same)
  have periods := election_focus_single_orbit_ENTIRE_original_all_periods vertices permutation anchor
  refine periods.trans ?_
  change _=((finListing (numericCycleProfileWeight profile)).elements.map
    (fun length => electionNumericFocusSingleOrbitContent profile length.val)).sum
  rw [←size]
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  exact (election_exact_focus_single_orbit_ENTIRE_original_count vertices permutation length.val anchor).trans
    (election_numeric_focus_single_orbit_ENTIRE_content_model vertices (permutationOrbitListing vertices permutation)
      permutation (finiteOrbitPeriod vertices permutation) (finite_orbit_period_positive vertices permutation)
      (finitePermutationCycleAtlas vertices permutation) profile
      ((permutation_orbit_inventory_atlas vertices (permutationOrbitListing vertices permutation) permutation
        (finiteOrbitPeriod vertices permutation) (finite_orbit_period_positive vertices permutation)
        (finitePermutationCycleAtlas vertices permutation)).symm.trans same) length.val anchor)

theorem election_numeric_focus_single_orbit_ENTIRE_whole_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity=second.multiplicity) :
    electionNumericFocusSingleOrbitWholeNumber first=electionNumericFocusSingleOrbitWholeNumber second := by
  classical
  have cycles := numeric_cycle_profile_cycle_count_invariant first second same
  have weight := numeric_cycle_profile_weight_invariant first second same
  have divisible (period : Nat) : NumericCycleProfileDivisible first period ↔ NumericCycleProfileDivisible second period :=
    (numeric_cycle_profile_divisible_model (numericCycleProfileIndexListing first) (numericCycleProfileIndexLength first)
      first (numeric_cycle_profile_index_inventory first) period).trans
      (numeric_cycle_profile_divisible_model (numericCycleProfileIndexListing first) (numericCycleProfileIndexLength first)
        second ((numeric_cycle_profile_index_inventory first).trans same) period).symm
  unfold electionNumericFocusSingleOrbitWholeNumber NatPrefixSum
  rw [weight]
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  unfold electionNumericFocusSingleOrbitContent
  rw [cycles,propext (divisible (length.val+1))]
  by_cases empty : numericCycleProfileCycleCount second=0
  · rw [ite_eq_left empty,ite_eq_left empty]
  · rw [ite_eq_right empty,ite_eq_right empty]
    by_cases fits : NumericCycleProfileDivisible second (length.val+1)
    · rw [ite_eq_left fits,ite_eq_left fits]
      exact congrArg (fun count => (length.val+1)^(numericCycleProfileCycleCount second-1)*count)
        (election_numeric_focus_tree_ENTIRE_profile_invariant _ _
          (funext (fun size => congrFun same ((length.val+1)*size))))
    · rw [ite_eq_right fits,ite_eq_right fits]

noncomputable def electionNumericFocusOrbitForestMass (selected remainder : NumericCycleProfile) : Int :=
  (electionNumericFocusSingleOrbitWholeNumber selected : Int)*(electionNumericFocusForestFixedNumber remainder : Int)

theorem election_numeric_focus_orbit_forest_mass_ENTIRE_profile_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (left : firstSelected.multiplicity=secondSelected.multiplicity)
    (right : firstRemainder.multiplicity=secondRemainder.multiplicity) :
    electionNumericFocusOrbitForestMass firstSelected firstRemainder=
      electionNumericFocusOrbitForestMass secondSelected secondRemainder := by
  unfold electionNumericFocusOrbitForestMass
  rw [election_numeric_focus_single_orbit_ENTIRE_whole_profile_invariant firstSelected secondSelected left,
    election_numeric_focus_forest_ENTIRE_profile_invariant firstRemainder secondRemainder right]

/-- Every original physical anchor sees the SAME full selected support
mass; only membership of that anchor restricts the support sum. -/
theorem election_focus_SET_ENTIRE_original_profile_anchor_convolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) :
    (electionFocusForestFixedNumber vertices permutation : Int)=
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (fun selected : AnchoredInvariantSelection permutation anchor =>
          electionNumericFocusOrbitForestMass
            (actualPermutationNumericProfile (subtypeListing vertices selected.val.val)
              (invariantSubsetPermutation permutation selected.val))
            (actualPermutationNumericProfile (subtypeListing vertices (fun v => ¬ selected.val.val v))
              (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))))).sum := by
  have counts := congrArg (fun value : Nat => (value : Int))
    (election_focus_SET_ENTIRE_original_anchor_convolution vertices permutation anchor)
  refine counts.trans ?_
  rw [←sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  unfold electionNumericFocusOrbitForestMass
  rw [Int.natCast_mul]
  exact congr (congrArg Int.mul (congrArg (fun count : Nat => (count : Int))
    (election_focus_single_orbit_ENTIRE_original_numeric_model (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) _ rfl ⟨anchor,selected.property⟩)))
    (congrArg (fun count : Nat => (count : Int)) (election_numeric_focus_forest_ENTIRE_original_count_model
      (subtypeListing vertices (fun v => ¬ selected.val.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)) _ rfl))

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

theorem election_focus_SET_ENTIRE_sum_constant_integer {A : Type u} (labels : List A) (value : Int) :
    (labels.map (fun _ => value)).sum=(labels.length : Int)*value := by
  induction labels with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Int.natCast_zero,Int.zero_mul]
  | cons a labels ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    exact Int.add_comm _ _

noncomputable def electionPhysicalFocusOrbitForestMass (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) : Int :=
  electionNumericFocusOrbitForestMass
    (actualMarkedNumericProfile vertices permutation selected) (actualUnmarkedNumericProfile vertices permutation selected)

/-- Sum over EVERY actual physical anchor, then exchange the complete
support/anchor sums. Each support contributes exactly its vertex weight. -/
theorem election_focus_SET_ENTIRE_original_degree_support_convolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (vertices.elements.length : Int)*(electionFocusForestFixedNumber vertices permutation : Int)=
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        ((subtypeListing vertices selected.val).elements.length : Int)*
          electionPhysicalFocusOrbitForestMass vertices permutation selected)).sum := by
  classical
  let listing := invariantPredicateListing vertices permutation
  let weight := electionPhysicalFocusOrbitForestMass vertices permutation
  have atAnchor (anchor : V) : (electionFocusForestFixedNumber vertices permutation : Int)=
      (listing.elements.map (fun selected => if selected.val anchor then weight selected else 0)).sum :=
    (election_focus_SET_ENTIRE_original_profile_anchor_convolution vertices permutation anchor).trans
      (weighted_subtype_sum_integer listing (fun selected => selected.val anchor) weight)
  calc
    _ = (vertices.elements.map (fun _ => (electionFocusForestFixedNumber vertices permutation : Int))).sum :=
      (election_focus_SET_ENTIRE_sum_constant_integer vertices.elements _).symm
    _ = (vertices.elements.map (fun anchor =>
        (listing.elements.map (fun selected => if selected.val anchor then weight selected else 0)).sum)).sum :=
      congrArg List.sum (List.map_congr_left (fun anchor _ => atAnchor anchor))
    _ = (listing.elements.map (fun selected =>
        (vertices.elements.map (fun anchor => if selected.val anchor then weight selected else 0)).sum)).sum :=
      sum_map_exchange_integer vertices.elements listing.elements _
    _ = _ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro selected _
      exact (weighted_subtype_sum_integer vertices selected.val (fun _ => weight selected)).symm.trans
        (election_focus_SET_ENTIRE_sum_constant_integer (subtypeListing vertices selected.val).elements (weight selected))

noncomputable def electionNumericFocusSetDegreeMass (selected remainder : NumericCycleProfile) : Int :=
  (numericCycleProfileWeight selected : Int)*electionNumericFocusOrbitForestMass selected remainder

theorem election_numeric_focus_SET_degree_mass_ENTIRE_profile_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (left : firstSelected.multiplicity=secondSelected.multiplicity)
    (right : firstRemainder.multiplicity=secondRemainder.multiplicity) :
    electionNumericFocusSetDegreeMass firstSelected firstRemainder=electionNumericFocusSetDegreeMass secondSelected secondRemainder := by
  unfold electionNumericFocusSetDegreeMass
  rw [numeric_cycle_profile_weight_invariant firstSelected secondSelected left,
    election_numeric_focus_orbit_forest_mass_ENTIRE_profile_invariant firstSelected secondSelected firstRemainder secondRemainder left right]

/-- ENTIRE original SET count, now grouped over ALL independent numeric
cycle inventories. Repeated cycles contribute their EXACT binomial
multiplicity. The degree derivative is derived from original anchors. -/
theorem election_numeric_focus_SET_ENTIRE_original_degree_vector_recursion (profile : NumericCycleProfile) :
    (numericCycleProfileWeight profile : Int)*(electionNumericFocusForestFixedNumber profile : Int)=
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        numericCycleSelectionBinomial profile vector *
          electionNumericFocusSetDegreeMass (numericCycleSelectedProfile profile vector)
            (numericCycleRemainderProfile profile vector))).sum := by
  let vertices := numericCycleProfileVertexListing profile
  let permutation := numericCycleProfilePermutation profile
  have physical := election_focus_SET_ENTIRE_original_degree_support_convolution vertices permutation
  have weights : vertices.elements.length=numericCycleProfileWeight profile := numeric_cycle_profile_vertex_weight profile
  change (vertices.elements.length : Int)*(electionNumericFocusForestFixedNumber profile : Int)=_ at physical
  rw [weights] at physical
  refine physical.trans ?_
  have values : ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      ((subtypeListing vertices selected.val).elements.length : Int)*
        electionPhysicalFocusOrbitForestMass vertices permutation selected)).sum =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        electionNumericFocusSetDegreeMass (actualMarkedNumericProfile vertices permutation selected)
          (actualUnmarkedNumericProfile vertices permutation selected))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    exact congrArg (fun size : Nat => (size : Int)*electionPhysicalFocusOrbitForestMass vertices permutation selected)
      (actual_permutation_numeric_profile_weight (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected)).symm
  exact values.trans (numeric_invariant_profile_vector_sum profile electionNumericFocusSetDegreeMass
    election_numeric_focus_SET_degree_mass_ENTIRE_profile_invariant)

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal

/-- Full physical cycle centralizers exactly absorb the multiplicity of
ALL choices of repeated cycles in a selected support. -/
theorem election_focus_SET_ENTIRE_cycle_binomial_centralizer_scale (profile : NumericCycleProfile)
    (vector : NumericCycleSelectionVector profile) :
    (((finListing (profile.bound+1)).elements.map (fun length =>
        Binomial (profile.multiplicity length.val) (vector length).val)).prod *
      numericCycleCentralizerFactor (numericCycleSelectedProfile profile vector)) *
      numericCycleCentralizerFactor (numericCycleRemainderProfile profile vector)=numericCycleCentralizerFactor profile := by
  let labels := (finListing (profile.bound+1)).elements
  let binom := fun length : Fin (profile.bound+1) => Binomial (profile.multiplicity length.val) (vector length).val
  let leftF := fun length : Fin (profile.bound+1) => Factorial ((numericCycleSelectedProfile profile vector).multiplicity length.val)
  let rightF := fun length : Fin (profile.bound+1) => Factorial ((numericCycleRemainderProfile profile vector).multiplicity length.val)
  let wholeF := fun length : Fin (profile.bound+1) => Factorial (profile.multiplicity length.val)
  let leftP := fun length : Fin (profile.bound+1) => length.val^((numericCycleSelectedProfile profile vector).multiplicity length.val)
  let rightP := fun length : Fin (profile.bound+1) => length.val^((numericCycleRemainderProfile profile vector).multiplicity length.val)
  let wholeP := fun length : Fin (profile.bound+1) => length.val^(profile.multiplicity length.val)
  have factorials : (labels.map binom).prod*(labels.map leftF).prod*(labels.map rightF).prod=(labels.map wholeF).prod := by
    rw [←product_map_mul,←product_map_mul]
    apply congrArg List.prod
    apply List.map_congr_left
    intro length _
    change Binomial (profile.multiplicity length.val) (vector length).val *
      Factorial (numericCycleSelectionMultiplicity profile vector length.val) *
      Factorial (profile.multiplicity length.val-numericCycleSelectionMultiplicity profile vector length.val)=_
    rw [numeric_cycle_selection_multiplicity_at]
    exact binomial_factorial_identity _ _ (numeric_cycle_selection_bound profile vector length)
  have powers : (labels.map leftP).prod*(labels.map rightP).prod=(labels.map wholeP).prod := by
    rw [←product_map_mul]
    apply congrArg List.prod
    apply List.map_congr_left
    intro length _
    exact (Nat.pow_add length.val _ _).symm.trans
      (congrArg (fun exponent => length.val^exponent) (numeric_selection_profile_multiplicity_split profile vector length.val))
  change (labels.map binom).prod * ((labels.map leftF).prod*(labels.map leftP).prod) *
    ((labels.map rightF).prod*(labels.map rightP).prod)=(labels.map wholeF).prod*(labels.map wholeP).prod
  calc
    _ = ((labels.map binom).prod*(labels.map leftF).prod*(labels.map rightF).prod)*
        ((labels.map leftP).prod*(labels.map rightP).prod) := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    _ = _ := by rw [factorials,powers]

theorem election_focus_SET_ENTIRE_binomial_nat_cast (profile : NumericCycleProfile) (vector : NumericCycleSelectionVector profile) :
    numericCycleSelectionBinomial profile vector=
      ((((finListing (profile.bound+1)).elements.map (fun length =>
        Binomial (profile.multiplicity length.val) (vector length).val)).prod : Nat) : Int) :=
  product_map_nat_cast _ _

theorem election_focus_SET_ENTIRE_binomial_centralizer_rational_cell (profile : NumericCycleProfile)
    (vector : NumericCycleSelectionVector profile) (degree count rest : Nat) :
    mkRat (numericCycleSelectionBinomial profile vector*(degree : Int)*(count : Int)*(rest : Int))
        (numericCycleCentralizerFactor profile)=
      (degree : Rat)*mkRat (count : Int) (numericCycleCentralizerFactor (numericCycleSelectedProfile profile vector))*
        mkRat (rest : Int) (numericCycleCentralizerFactor (numericCycleRemainderProfile profile vector)) := by
  let binom := (((finListing (profile.bound+1)).elements.map (fun length =>
    Binomial (profile.multiplicity length.val) (vector length).val)).prod)
  let left := numericCycleCentralizerFactor (numericCycleSelectedProfile profile vector)
  let right := numericCycleCentralizerFactor (numericCycleRemainderProfile profile vector)
  have full : binom*left*right=numericCycleCentralizerFactor profile :=
    election_focus_SET_ENTIRE_cycle_binomial_centralizer_scale profile vector
  have nonzero : binom ≠ 0 := by
    intro zero
    have impossible : numericCycleCentralizerFactor profile=0 := by rw [←full,zero,Nat.zero_mul,Nat.zero_mul]
    exact Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile) impossible
  have castDegree : (degree : Rat)=mkRat (degree : Int) 1 := by
    simpa only [Rat.intCast_natCast] using (mk_rat_integer (degree : Int)).symm
  rw [election_focus_SET_ENTIRE_binomial_nat_cast,castDegree,Rat.mkRat_mul_mkRat,Rat.mkRat_mul_mkRat,Nat.one_mul]
  have denominator : numericCycleCentralizerFactor profile=binom*(left*right) := by rw [←full,Nat.mul_assoc]
  have numerator : (binom : Int)*(degree : Int)*(count : Int)*(rest : Int)=
      (binom : Int)*((degree : Int)*(count : Int)*(rest : Int)) := by simp only [Int.mul_assoc]
  change mkRat ((binom : Int)*(degree : Int)*(count : Int)*(rest : Int)) (numericCycleCentralizerFactor profile)=_
  rw [denominator,numerator]
  exact Rat.mkRat_mul_left nonzero

noncomputable def electionOriginalFocusAdamsContentCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionNumericFocusSingleOrbitWholeNumber profile : Int) (numericCycleCentralizerFactor profile)

/-- ALL original normalized focus SET coefficients satisfy the genuine
multivariate total-degree Euler equation. Each COMPLETE subinventory
occurs once; original repeated-cycle binomials and actual centralizers
cancel exactly. No exponential or cycle-index grammar is a premise. -/
theorem election_numeric_focus_SET_ENTIRE_original_normalized_EULER_recursion (profile : NumericCycleProfile) :
    (numericCycleProfileWeight profile : Rat)*electionOriginalFocusForestCycleCoefficient profile=
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        (numericCycleProfileWeight (numericCycleSelectedProfile profile vector) : Rat)*
          electionOriginalFocusAdamsContentCoefficient (numericCycleSelectedProfile profile vector)*
          electionOriginalFocusForestCycleCoefficient (numericCycleRemainderProfile profile vector))).sum := by
  have castDegree : (numericCycleProfileWeight profile : Rat)=mkRat (numericCycleProfileWeight profile : Int) 1 := by
    simpa only [Rat.intCast_natCast] using (mk_rat_integer (numericCycleProfileWeight profile : Int)).symm
  unfold electionOriginalFocusForestCycleCoefficient
  rw [castDegree,Rat.mkRat_mul_mkRat,Nat.one_mul,election_numeric_focus_SET_ENTIRE_original_degree_vector_recursion,
    sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  unfold electionNumericFocusSetDegreeMass electionNumericFocusOrbitForestMass electionOriginalFocusAdamsContentCoefficient
  exact (congrArg (fun numerator => mkRat numerator (numericCycleCentralizerFactor profile))
    (Int.mul_assoc (numericCycleSelectionBinomial profile vector)
      (numericCycleProfileWeight (numericCycleSelectedProfile profile vector) : Int)
      ((electionNumericFocusSingleOrbitWholeNumber (numericCycleSelectedProfile profile vector) : Int)*
        (electionNumericFocusForestFixedNumber (numericCycleRemainderProfile profile vector) : Int))).symm).trans
      (by
        rw [←Int.mul_assoc]
        exact election_focus_SET_ENTIRE_binomial_centralizer_rational_cell profile vector _ _ _)

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal

/-- The exponent coefficient is the ENTIRE literal source Adams loop,
with its true tree coefficients and actual degree guard, at EVERY input. -/
theorem election_original_focus_adams_coefficient_ENTIRE_literal_source (profile : NumericCycleProfile) :
    electionOriginalFocusAdamsContentCoefficient profile=
      ((finListing (numericCycleProfileWeight profile)).elements.map (fun length =>
        electionFocusAdamsSourceTerm (numericCycleProfileWeight profile) (length.val+1)
          (unrestrictedCycleProfileWord profile))).sum := by
  by_cases zero : numericCycleProfileWeight profile=0
  · unfold electionOriginalFocusAdamsContentCoefficient electionNumericFocusSingleOrbitWholeNumber NatPrefixSum
    rw [zero]
    exact Rat.zero_mkRat _
  · have positive : 0<numericCycleProfileWeight profile := Nat.pos_of_ne_zero zero
    obtain ⟨anchor⟩ := numeric_cycle_profile_vertices_nonempty profile positive
    let vertices := numericCycleProfileVertexListing profile
    let permutation := numericCycleProfilePermutation profile
    have count := election_focus_single_orbit_ENTIRE_original_numeric_model vertices permutation profile
      (numeric_cycle_profile_permutation_inventory profile) anchor
    have source := election_focus_single_orbit_ENTIRE_original_literal_source_adams_sum vertices
      (numericCycleProfileIndexListing profile) permutation (numericCycleProfileIndexLength profile)
      (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) profile
      (numeric_cycle_profile_index_inventory profile) anchor
    have size : vertices.elements.length=numericCycleProfileWeight profile := numeric_cycle_profile_vertex_weight profile
    rw [size] at source
    exact (congrArg (fun value : Nat => mkRat (value : Int) (numericCycleCentralizerFactor profile)) count.symm).trans source

/-- WHOLE original fixed forests, normalized, obey the complete literal
MSET-exponent Euler equation on ALL cycle inventories, with no assumed
grammar, fixed-child surrogate or finite-prefix substitute. -/
theorem election_numeric_focus_SET_ENTIRE_original_literal_source_EULER_recursion (profile : NumericCycleProfile) :
    (numericCycleProfileWeight profile : Rat)*electionOriginalFocusForestCycleCoefficient profile=
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        let selected := numericCycleSelectedProfile profile vector
        (numericCycleProfileWeight selected : Rat)*
          ((finListing (numericCycleProfileWeight selected)).elements.map (fun length =>
            electionFocusAdamsSourceTerm (numericCycleProfileWeight selected) (length.val+1)
              (unrestrictedCycleProfileWord selected))).sum *
          electionOriginalFocusForestCycleCoefficient (numericCycleRemainderProfile profile vector))).sum := by
  refine (election_numeric_focus_SET_ENTIRE_original_normalized_EULER_recursion profile).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  exact congrArg (fun value => (numericCycleProfileWeight (numericCycleSelectedProfile profile vector) : Rat)*value*
    electionOriginalFocusForestCycleCoefficient (numericCycleRemainderProfile profile vector))
    (election_original_focus_adams_coefficient_ENTIRE_literal_source (numericCycleSelectedProfile profile vector))

/-- ALL coefficients are uniquely determined by the PROVED original
Euler equation and exact empty base. Applying this to exp0 still requires
proving exp0's literal coefficient equations; no such premise is assumed
for the original forest population or promoted to a completed row. -/
theorem election_focus_SET_ENTIRE_original_EULER_solution_unique (candidate : NumericCycleProfile → Rat)
    (empty : ∀ profile,numericCycleProfileWeight profile=0 → candidate profile=1)
    (equation : ∀ profile,(numericCycleProfileWeight profile : Rat)*candidate profile=
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        (numericCycleProfileWeight (numericCycleSelectedProfile profile vector) : Rat)*
          electionOriginalFocusAdamsContentCoefficient (numericCycleSelectedProfile profile vector)*
          candidate (numericCycleRemainderProfile profile vector))).sum) :
    ∀ profile,candidate profile=electionOriginalFocusForestCycleCoefficient profile := by
  have all : ∀ n,∀ profile,numericCycleProfileWeight profile=n →
      candidate profile=electionOriginalFocusForestCycleCoefficient profile := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro profile size
      by_cases zero : numericCycleProfileWeight profile=0
      · exact (empty profile zero).trans (election_focus_SET_ENTIRE_zero_weight_original_coefficient profile zero).symm
      · have positive : 0<numericCycleProfileWeight profile := Nat.pos_of_ne_zero zero
        have terms : ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
            (numericCycleProfileWeight (numericCycleSelectedProfile profile vector) : Rat)*
              electionOriginalFocusAdamsContentCoefficient (numericCycleSelectedProfile profile vector)*
              candidate (numericCycleRemainderProfile profile vector))).sum=
            ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
            (numericCycleProfileWeight (numericCycleSelectedProfile profile vector) : Rat)*
              electionOriginalFocusAdamsContentCoefficient (numericCycleSelectedProfile profile vector)*
              electionOriginalFocusForestCycleCoefficient (numericCycleRemainderProfile profile vector))).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro vector _
          by_cases selectedEmpty : numericCycleProfileWeight (numericCycleSelectedProfile profile vector)=0
          · rw [selectedEmpty]
            change (0 : Rat)*_*_=(0 : Rat)*_*_
            simp only [Rat.zero_mul]
          · have split := numeric_selection_profile_weight_split profile vector
            have smaller : numericCycleProfileWeight (numericCycleRemainderProfile profile vector)<n := by omega
            rw [ih (numericCycleProfileWeight (numericCycleRemainderProfile profile vector)) smaller
              (numericCycleRemainderProfile profile vector) rfl]
        have same := (equation profile).trans (terms.trans
          (election_numeric_focus_SET_ENTIRE_original_normalized_EULER_recursion profile).symm)
        have scaled := congrArg (fun value : Rat => mkRat 1 (numericCycleProfileWeight profile)*value) same
        rw [←Rat.mul_assoc,rational_reciprocal_nat_cancel _ positive,Rat.one_mul,
          ←Rat.mul_assoc,rational_reciprocal_nat_cancel _ positive,Rat.one_mul] at scaled
        exact scaled
  exact fun profile => all (numericCycleProfileWeight profile) profile rfl

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal

/-- A TRUE positive tree atom cannot inhabit an empty physical carrier. -/
theorem election_numeric_focus_tree_ENTIRE_zero_weight_count (profile : NumericCycleProfile)
    (zero : numericCycleProfileWeight profile=0) : electionNumericFocusTreeFixedNumber profile=0 := by
  apply cardinality_empty ⟨electionFocusReturnFixedListing (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile)⟩
  intro atom
  obtain ⟨root,_⟩ := atom.val.property
  exact numeric_cycle_profile_zero_weight_empty profile zero root

theorem election_original_focus_tree_ENTIRE_zero_weight_coefficient (profile : NumericCycleProfile)
    (zero : numericCycleProfileWeight profile=0) : electionOriginalFocusTreeCycleCoefficient profile=0 := by
  unfold electionOriginalFocusTreeCycleCoefficient
  rw [election_numeric_focus_tree_ENTIRE_zero_weight_count profile zero]
  exact Rat.zero_mkRat _

theorem election_original_focus_tree_ENTIRE_empty_word_coefficient : electionOriginalFocusTreeWordCoefficient []=0 := by
  have positive : ∀ length,length ∈ ([] : List Nat) → 0<length := by intro length member; cases member
  unfold electionOriginalFocusTreeWordCoefficient
  rw [dite_eq_left positive]
  exact election_original_focus_tree_ENTIRE_zero_weight_coefficient (standaloneUnlabeledWordProfile [] positive)
    (standalone_unlabeled_word_profile_mass [] positive)

/-- At any source bound, impossible Adams periods have ZERO coefficient.
This includes the empty monomial, whose true positive-tree count is zero. -/
theorem election_focus_adams_source_ENTIRE_period_above_degree (bound period : Nat) (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (above : word.sum<period) :
    electionFocusAdamsSourceTerm bound period word=0 := by
  classical
  cases word with
  | nil =>
    unfold electionFocusAdamsSourceTerm standaloneUnlabeledQuotientWord
    rw [ite_eq_left ⟨Nat.zero_le bound,by intro length member; cases member⟩]
    have empty : sortedMassList (([] : List Nat).map (fun length => length/period))=[] := by
      apply List.length_eq_zero_iff.mp
      exact sorted_mass_list_length _
    rw [empty]
    change mkRat 1 period*electionOriginalFocusTreeWordCoefficient []=0
    rw [election_original_focus_tree_ENTIRE_empty_word_coefficient,Rat.mul_zero]
  | cons head tail =>
    have impossible : ¬ ((head::tail).sum ≤ bound ∧ ∀ length,length ∈ head::tail → period ∣ length) := by
      intro fits
      have lower : period ≤ head := Nat.le_of_dvd (positive head List.mem_cons_self) (fits.2 head List.mem_cons_self)
      exact Nat.not_le_of_lt above (Nat.le_trans lower (nat_member_le_list_sum List.mem_cons_self))
    unfold electionFocusAdamsSourceTerm
    rw [ite_eq_right impossible]

theorem election_focus_adams_source_ENTIRE_bound_congr (first second period : Nat) (word : List Nat)
    (left : word.sum ≤ first) (right : word.sum ≤ second) :
    electionFocusAdamsSourceTerm first period word=electionFocusAdamsSourceTerm second period word := by
  classical
  unfold electionFocusAdamsSourceTerm
  by_cases fits : ∀ length,length ∈ word → period ∣ length
  · rw [ite_eq_left ⟨left,fits⟩,ite_eq_left ⟨right,fits⟩]
  · rw [ite_eq_right (fun valid => fits valid.2),ite_eq_right (fun valid => fits valid.2)]

noncomputable def electionLiteralFocusAdamsContentAt (bound : Nat) (profile : NumericCycleProfile) : Rat :=
  ((finListing bound).elements.map (fun length => electionFocusAdamsSourceTerm bound (length.val+1)
    (unrestrictedCycleProfileWord profile))).sum

/-- EVERY global source cutoff N computes the TRUE full Adams coefficient
at every monomial of degree ≤ N. Periods above its actual degree vanish;
this is an all-order support theorem, never a finite-prefix substitute. -/
theorem election_literal_focus_adams_content_ENTIRE_all_bounds (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile ≤ bound) :
    electionLiteralFocusAdamsContentAt bound profile=electionOriginalFocusAdamsContentCoefficient profile := by
  let word := unrestrictedCycleProfileWord profile
  have weight : word.sum=numericCycleProfileWeight profile := unrestricted_profile_word_weight profile
  have left : word.sum ≤ bound := by rw [weight]; exact bounded
  have truncated := rat_prefix_sum_truncate (fun length => electionFocusAdamsSourceTerm bound (length+1) word)
    (numericCycleProfileWeight profile) bound bounded (by
      intro length lower _
      exact election_focus_adams_source_ENTIRE_period_above_degree bound (length+1) word
        (unrestricted_profile_word_positive profile) (by rw [weight]; omega))
  refine truncated.trans ?_
  have coefficients := rat_prefix_sum_congr (numericCycleProfileWeight profile)
    (fun length => electionFocusAdamsSourceTerm bound (length+1) word)
    (fun length => electionFocusAdamsSourceTerm (numericCycleProfileWeight profile) (length+1) word)
    (fun length _ => election_focus_adams_source_ENTIRE_bound_congr bound (numericCycleProfileWeight profile)
      (length+1) word left (Nat.le_of_eq weight))
  exact coefficients.trans (election_original_focus_adams_coefficient_ENTIRE_literal_source profile).symm

/-- The ENTIRE original normalized SET Euler equation uses the SAME
global source bound at every selected monomial, as the literal mset loop
does. All cycle subinventories, repetitions and zero constants retained. -/
theorem election_numeric_focus_SET_ENTIRE_original_GLOBAL_source_EULER_recursion (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile ≤ bound) :
    (numericCycleProfileWeight profile : Rat)*electionOriginalFocusForestCycleCoefficient profile=
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        (numericCycleProfileWeight (numericCycleSelectedProfile profile vector) : Rat)*
          electionLiteralFocusAdamsContentAt bound (numericCycleSelectedProfile profile vector)*
          electionOriginalFocusForestCycleCoefficient (numericCycleRemainderProfile profile vector))).sum := by
  refine (election_numeric_focus_SET_ENTIRE_original_normalized_EULER_recursion profile).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  exact congrArg (fun value => (numericCycleProfileWeight (numericCycleSelectedProfile profile vector) : Rat)*value*
    electionOriginalFocusForestCycleCoefficient (numericCycleRemainderProfile profile vector))
    (election_literal_focus_adams_content_ENTIRE_all_bounds bound (numericCycleSelectedProfile profile vector)
      (Nat.le_trans (numeric_selected_profile_weight_le profile vector) bounded)).symm

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

abbrev ElectionRationalCycleTable := List (List Nat × Rat)

def electionRationalCycleGet : ElectionRationalCycleTable → List Nat → Rat
  | [],_ => 0
  | entry::rest,key => if entry.fst=key then entry.snd else electionRationalCycleGet rest key

def electionRationalCycleInsert (added : List Nat × Rat) : ElectionRationalCycleTable → ElectionRationalCycleTable
  | [] => [added]
  | entry::rest => if entry.fst=added.fst then (entry.fst,entry.snd+added.snd)::rest
    else entry::electionRationalCycleInsert added rest

/-- Literal dict[key] = dict.get(key,0) + added; existing key order retained. -/
theorem election_rational_cycle_ENTIRE_insert_get (added : List Nat × Rat)
    (table : ElectionRationalCycleTable) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleInsert added table) key=
      electionRationalCycleGet table key+(if added.fst=key then added.snd else 0) := by
  induction table with
  | nil => simp [electionRationalCycleInsert,electionRationalCycleGet,Rat.zero_add]
  | cons entry rest ih =>
    by_cases same : entry.fst=added.fst
    · by_cases target : entry.fst=key
      · have addedTarget := same.symm.trans target
        simp only [electionRationalCycleInsert,ite_eq_left same,electionRationalCycleGet,ite_eq_left target,ite_eq_left addedTarget]
      · have addedTarget : added.fst ≠ key := fun equal => target (same.trans equal)
        simp only [electionRationalCycleInsert,ite_eq_left same,electionRationalCycleGet,ite_eq_right target,
          ite_eq_right addedTarget,Rat.add_zero]
    · by_cases target : entry.fst=key
      · have addedTarget : added.fst ≠ key := fun equal => same (target.trans equal.symm)
        simp only [electionRationalCycleInsert,ite_eq_right same,electionRationalCycleGet,ite_eq_left target,
          ite_eq_right addedTarget,Rat.add_zero]
      · simp only [electionRationalCycleInsert,ite_eq_right same,electionRationalCycleGet,ite_eq_right target,ih]

def electionRationalCycleUnique (table : ElectionRationalCycleTable) : Prop := (table.map Prod.fst).Nodup

theorem election_rational_cycle_ENTIRE_insert_keys (added : List Nat × Rat) (table : ElectionRationalCycleTable)
    (key : List Nat) (member : key ∈ (electionRationalCycleInsert added table).map Prod.fst) :
    key=added.fst ∨ key ∈ table.map Prod.fst := by
  induction table with
  | nil => exact Or.inl (List.mem_singleton.mp member)
  | cons entry rest ih =>
    by_cases same : entry.fst=added.fst
    · rw [electionRationalCycleInsert,ite_eq_left same,List.map_cons] at member
      exact Or.inr member
    · rw [electionRationalCycleInsert,ite_eq_right same,List.map_cons] at member
      rcases List.mem_cons.mp member with first | later
      · exact Or.inr (List.mem_cons.mpr (Or.inl first))
      · exact (ih later).imp_right (List.mem_cons_of_mem _)

theorem election_rational_cycle_ENTIRE_insert_unique (added : List Nat × Rat) (table : ElectionRationalCycleTable)
    (unique : electionRationalCycleUnique table) : electionRationalCycleUnique (electionRationalCycleInsert added table) := by
  induction table with
  | nil => simp [electionRationalCycleUnique,electionRationalCycleInsert]
  | cons entry rest ih =>
    have parts := List.nodup_cons.mp unique
    by_cases same : entry.fst=added.fst
    · simpa only [electionRationalCycleInsert,ite_eq_left same,electionRationalCycleUnique,List.map_cons] using unique
    · rw [electionRationalCycleInsert,ite_eq_right same]
      apply List.nodup_cons.mpr
      constructor
      · intro member
        rcases election_rational_cycle_ENTIRE_insert_keys added rest entry.fst member with addedKey | oldKey
        · exact same addedKey
        · exact parts.1 oldKey
      · exact ih parts.2

theorem election_rational_cycle_ENTIRE_absent_get (table : ElectionRationalCycleTable) (key : List Nat)
    (absent : key ∉ table.map Prod.fst) : electionRationalCycleGet table key=0 := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    have different : entry.fst ≠ key := fun same => absent (List.mem_cons.mpr (Or.inl same.symm))
    rw [electionRationalCycleGet,ite_eq_right different]
    exact ih (fun member => absent (List.mem_cons_of_mem _ member))

def electionRationalCycleClean (bound : Nat) (table : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  table.filter (fun entry => decide (entry.snd ≠ 0 ∧ entry.fst.sum ≤ bound))

theorem election_rational_cycle_ENTIRE_clean_cons (bound : Nat) (entry : List Nat × Rat) (rest : ElectionRationalCycleTable) :
    electionRationalCycleClean bound (entry::rest)=
      if entry.snd ≠ 0 ∧ entry.fst.sum ≤ bound then entry::electionRationalCycleClean bound rest
      else electionRationalCycleClean bound rest := by
  by_cases keep : entry.snd ≠ 0 ∧ entry.fst.sum ≤ bound <;> simp [electionRationalCycleClean,keep]

theorem election_rational_cycle_ENTIRE_clean_unique (bound : Nat) (table : ElectionRationalCycleTable)
    (unique : electionRationalCycleUnique table) : electionRationalCycleUnique (electionRationalCycleClean bound table) := by
  exact List.pairwise_map.mpr (List.Pairwise.filter _ (List.pairwise_map.mp unique))

theorem election_rational_cycle_ENTIRE_clean_get (bound : Nat) (table : ElectionRationalCycleTable)
    (unique : electionRationalCycleUnique table) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleClean bound table) key=
      if key.sum ≤ bound then electionRationalCycleGet table key else 0 := by
  induction table with
  | nil => simp [electionRationalCycleClean,electionRationalCycleGet]
  | cons entry rest ih =>
    have parts := List.nodup_cons.mp unique
    rw [election_rational_cycle_ENTIRE_clean_cons]
    by_cases target : entry.fst=key
    · subst key
      have absent := election_rational_cycle_ENTIRE_absent_get rest entry.fst parts.1
      by_cases bounded : entry.fst.sum ≤ bound
      · by_cases zero : entry.snd=0
        · rw [ite_eq_right (fun keep => keep.1 zero)]
          simp only [electionRationalCycleGet,ite_eq_left bounded,ite_true,zero]
          simpa only [ite_eq_left bounded,absent] using ih parts.2
        · rw [ite_eq_left ⟨zero,bounded⟩]
          simp only [electionRationalCycleGet,ite_eq_left bounded,ite_true]
      · rw [ite_eq_right (fun keep => bounded keep.2)]
        simp only [ite_eq_right bounded]
        simpa only [ite_eq_right bounded] using ih parts.2
    · by_cases keep : entry.snd ≠ 0 ∧ entry.fst.sum ≤ bound
      · rw [ite_eq_left keep]
        simpa only [electionRationalCycleGet,ite_eq_right target] using ih parts.2
      · rw [ite_eq_right keep]
        simpa only [electionRationalCycleGet,ite_eq_right target] using ih parts.2

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal

def electionRationalCycleCoefficient (table : ElectionRationalCycleTable) (key : List Nat) : Rat :=
  (table.map (fun entry => if entry.fst=key then entry.snd else 0)).sum

theorem election_rational_cycle_ENTIRE_absent_coefficient (table : ElectionRationalCycleTable) (key : List Nat)
    (absent : key ∉ table.map Prod.fst) : electionRationalCycleCoefficient table key=0 := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    have different : entry.fst ≠ key := fun same => absent (List.mem_cons.mpr (Or.inl same.symm))
    change (if entry.fst=key then entry.snd else 0)+electionRationalCycleCoefficient rest key=0
    rw [ite_eq_right different,ih (fun member => absent (List.mem_cons_of_mem _ member)),Rat.zero_add]

/-- On actual dictionaries, literal first/default get equals the complete
coefficient sum; uniqueness is proved for every source output below. -/
theorem election_rational_cycle_ENTIRE_coefficient_actual_get (table : ElectionRationalCycleTable)
    (unique : electionRationalCycleUnique table) (key : List Nat) :
    electionRationalCycleCoefficient table key=electionRationalCycleGet table key := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    have parts := List.nodup_cons.mp unique
    change (if entry.fst=key then entry.snd else 0)+electionRationalCycleCoefficient rest key=_
    by_cases same : entry.fst=key
    · have absent : key ∉ rest.map Prod.fst := same ▸ parts.1
      rw [ite_eq_left same,election_rational_cycle_ENTIRE_absent_coefficient rest key absent,Rat.add_zero]
      exact (ite_eq_left same).symm
    · rw [ite_eq_right same,Rat.zero_add,ih parts.2]
      exact (ite_eq_right same).symm

def electionRationalCycleAccumulate (entries initial : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  entries.foldl (fun current entry => electionRationalCycleInsert entry current) initial

theorem election_rational_cycle_ENTIRE_accumulate_unique (entries initial : ElectionRationalCycleTable)
    (unique : electionRationalCycleUnique initial) : electionRationalCycleUnique (electionRationalCycleAccumulate entries initial) := by
  induction entries generalizing initial with
  | nil => exact unique
  | cons entry rest ih => exact ih _ (election_rational_cycle_ENTIRE_insert_unique entry initial unique)

theorem election_rational_cycle_ENTIRE_accumulate_get (entries initial : ElectionRationalCycleTable) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleAccumulate entries initial) key=
      electionRationalCycleGet initial key+electionRationalCycleCoefficient entries key := by
  induction entries generalizing initial with
  | nil => exact (Rat.add_zero _).symm
  | cons entry rest ih =>
    change electionRationalCycleGet (electionRationalCycleAccumulate rest (electionRationalCycleInsert entry initial)) key=_
    rw [ih,election_rational_cycle_ENTIRE_insert_get]
    exact Rat.add_assoc _ _ _

theorem election_rational_cycle_ENTIRE_coefficient_append (first second : ElectionRationalCycleTable) (key : List Nat) :
    electionRationalCycleCoefficient (first++second) key=
      electionRationalCycleCoefficient first key+electionRationalCycleCoefficient second key := by
  unfold electionRationalCycleCoefficient
  rw [List.map_append,List.sum_append]

theorem election_rational_cycle_ENTIRE_coefficient_flatten (tables : List ElectionRationalCycleTable) (key : List Nat) :
    electionRationalCycleCoefficient (tables.flatMap id) key=
      (tables.map (fun table => electionRationalCycleCoefficient table key)).sum := by
  induction tables with
  | nil => rfl
  | cons table rest ih =>
    change electionRationalCycleCoefficient (table++rest.flatMap id) key=_
    rw [election_rational_cycle_ENTIRE_coefficient_append,ih]
    rfl

def electionRationalCycleAdd (bound : Nat) (tables : List ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound (electionRationalCycleAccumulate (tables.flatMap id) [])

theorem election_rational_cycle_ENTIRE_add_unique (bound : Nat) (tables : List ElectionRationalCycleTable) :
    electionRationalCycleUnique (electionRationalCycleAdd bound tables) :=
  election_rational_cycle_ENTIRE_clean_unique _ _ (election_rational_cycle_ENTIRE_accumulate_unique _ _ (List.nodup_nil))

theorem election_rational_cycle_ENTIRE_add_get (bound : Nat) (tables : List ElectionRationalCycleTable)
    (unique : ∀ table,table ∈ tables → electionRationalCycleUnique table) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleAdd bound tables) key=
      if key.sum ≤ bound then (tables.map (fun table => electionRationalCycleGet table key)).sum else 0 := by
  unfold electionRationalCycleAdd
  rw [election_rational_cycle_ENTIRE_clean_get _ _
    (election_rational_cycle_ENTIRE_accumulate_unique (tables.flatMap id) [] List.nodup_nil),
    election_rational_cycle_ENTIRE_accumulate_get,election_rational_cycle_ENTIRE_coefficient_flatten]
  change (if key.sum ≤ bound then 0+_ else 0)=_
  rw [Rat.zero_add]
  by_cases bounded : key.sum ≤ bound
  · rw [ite_eq_left bounded,ite_eq_left bounded]
    exact congrArg List.sum (List.map_congr_left (fun table member =>
      election_rational_cycle_ENTIRE_coefficient_actual_get table (unique table member) key))
  · rw [ite_eq_right bounded,ite_eq_right bounded]

def electionRationalCycleScale (bound : Nat) (table : ElectionRationalCycleTable) (scalar : Rat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound (table.map (fun entry => (entry.fst,scalar*entry.snd)))

theorem election_rational_cycle_ENTIRE_scale_unique (bound : Nat) (table : ElectionRationalCycleTable) (scalar : Rat)
    (unique : electionRationalCycleUnique table) : electionRationalCycleUnique (electionRationalCycleScale bound table scalar) := by
  apply election_rational_cycle_ENTIRE_clean_unique
  change ((table.map (fun entry => (entry.fst,scalar*entry.snd))).map Prod.fst).Nodup
  simpa only [List.map_map,Function.comp_def,electionRationalCycleUnique] using unique

theorem election_rational_cycle_ENTIRE_scaled_raw_get (table : ElectionRationalCycleTable) (scalar : Rat) (key : List Nat) :
    electionRationalCycleGet (table.map (fun entry => (entry.fst,scalar*entry.snd))) key=
      scalar*electionRationalCycleGet table key := by
  induction table with
  | nil => exact (Rat.mul_zero _).symm
  | cons entry rest ih =>
    by_cases same : entry.fst=key
    · simp only [List.map_cons,electionRationalCycleGet,ite_eq_left same]
    · simp only [List.map_cons,electionRationalCycleGet,ite_eq_right same,ih]

theorem election_rational_cycle_ENTIRE_scale_get (bound : Nat) (table : ElectionRationalCycleTable) (scalar : Rat)
    (unique : electionRationalCycleUnique table) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleScale bound table scalar) key=
      if key.sum ≤ bound then scalar*electionRationalCycleGet table key else 0 := by
  have scaled : electionRationalCycleUnique (table.map (fun entry => (entry.fst,scalar*entry.snd))) := by
    change ((table.map (fun entry => (entry.fst,scalar*entry.snd))).map Prod.fst).Nodup
    simpa only [List.map_map,Function.comp_def,electionRationalCycleUnique] using unique
  exact (election_rational_cycle_ENTIRE_clean_get bound _ scaled key).trans
    (congrArg (fun value => if key.sum ≤ bound then value else 0) (election_rational_cycle_ENTIRE_scaled_raw_get table scalar key))

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal

def electionRationalCycleMulTerms (bound : Nat) (first second : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  first.flatMap (fun p => (second.filter (fun q => decide (p.fst.sum+q.fst.sum ≤ bound))).map
    (fun q => (sortedMassList (p.fst++q.fst),p.snd*q.snd)))

/-- Literal source Cauchy double loop, sorted tuple key, get-plus write,
exact degree guard and final zero cleaning. -/
def electionRationalCycleMul (bound : Nat) (first second : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound (electionRationalCycleAccumulate (electionRationalCycleMulTerms bound first second) [])

theorem election_rational_cycle_ENTIRE_mul_unique (bound : Nat) (first second : ElectionRationalCycleTable) :
    electionRationalCycleUnique (electionRationalCycleMul bound first second) :=
  election_rational_cycle_ENTIRE_clean_unique _ _
    (election_rational_cycle_ENTIRE_accumulate_unique _ [] List.nodup_nil)

theorem election_rational_cycle_ENTIRE_coefficient_flatMap {A : Type} (labels : List A)
    (parts : A → ElectionRationalCycleTable) (key : List Nat) :
    electionRationalCycleCoefficient (labels.flatMap parts) key=
      (labels.map (fun label => electionRationalCycleCoefficient (parts label) key)).sum := by
  induction labels with
  | nil => rfl
  | cons label labels ih =>
    change electionRationalCycleCoefficient (parts label++labels.flatMap parts) key=_
    rw [election_rational_cycle_ENTIRE_coefficient_append,ih]
    rfl

/-- The actual multiply getter accounts for EVERY original item pair,
including collisions, zero cancellations and the source cutoff. -/
theorem election_rational_cycle_ENTIRE_mul_get (bound : Nat) (first second : ElectionRationalCycleTable) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleMul bound first second) key=
      if key.sum ≤ bound then
        (first.map (fun p => ((second.filter (fun q => decide (p.fst.sum+q.fst.sum ≤ bound))).map
          (fun q => if sortedMassList (p.fst++q.fst)=key then p.snd*q.snd else 0)).sum)).sum else 0 := by
  unfold electionRationalCycleMul
  rw [election_rational_cycle_ENTIRE_clean_get _ _
    (election_rational_cycle_ENTIRE_accumulate_unique _ [] List.nodup_nil),election_rational_cycle_ENTIRE_accumulate_get]
  change (if key.sum ≤ bound then 0+_ else 0)=_
  rw [Rat.zero_add]
  by_cases bounded : key.sum ≤ bound
  · rw [ite_eq_left bounded,ite_eq_left bounded]
    unfold electionRationalCycleMulTerms
    rw [election_rational_cycle_ENTIRE_coefficient_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    unfold electionRationalCycleCoefficient
    rw [List.map_map]
    rfl
  · rw [ite_eq_right bounded,ite_eq_right bounded]

def electionRationalCycleOne : ElectionRationalCycleTable := [([],1)]

theorem election_rational_cycle_ENTIRE_one_unique : electionRationalCycleUnique electionRationalCycleOne := by
  exact List.nodup_cons.mpr ⟨List.not_mem_nil,List.nodup_nil⟩

def electionRationalCyclePower (bound : Nat) (content : ElectionRationalCycleTable) : Nat → ElectionRationalCycleTable
  | 0 => electionRationalCycleOne
  | steps+1 => electionRationalCycleMul bound (electionRationalCyclePower bound content steps) content

theorem election_rational_cycle_ENTIRE_power_unique (bound : Nat) (content : ElectionRationalCycleTable) (steps : Nat) :
    electionRationalCycleUnique (electionRationalCyclePower bound content steps) := by
  cases steps with
  | zero => exact election_rational_cycle_ENTIRE_one_unique
  | succ steps => exact election_rational_cycle_ENTIRE_mul_unique _ _ _

/-- Literal exp0 source iteration: update power FIRST, then append its
1/k! contribution through the actual add/clean dictionary operation. -/
def electionRationalCycleExp0Step (bound : Nat) (content : ElectionRationalCycleTable)
    (stored : ElectionRationalCycleTable × ElectionRationalCycleTable) (index : Nat) :
    ElectionRationalCycleTable × ElectionRationalCycleTable :=
  let power := electionRationalCycleMul bound stored.1 content
  (power,electionRationalCycleAdd bound [stored.2,electionRationalCycleScale bound power (mkRat 1 (Factorial (index+1)))])

def electionRationalCycleExp0State (bound : Nat) (content : ElectionRationalCycleTable) :
    Nat → ElectionRationalCycleTable × ElectionRationalCycleTable
  | 0 => (electionRationalCycleOne,electionRationalCycleOne)
  | steps+1 => electionRationalCycleExp0Step bound content (electionRationalCycleExp0State bound content steps) steps

/-- The exact for k in range(1,N+1) state schedule, without a substitute
recurrence or assumed exponential equation. -/
theorem election_rational_cycle_ENTIRE_exp0_literal_schedule (bound : Nat) (content : ElectionRationalCycleTable) (steps : Nat) :
    electionRationalCycleExp0State bound content steps=
      (List.range steps).foldl (electionRationalCycleExp0Step bound content) (electionRationalCycleOne,electionRationalCycleOne) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [List.range_succ,List.foldl_append]
    change electionRationalCycleExp0Step bound content (electionRationalCycleExp0State bound content steps) steps=_
    rw [ih]
    rfl

theorem election_rational_cycle_ENTIRE_exp0_power_state (bound : Nat) (content : ElectionRationalCycleTable) (steps : Nat) :
    (electionRationalCycleExp0State bound content steps).1=electionRationalCyclePower bound content steps := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    change electionRationalCycleMul bound (electionRationalCycleExp0State bound content steps).1 content=_
    rw [ih]
    rfl

theorem election_rational_cycle_ENTIRE_exp0_unique (bound : Nat) (content : ElectionRationalCycleTable) (steps : Nat) :
    electionRationalCycleUnique (electionRationalCycleExp0State bound content steps).2 := by
  cases steps with
  | zero => exact election_rational_cycle_ENTIRE_one_unique
  | succ steps => exact election_rational_cycle_ENTIRE_add_unique _ _

theorem election_rational_cycle_ENTIRE_one_get_above (bound : Nat) (key : List Nat) (above : bound<key.sum) :
    electionRationalCycleGet electionRationalCycleOne key=0 := by
  have different : ([] : List Nat) ≠ key := by intro same; rw [←same,List.sum_nil] at above; omega
  exact ite_eq_right different

/-- The ENTIRE literal source exp0 accumulator getter, at every step and
EVERY cycle monomial. The actual finite powers and factorial weights are
retained; no desired Euler/exponential identity occurs as a premise. -/
theorem election_rational_cycle_ENTIRE_exp0_accumulator_get (bound : Nat) (content : ElectionRationalCycleTable)
    (steps : Nat) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleExp0State bound content steps).2 key=
      if key.sum ≤ bound then electionRationalCycleGet electionRationalCycleOne key+
        ((List.range steps).map (fun index => mkRat 1 (Factorial (index+1))*
          electionRationalCycleGet (electionRationalCyclePower bound content (index+1)) key)).sum else 0 := by
  induction steps with
  | zero =>
    by_cases bounded : key.sum ≤ bound
    · simp only [List.range_zero,List.map_nil,List.sum_nil,Rat.add_zero,ite_eq_left bounded]
      rfl
    · exact (election_rational_cycle_ENTIRE_one_get_above bound key (by omega)).trans (ite_eq_right bounded).symm
  | succ steps ih =>
    let old := (electionRationalCycleExp0State bound content steps).2
    let power := electionRationalCyclePower bound content (steps+1)
    let scalar := mkRat 1 (Factorial (steps+1))
    have output : (electionRationalCycleExp0State bound content (steps+1)).2=
        electionRationalCycleAdd bound [old,electionRationalCycleScale bound power scalar] := by
      change electionRationalCycleAdd bound [old,electionRationalCycleScale bound
        (electionRationalCycleMul bound (electionRationalCycleExp0State bound content steps).1 content) scalar]=_
      rw [election_rational_cycle_ENTIRE_exp0_power_state]
      rfl
    have unique : ∀ table,table ∈ [old,electionRationalCycleScale bound power scalar] → electionRationalCycleUnique table := by
      intro table member
      rcases List.mem_cons.mp member with first | second
      · exact first ▸ election_rational_cycle_ENTIRE_exp0_unique bound content steps
      · have same := List.mem_singleton.mp second
        exact same ▸ election_rational_cycle_ENTIRE_scale_unique bound power scalar
          (election_rational_cycle_ENTIRE_power_unique bound content (steps+1))
    have added := election_rational_cycle_ENTIRE_add_get bound [old,electionRationalCycleScale bound power scalar] unique key
    have scaled := election_rational_cycle_ENTIRE_scale_get bound power scalar
      (election_rational_cycle_ENTIRE_power_unique bound content (steps+1)) key
    rw [output,added]
    by_cases bounded : key.sum ≤ bound
    · rw [ite_eq_left bounded,ite_eq_left bounded]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
      rw [scaled,ite_eq_left bounded]
      change electionRationalCycleGet (electionRationalCycleExp0State bound content steps).2 key+_=_
      rw [ih,ite_eq_left bounded,List.range_succ,List.map_append,List.sum_append]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
      exact Rat.add_assoc _ _ _
    · rw [ite_eq_right bounded,ite_eq_right bounded]

def electionRationalCycleExp0 (bound : Nat) (content : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  (electionRationalCycleExp0State bound content bound).2

/-- Full actual exp0 dictionary getter for EVERY N and monomial. This
proves the source power/accumulator/clean/get representation, not yet
its mathematical SET Euler identity or original-row completion. -/
theorem election_rational_cycle_ENTIRE_literal_exp0_get (bound : Nat) (content : ElectionRationalCycleTable) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleExp0 bound content) key=
      if key.sum ≤ bound then electionRationalCycleGet electionRationalCycleOne key+
        ((List.range bound).map (fun index => mkRat 1 (Factorial (index+1))*
          electionRationalCycleGet (electionRationalCyclePower bound content (index+1)) key)).sum else 0 :=
  election_rational_cycle_ENTIRE_exp0_accumulator_get bound content bound key

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal

/-- At every coefficient inside the cutoff, the source's inner degree
guard removes ONLY zero contributions to that monomial. -/
theorem election_rational_cycle_ENTIRE_mul_full_Cauchy_get (bound : Nat) (first second : ElectionRationalCycleTable)
    (key : List Nat) (bounded : key.sum ≤ bound) :
    electionRationalCycleGet (electionRationalCycleMul bound first second) key=
      (first.map (fun p => (second.map (fun q =>
        if sortedMassList (p.fst++q.fst)=key then p.snd*q.snd else 0)).sum)).sum := by
  rw [election_rational_cycle_ENTIRE_mul_get,ite_eq_left bounded]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  induction second with
  | nil => rfl
  | cons q rest ih =>
    by_cases fits : p.fst.sum+q.fst.sum ≤ bound
    · simpa only [List.filter_cons,decide_eq_true fits,ite_true,List.map_cons,List.sum_cons] using
        congrArg (fun tail => (if sortedMassList (p.fst++q.fst)=key then p.snd*q.snd else 0)+tail) ih
    · have different : sortedMassList (p.fst++q.fst) ≠ key := by
        intro same
        have mass := congrArg List.sum same
        rw [sorted_mass_list_total,List.sum_append] at mass
        exact fits (mass ▸ bounded)
      simp only [List.filter_cons,decide_eq_false fits,List.map_cons,List.sum_cons,ite_eq_right different,Rat.zero_add]
      exact ih

/-- Full literal exp0 returns a true unique dictionary, including all
zero cancellations; its actual get is the coefficient computed above. -/
theorem election_rational_cycle_ENTIRE_literal_exp0_unique (bound : Nat) (content : ElectionRationalCycleTable) :
    electionRationalCycleUnique (electionRationalCycleExp0 bound content) :=
  election_rational_cycle_ENTIRE_exp0_unique bound content bound

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal

theorem election_rational_cycle_ENTIRE_range_sum_shift (bound : Nat) (term : Nat → Rat) :
    ((List.range (bound+1)).map term).sum=term 0+((List.range bound).map (fun index => term (index+1))).sum := by
  induction bound with
  | zero => simp only [List.range_succ,List.range_zero,List.map_append,List.map_nil,List.map_cons,List.sum_append,List.sum_nil,List.sum_cons,Rat.zero_add,Rat.add_zero]
  | succ bound ih =>
    rw [show List.range (bound+1+1)=List.range (bound+1)++[bound+1] from List.range_succ]
    simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    rw [ih,show List.range (bound+1)=List.range bound++[bound] from List.range_succ]
    simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    exact Rat.add_assoc _ _ _

/-- ENTIRE literal exp0 is the complete finite factorial Cauchy-power
sum, at its ACTUAL unique-dictionary getter, for every global N and key.
This operator port retains every monomial/cutoff/zero cancellation. The
original SET Euler and graph-count join remains a separate theorem. -/
theorem election_rational_cycle_ENTIRE_literal_exp0_factorial_Cauchy_get (bound : Nat)
    (content : ElectionRationalCycleTable) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleExp0 bound content) key=
      if key.sum ≤ bound then
        ((List.range (bound+1)).map (fun power => mkRat 1 (Factorial power)*
          electionRationalCycleGet (electionRationalCyclePower bound content power) key)).sum else 0 := by
  rw [election_rational_cycle_ENTIRE_literal_exp0_get,election_rational_cycle_ENTIRE_range_sum_shift]
  have one : mkRat 1 (Factorial 0)=1 := rfl
  rw [one,Rat.one_mul]
  rfl

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

universe u

theorem election_sparse_rational_ENTIRE_sum_add {A : Type u} (labels : List A) (first second : A → Rat) :
    (labels.map (fun a => first a+second a)).sum=(labels.map first).sum+(labels.map second).sum := by
  induction labels with
  | nil => exact (Rat.zero_add 0).symm
  | cons a labels ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [Rat.add_assoc,Rat.add_left_comm]

theorem election_sparse_rational_ENTIRE_sum_mul_left {A : Type u} (labels : List A) (scalar : Rat) (weight : A → Rat) :
    (labels.map (fun a => scalar*weight a)).sum=scalar*(labels.map weight).sum := by
  induction labels with
  | nil => exact (Rat.mul_zero scalar).symm
  | cons a labels ih => simp only [List.map_cons,List.sum_cons,ih,Rat.mul_add]

theorem election_sparse_rational_ENTIRE_mul_left_comm (first second third : Rat) :
    first*(second*third)=second*(first*third) := by
  rw [←Rat.mul_assoc,Rat.mul_comm first second,Rat.mul_assoc]

def electionRationalCycleEuler (table : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  table.map (fun entry => (entry.fst,(entry.fst.sum : Rat)*entry.snd))

theorem election_rational_cycle_ENTIRE_Euler_get (table : ElectionRationalCycleTable) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleEuler table) key=
      (key.sum : Rat)*electionRationalCycleGet table key := by
  induction table with
  | nil => exact (Rat.mul_zero _).symm
  | cons entry rest ih =>
    by_cases same : entry.fst=key
    · simp only [electionRationalCycleEuler,List.map_cons,electionRationalCycleGet,ite_eq_left same]
      rw [same]
    · simpa only [electionRationalCycleEuler,List.map_cons,electionRationalCycleGet,ite_eq_right same] using ih

/-- Actual sparse Cauchy multiplication obeys the total-degree product
rule at EVERY in-bound cycle monomial; source guards and gets retained. -/
theorem election_rational_cycle_ENTIRE_mul_EULER_Leibniz_get (bound : Nat)
    (first second : ElectionRationalCycleTable) (key : List Nat) (bounded : key.sum ≤ bound) :
    (key.sum : Rat)*electionRationalCycleGet (electionRationalCycleMul bound first second) key=
      electionRationalCycleGet (electionRationalCycleMul bound (electionRationalCycleEuler first) second) key+
        electionRationalCycleGet (electionRationalCycleMul bound first (electionRationalCycleEuler second)) key := by
  rw [election_rational_cycle_ENTIRE_mul_full_Cauchy_get bound first second key bounded,
    election_rational_cycle_ENTIRE_mul_full_Cauchy_get bound (electionRationalCycleEuler first) second key bounded,
    election_rational_cycle_ENTIRE_mul_full_Cauchy_get bound first (electionRationalCycleEuler second) key bounded]
  simp only [electionRationalCycleEuler,List.map_map,Function.comp_def]
  rw [←election_sparse_rational_ENTIRE_sum_mul_left,←election_sparse_rational_ENTIRE_sum_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [←election_sparse_rational_ENTIRE_sum_mul_left,←election_sparse_rational_ENTIRE_sum_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  by_cases same : sortedMassList (p.fst++q.fst)=key
  · rw [ite_eq_left same,ite_eq_left same,ite_eq_left same]
    have mass := congrArg List.sum same
    rw [sorted_mass_list_total,List.sum_append] at mass
    rw [←mass,Rat.natCast_add,Rat.add_mul]
    exact congr (congrArg Rat.add (Rat.mul_assoc _ _ _).symm)
      (election_sparse_rational_ENTIRE_mul_left_comm _ _ _)
  · rw [ite_eq_right same,ite_eq_right same,ite_eq_right same,Rat.mul_zero,Rat.zero_add]

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal

/-- The actual degree operator and literal truncated multiply satisfy
Leibniz at ALL keys, including every out-of-cutoff zero getter. -/
theorem election_rational_cycle_ENTIRE_actual_EULER_Leibniz (bound : Nat)
    (first second : ElectionRationalCycleTable) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleEuler (electionRationalCycleMul bound first second)) key=
      electionRationalCycleGet (electionRationalCycleMul bound (electionRationalCycleEuler first) second) key+
        electionRationalCycleGet (electionRationalCycleMul bound first (electionRationalCycleEuler second)) key := by
  rw [election_rational_cycle_ENTIRE_Euler_get]
  by_cases bounded : key.sum ≤ bound
  · exact election_rational_cycle_ENTIRE_mul_EULER_Leibniz_get bound first second key bounded
  · rw [election_rational_cycle_ENTIRE_mul_get,election_rational_cycle_ENTIRE_mul_get,
      election_rational_cycle_ENTIRE_mul_get]
    simp only [ite_eq_right bounded,Rat.mul_zero,Rat.zero_add]

theorem election_rational_cycle_ENTIRE_accumulate_keys (entries initial : ElectionRationalCycleTable) (key : List Nat)
    (member : key ∈ (electionRationalCycleAccumulate entries initial).map Prod.fst) :
    key ∈ entries.map Prod.fst ∨ key ∈ initial.map Prod.fst := by
  induction entries generalizing initial with
  | nil => exact Or.inr member
  | cons entry rest ih =>
    have tail := ih (electionRationalCycleInsert entry initial) member
    rcases tail with later | inserted
    · exact Or.inl (List.mem_cons_of_mem _ later)
    · rcases election_rational_cycle_ENTIRE_insert_keys entry initial key inserted with added | old
      · exact Or.inl (List.mem_cons.mpr (Or.inl added))
      · exact Or.inr old

theorem election_rational_cycle_ENTIRE_clean_keys (bound : Nat) (table : ElectionRationalCycleTable) (key : List Nat)
    (member : key ∈ (electionRationalCycleClean bound table).map Prod.fst) : key ∈ table.map Prod.fst := by
  obtain ⟨entry,present,same⟩ := List.mem_map.mp member
  exact List.mem_map.mpr ⟨entry,(List.mem_filter.mp present).1,same⟩

/-- Every output key comes from an ACTUAL original item pair passing
the literal degree guard. Cleaning/collisions never invent monomials. -/
theorem election_rational_cycle_ENTIRE_mul_physical_keys (bound : Nat) (first second : ElectionRationalCycleTable)
    (key : List Nat) (member : key ∈ (electionRationalCycleMul bound first second).map Prod.fst) :
    ∃ p ∈ first,∃ q ∈ second,key=sortedMassList (p.fst++q.fst) ∧ p.fst.sum+q.fst.sum ≤ bound := by
  have cleaned := election_rational_cycle_ENTIRE_clean_keys bound
    (electionRationalCycleAccumulate (electionRationalCycleMulTerms bound first second) []) key member
  have accumulated := election_rational_cycle_ENTIRE_accumulate_keys (electionRationalCycleMulTerms bound first second) [] key cleaned
  rcases accumulated with original | absent
  · obtain ⟨entry,entryMember,entryKey⟩ := List.mem_map.mp original
    obtain ⟨p,pMember,rowMember⟩ := List.mem_flatMap.mp entryMember
    obtain ⟨q,qMember,same⟩ := List.mem_map.mp rowMember
    have valid := List.mem_filter.mp qMember
    exact ⟨p,pMember,q,valid.1,((congrArg Prod.fst same).trans entryKey).symm,of_decide_eq_true valid.2⟩
  · cases absent

def ElectionRationalCycleMinimumDegree (minimum : Nat) (table : ElectionRationalCycleTable) : Prop :=
  ∀ entry,entry ∈ table → minimum ≤ entry.fst.sum

theorem election_rational_cycle_ENTIRE_mul_minimum_degree (bound left right : Nat)
    (first second : ElectionRationalCycleTable)
    (firstMinimum : ElectionRationalCycleMinimumDegree left first)
    (secondMinimum : ElectionRationalCycleMinimumDegree right second) :
    ElectionRationalCycleMinimumDegree (left+right) (electionRationalCycleMul bound first second) := by
  intro entry member
  obtain ⟨p,pMember,q,qMember,key,_⟩ := election_rational_cycle_ENTIRE_mul_physical_keys bound first second entry.fst
    (List.mem_map.mpr ⟨entry,member,rfl⟩)
  have mass := congrArg List.sum key
  rw [sorted_mass_list_total,List.sum_append] at mass
  have leftBound := firstMinimum p pMember
  have rightBound := secondMinimum q qMember
  omega

/-- Every literal k-th power of actual positive-degree content has
minimum degree k, for EVERY k/N; no prefix test or assumed grammar. -/
theorem election_rational_cycle_ENTIRE_power_minimum_degree (bound : Nat) (content : ElectionRationalCycleTable)
    (positive : ElectionRationalCycleMinimumDegree 1 content) (power : Nat) :
    ElectionRationalCycleMinimumDegree power (electionRationalCyclePower bound content power) := by
  induction power with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ power ih => exact election_rational_cycle_ENTIRE_mul_minimum_degree bound power 1 _ content ih positive

/-- Exact all-order support zero needed to truncate the source factorial
power sum and remove its terminal Euler boundary term. -/
theorem election_rational_cycle_ENTIRE_power_get_below_degree (bound : Nat) (content : ElectionRationalCycleTable)
    (positive : ElectionRationalCycleMinimumDegree 1 content) (power : Nat) (key : List Nat) (below : key.sum<power) :
    electionRationalCycleGet (electionRationalCyclePower bound content power) key=0 := by
  apply election_rational_cycle_ENTIRE_absent_get
  intro member
  obtain ⟨entry,entryMember,same⟩ := List.mem_map.mp member
  have minimum := election_rational_cycle_ENTIRE_power_minimum_degree bound content positive power entry entryMember
  rw [same] at minimum
  omega

theorem election_sparse_rational_ENTIRE_range_sum_truncate (upper lower : Nat) (term : Nat → Rat)
    (bounded : lower ≤ upper) (tailZero : ∀ index,lower ≤ index → index<upper → term index=0) :
    ((List.range upper).map term).sum=((List.range lower).map term).sum := by
  induction upper generalizing lower with
  | zero =>
    have zero : lower=0 := by omega
    rw [zero]
  | succ upper ih =>
    by_cases same : lower=upper+1
    · rw [same]
    · have before : lower ≤ upper := by omega
      rw [List.range_succ,List.map_append,List.sum_append]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
      rw [tailZero upper before (by omega),Rat.add_zero]
      exact ih lower before (fun index lowerBound upperBound => tailZero index lowerBound (by omega))

/-- ENTIRE actual exp0 state is coefficientwise stable after the actual
monomial degree, at any global cutoff. ALL remaining source iterations
are zero at that key; this is proved for arbitrary orders and inputs. -/
theorem election_rational_cycle_ENTIRE_exp0_steps_after_degree (bound : Nat) (content : ElectionRationalCycleTable)
    (positive : ElectionRationalCycleMinimumDegree 1 content) (steps : Nat) (key : List Nat) (enough : key.sum ≤ steps) :
    electionRationalCycleGet (electionRationalCycleExp0State bound content steps).2 key=
      electionRationalCycleGet (electionRationalCycleExp0State bound content key.sum).2 key := by
  rw [election_rational_cycle_ENTIRE_exp0_accumulator_get,election_rational_cycle_ENTIRE_exp0_accumulator_get]
  by_cases bounded : key.sum ≤ bound
  · rw [ite_eq_left bounded,ite_eq_left bounded]
    apply congrArg (fun value => electionRationalCycleGet electionRationalCycleOne key+value)
    exact election_sparse_rational_ENTIRE_range_sum_truncate steps key.sum _ enough (by
      intro index lower _
      rw [election_rational_cycle_ENTIRE_power_get_below_degree bound content positive (index+1) key (by omega),Rat.mul_zero])
  · rw [ite_eq_right bounded,ite_eq_right bounded]

/-- The ENTIRE literal factorial Cauchy formula truncates at degree(key),
independently of larger source N, while retaining actual bounded powers. -/
theorem election_rational_cycle_ENTIRE_literal_exp0_degree_power_get (bound : Nat) (content : ElectionRationalCycleTable)
    (positive : ElectionRationalCycleMinimumDegree 1 content) (key : List Nat) (bounded : key.sum ≤ bound) :
    electionRationalCycleGet (electionRationalCycleExp0 bound content) key=
      ((List.range (key.sum+1)).map (fun power => mkRat 1 (Factorial power)*
        electionRationalCycleGet (electionRationalCyclePower bound content power) key)).sum := by
  rw [election_rational_cycle_ENTIRE_literal_exp0_factorial_Cauchy_get,ite_eq_left bounded]
  exact election_sparse_rational_ENTIRE_range_sum_truncate (bound+1) (key.sum+1) _ (by omega) (by
    intro power lower _
    rw [election_rational_cycle_ENTIRE_power_get_below_degree bound content positive power key (by omega),Rat.mul_zero])

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal

theorem election_rational_cycle_ENTIRE_Euler_unique (table : ElectionRationalCycleTable)
    (unique : electionRationalCycleUnique table) : electionRationalCycleUnique (electionRationalCycleEuler table) := by
  change ((table.map (fun entry => (entry.fst,(entry.fst.sum : Rat)*entry.snd))).map Prod.fst).Nodup
  simpa only [List.map_map,Function.comp_def,electionRationalCycleUnique] using unique

/-- EVERY actual stored source power has the exact recursive Euler
product rule, with both literal Cauchy operands and cutoff retained. -/
theorem election_rational_cycle_ENTIRE_actual_power_EULER_recursion (bound : Nat) (content : ElectionRationalCycleTable)
    (power : Nat) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleEuler (electionRationalCyclePower bound content (power+1))) key=
      electionRationalCycleGet (electionRationalCycleMul bound
        (electionRationalCycleEuler (electionRationalCyclePower bound content power)) content) key+
      electionRationalCycleGet (electionRationalCycleMul bound
        (electionRationalCyclePower bound content power) (electionRationalCycleEuler content)) key :=
  election_rational_cycle_ENTIRE_actual_EULER_Leibniz bound (electionRationalCyclePower bound content power) content key

/-- The degree operator distributes over the ENTIRE literal source
factorial power accumulator at its ACTUAL default getter, for EVERY N,
input table and cycle key. No exponential equation is assumed. -/
theorem election_rational_cycle_ENTIRE_literal_exp0_EULER_factorial_get (bound : Nat)
    (content : ElectionRationalCycleTable) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleEuler (electionRationalCycleExp0 bound content)) key=
      if key.sum ≤ bound then
        ((List.range (bound+1)).map (fun power => mkRat 1 (Factorial power)*
          electionRationalCycleGet (electionRationalCycleEuler (electionRationalCyclePower bound content power)) key)).sum else 0 := by
  rw [election_rational_cycle_ENTIRE_Euler_get,election_rational_cycle_ENTIRE_literal_exp0_factorial_Cauchy_get]
  by_cases bounded : key.sum ≤ bound
  · rw [ite_eq_left bounded,ite_eq_left bounded,←election_sparse_rational_ENTIRE_sum_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro power _
    rw [election_rational_cycle_ENTIRE_Euler_get]
    exact election_sparse_rational_ENTIRE_mul_left_comm _ _ _
  · rw [ite_eq_right bounded,ite_eq_right bounded,Rat.mul_zero]

/-- Full source exp0's Euler formula needs only powers up to the actual
monomial degree; all higher factorial terms vanish by the proved full
source support theorem, at every global cutoff. -/
theorem election_rational_cycle_ENTIRE_literal_exp0_EULER_degree_get (bound : Nat) (content : ElectionRationalCycleTable)
    (positive : ElectionRationalCycleMinimumDegree 1 content) (key : List Nat) (bounded : key.sum ≤ bound) :
    electionRationalCycleGet (electionRationalCycleEuler (electionRationalCycleExp0 bound content)) key=
      ((List.range (key.sum+1)).map (fun power => mkRat 1 (Factorial power)*
        electionRationalCycleGet (electionRationalCycleEuler (electionRationalCyclePower bound content power)) key)).sum := by
  rw [election_rational_cycle_ENTIRE_literal_exp0_EULER_factorial_get,ite_eq_left bounded]
  exact election_sparse_rational_ENTIRE_range_sum_truncate (bound+1) (key.sum+1) _ (by omega) (by
    intro power lower _
    rw [election_rational_cycle_ENTIRE_Euler_get,
      election_rational_cycle_ENTIRE_power_get_below_degree bound content positive power key (by omega),Rat.mul_zero,Rat.mul_zero])

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal

universe u v

/-- Linear observation of the complete finite sparse table, including
collisions and cancellations before dictionary cleanup. -/
def electionRationalCycleObservation (table : ElectionRationalCycleTable)
    (observe : List Nat → Rat) : Rat :=
  (table.map (fun entry => entry.snd*observe entry.fst)).sum

theorem election_rational_cycle_ENTIRE_observation_zero (table : ElectionRationalCycleTable) :
    electionRationalCycleObservation table (fun _ => 0)=0 := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    change entry.snd*0+electionRationalCycleObservation rest (fun _ => 0)=0
    rw [Rat.mul_zero,ih,Rat.zero_add]

theorem election_rational_cycle_ENTIRE_observation_add (table : ElectionRationalCycleTable)
    (first second : List Nat → Rat) :
    electionRationalCycleObservation table (fun key => first key+second key)=
      electionRationalCycleObservation table first+electionRationalCycleObservation table second := by
  unfold electionRationalCycleObservation
  simp only [Rat.mul_add]
  exact election_sparse_rational_ENTIRE_sum_add table _ _

theorem election_rational_cycle_ENTIRE_observation_scalar (table : ElectionRationalCycleTable)
    (scalar : Rat) (observe : List Nat → Rat) :
    electionRationalCycleObservation table (fun key => scalar*observe key)=
      scalar*electionRationalCycleObservation table observe := by
  unfold electionRationalCycleObservation
  simp only [election_sparse_rational_ENTIRE_mul_left_comm]
  exact election_sparse_rational_ENTIRE_sum_mul_left table scalar _

theorem election_rational_cycle_ENTIRE_observation_ite (table : ElectionRationalCycleTable)
    (condition : Prop) [Decidable condition] (observe : List Nat → Rat) :
    electionRationalCycleObservation table (fun key => if condition then observe key else 0)=
      if condition then electionRationalCycleObservation table observe else 0 := by
  by_cases yes : condition
  · simp only [ite_eq_left yes]
  · simp only [ite_eq_right yes,election_rational_cycle_ENTIRE_observation_zero]

theorem election_rational_cycle_ENTIRE_insert_observation (added : List Nat × Rat)
    (table : ElectionRationalCycleTable) (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleInsert added table) observe=
      electionRationalCycleObservation table observe+added.snd*observe added.fst := by
  induction table with
  | nil => simp [electionRationalCycleInsert,electionRationalCycleObservation,Rat.zero_add,Rat.add_zero]
  | cons entry rest ih =>
    by_cases same : entry.fst=added.fst
    · rw [electionRationalCycleInsert,ite_eq_left same]
      change (entry.snd+added.snd)*observe entry.fst+electionRationalCycleObservation rest observe=
        (entry.snd*observe entry.fst+electionRationalCycleObservation rest observe)+added.snd*observe added.fst
      rw [same,Rat.add_mul]
      rw [Rat.add_assoc,Rat.add_comm (added.snd*observe added.fst),←Rat.add_assoc]
    · rw [electionRationalCycleInsert,ite_eq_right same]
      change entry.snd*observe entry.fst+
        electionRationalCycleObservation (electionRationalCycleInsert added rest) observe=_
      rw [ih]
      exact (Rat.add_assoc _ _ _).symm

theorem election_rational_cycle_ENTIRE_accumulate_observation (entries initial : ElectionRationalCycleTable)
    (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleAccumulate entries initial) observe=
      electionRationalCycleObservation initial observe+electionRationalCycleObservation entries observe := by
  induction entries generalizing initial with
  | nil => exact (Rat.add_zero _).symm
  | cons entry rest ih =>
    change electionRationalCycleObservation
      (electionRationalCycleAccumulate rest (electionRationalCycleInsert entry initial)) observe=_
    rw [ih,election_rational_cycle_ENTIRE_insert_observation]
    exact Rat.add_assoc _ _ _

theorem election_rational_cycle_ENTIRE_clean_observation (bound : Nat) (table : ElectionRationalCycleTable)
    (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleClean bound table) observe=
      electionRationalCycleObservation table (fun key => if key.sum ≤ bound then observe key else 0) := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    rw [election_rational_cycle_ENTIRE_clean_cons]
    by_cases bounded : entry.fst.sum ≤ bound
    · by_cases zero : entry.snd=0
      · rw [ite_eq_right (fun keep => keep.1 zero)]
        change electionRationalCycleObservation (electionRationalCycleClean bound rest) observe=
          entry.snd*(if entry.fst.sum ≤ bound then observe entry.fst else 0)+
            electionRationalCycleObservation rest (fun key => if key.sum ≤ bound then observe key else 0)
        rw [zero,Rat.zero_mul,Rat.zero_add,ih]
      · rw [ite_eq_left ⟨zero,bounded⟩]
        change entry.snd*observe entry.fst+
          electionRationalCycleObservation (electionRationalCycleClean bound rest) observe=
          entry.snd*(if entry.fst.sum ≤ bound then observe entry.fst else 0)+
            electionRationalCycleObservation rest (fun key => if key.sum ≤ bound then observe key else 0)
        rw [ite_eq_left bounded,ih]
    · rw [ite_eq_right (fun keep => bounded keep.2)]
      change electionRationalCycleObservation (electionRationalCycleClean bound rest) observe=
        entry.snd*(if entry.fst.sum ≤ bound then observe entry.fst else 0)+
          electionRationalCycleObservation rest (fun key => if key.sum ≤ bound then observe key else 0)
      rw [ite_eq_right bounded,Rat.mul_zero,Rat.zero_add,ih]

theorem election_rational_cycle_ENTIRE_observation_append (first second : ElectionRationalCycleTable)
    (observe : List Nat → Rat) :
    electionRationalCycleObservation (first++second) observe=
      electionRationalCycleObservation first observe+electionRationalCycleObservation second observe := by
  unfold electionRationalCycleObservation
  rw [List.map_append,List.sum_append]

theorem election_rational_cycle_ENTIRE_observation_flatMap {A : Type u} (labels : List A)
    (rows : A → ElectionRationalCycleTable) (observe : List Nat → Rat) :
    electionRationalCycleObservation (labels.flatMap rows) observe=
      (labels.map (fun label => electionRationalCycleObservation (rows label) observe)).sum := by
  induction labels with
  | nil => rfl
  | cons label labels ih =>
    rw [List.flatMap_cons,election_rational_cycle_ENTIRE_observation_append,ih]
    rfl

/-- Complete observation of the actual literal multiply: every input
item pair, original degree guard, sorted key, collision and cleanup. -/
theorem election_rational_cycle_ENTIRE_mul_observation (bound : Nat)
    (first second : ElectionRationalCycleTable) (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound first second) observe=
      electionRationalCycleObservation first (fun p => electionRationalCycleObservation second
        (fun q => if p.sum+q.sum ≤ bound then observe (sortedMassList (p++q)) else 0)) := by
  unfold electionRationalCycleMul
  rw [election_rational_cycle_ENTIRE_clean_observation,
    election_rational_cycle_ENTIRE_accumulate_observation]
  change 0+_=_
  rw [Rat.zero_add]
  unfold electionRationalCycleMulTerms
  rw [election_rational_cycle_ENTIRE_observation_flatMap]
  unfold electionRationalCycleObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [List.map_map,←election_sparse_rational_ENTIRE_sum_mul_left]
  simp only [Function.comp_def,sorted_mass_list_total,List.sum_append,Rat.mul_assoc]
  induction second with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.filter_cons]
    by_cases bounded : p.fst.sum+q.fst.sum ≤ bound
    · simp only [decide_eq_true bounded,ite_true,List.map_cons,List.sum_cons,ih,ite_eq_left bounded]
    · simp only [decide_eq_false bounded,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,ih,
        ite_eq_right bounded,Rat.mul_zero,Rat.zero_add]

theorem election_sparse_rational_ENTIRE_sum_exchange {A : Type u} {B : Type v}
    (first : List A) (second : List B) (weight : A → B → Rat) :
    (first.map (fun a => (second.map (weight a)).sum)).sum=
      (second.map (fun b => (first.map (fun a => weight a b)).sum)).sum := by
  induction first with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction second with
    | nil => rfl
    | cons b rest ih => simpa only [List.map_cons,List.sum_cons,Rat.zero_add] using ih
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [election_sparse_rational_ENTIRE_sum_add,ih]

theorem election_rational_cycle_ENTIRE_observation_exchange (first second : ElectionRationalCycleTable)
    (observe : List Nat → List Nat → Rat) :
    electionRationalCycleObservation first (fun p => electionRationalCycleObservation second (observe p))=
      electionRationalCycleObservation second (fun q => electionRationalCycleObservation first (fun p => observe p q)) := by
  unfold electionRationalCycleObservation
  simp only [←election_sparse_rational_ENTIRE_sum_mul_left]
  rw [election_sparse_rational_ENTIRE_sum_exchange]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  exact election_sparse_rational_ENTIRE_mul_left_comm _ _ _

theorem election_sorted_cycle_ENTIRE_concat_comm (first second : List Nat) :
    sortedMassList (first++second)=sortedMassList (second++first) := by
  apply election_sorted_words_ENTIRE_count_injective _ _ (sorted_mass_list_ordered _) (sorted_mass_list_ordered _)
  funext length
  rw [(sorted_mass_list_permutation _).count_eq,(sorted_mass_list_permutation _).count_eq,
    List.count_append,List.count_append,Nat.add_comm]

theorem election_sorted_cycle_ENTIRE_concat_assoc (first second third : List Nat) :
    sortedMassList (sortedMassList (first++second)++third)=
      sortedMassList (first++sortedMassList (second++third)) := by
  apply election_sorted_words_ENTIRE_count_injective _ _ (sorted_mass_list_ordered _) (sorted_mass_list_ordered _)
  funext length
  simp only [(sorted_mass_list_permutation _).count_eq,List.count_append,Nat.add_assoc]

theorem election_rational_cycle_ENTIRE_mul_comm_observation (bound : Nat)
    (first second : ElectionRationalCycleTable) (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound first second) observe=
      electionRationalCycleObservation (electionRationalCycleMul bound second first) observe := by
  rw [election_rational_cycle_ENTIRE_mul_observation,election_rational_cycle_ENTIRE_mul_observation,
    election_rational_cycle_ENTIRE_observation_exchange]
  apply congrArg (electionRationalCycleObservation second)
  funext q
  apply congrArg (electionRationalCycleObservation first)
  funext p
  rw [election_sorted_cycle_ENTIRE_concat_comm,Nat.add_comm]

/-- Intermediate truncations in the literal sparse product lose no
term of the final cutoff: all three original key masses are natural. -/
theorem election_rational_cycle_ENTIRE_mul_assoc_observation (bound : Nat)
    (first second third : ElectionRationalCycleTable) (observe : List Nat → Rat) :
    electionRationalCycleObservation
        (electionRationalCycleMul bound (electionRationalCycleMul bound first second) third) observe=
      electionRationalCycleObservation
        (electionRationalCycleMul bound first (electionRationalCycleMul bound second third)) observe := by
  simp only [election_rational_cycle_ENTIRE_mul_observation]
  apply congrArg (electionRationalCycleObservation first)
  funext p
  apply congrArg (electionRationalCycleObservation second)
  funext q
  rw [←election_rational_cycle_ENTIRE_observation_ite]
  apply congrArg (electionRationalCycleObservation third)
  funext r
  simp only [sorted_mass_list_total,List.sum_append]
  by_cases total : p.sum+q.sum+r.sum ≤ bound
  · have left : p.sum+q.sum ≤ bound := by omega
    have right : q.sum+r.sum ≤ bound := by omega
    have total' : p.sum+(q.sum+r.sum) ≤ bound := by omega
    rw [ite_eq_left left,ite_eq_left total,ite_eq_left right,ite_eq_left total',
      election_sorted_cycle_ENTIRE_concat_assoc]
  · have total' : ¬p.sum+(q.sum+r.sum) ≤ bound := by omega
    simp only [ite_eq_right total,ite_eq_right total',ite_self]

theorem election_rational_cycle_ENTIRE_mul_left_observation_congr (bound : Nat)
    (first replacement second : ElectionRationalCycleTable)
    (same : ∀ observe,electionRationalCycleObservation first observe=
      electionRationalCycleObservation replacement observe) (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound first second) observe=
      electionRationalCycleObservation (electionRationalCycleMul bound replacement second) observe := by
  rw [election_rational_cycle_ENTIRE_mul_observation,election_rational_cycle_ENTIRE_mul_observation,same]

theorem election_rational_cycle_ENTIRE_Euler_observation (table : ElectionRationalCycleTable)
    (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleEuler table) observe=
      electionRationalCycleObservation table (fun key => (key.sum : Rat)*observe key) := by
  unfold electionRationalCycleEuler electionRationalCycleObservation
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  rw [Rat.mul_assoc,election_sparse_rational_ENTIRE_mul_left_comm]

/-- Leibniz holds for EVERY linear observation of the actual finite
output, so it composes through further literal Cauchy multiplications. -/
theorem election_rational_cycle_ENTIRE_EULER_Leibniz_observation (bound : Nat)
    (first second : ElectionRationalCycleTable) (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleEuler (electionRationalCycleMul bound first second)) observe=
      electionRationalCycleObservation (electionRationalCycleMul bound (electionRationalCycleEuler first) second) observe+
      electionRationalCycleObservation (electionRationalCycleMul bound first (electionRationalCycleEuler second)) observe := by
  rw [election_rational_cycle_ENTIRE_Euler_observation]
  simp only [election_rational_cycle_ENTIRE_mul_observation,
    election_rational_cycle_ENTIRE_Euler_observation]
  rw [←election_rational_cycle_ENTIRE_observation_add]
  apply congrArg (electionRationalCycleObservation first)
  funext p
  rw [←election_rational_cycle_ENTIRE_observation_scalar,←election_rational_cycle_ENTIRE_observation_add]
  apply congrArg (electionRationalCycleObservation second)
  funext q
  by_cases bounded : p.sum+q.sum ≤ bound
  · simp only [ite_eq_left bounded,sorted_mass_list_total,List.sum_append,Rat.natCast_add,Rat.add_mul]
  · simp only [ite_eq_right bounded,Rat.mul_zero,Rat.zero_add]

theorem election_rational_cycle_ENTIRE_Euler_one_observation (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleEuler electionRationalCycleOne) observe=0 := by
  change (0 : Rat)*1*observe []+0=0
  rw [Rat.zero_mul,Rat.zero_mul,Rat.zero_add]

/-- The recursive stored powers have the CLOSED Euler law under the
literal cutoff and sorted-key dictionary operations, for every k/N. -/
theorem election_rational_cycle_ENTIRE_power_CLOSED_EULER_observation (bound : Nat)
    (content : ElectionRationalCycleTable) (power : Nat) (observe : List Nat → Rat) :
    electionRationalCycleObservation
        (electionRationalCycleEuler (electionRationalCyclePower bound content (power+1))) observe=
      (power+1 : Nat)*electionRationalCycleObservation
        (electionRationalCycleMul bound (electionRationalCycleEuler content)
          (electionRationalCyclePower bound content power)) observe := by
  induction power generalizing observe with
  | zero =>
    change electionRationalCycleObservation
      (electionRationalCycleEuler (electionRationalCycleMul bound electionRationalCycleOne content)) observe=
      1*electionRationalCycleObservation
        (electionRationalCycleMul bound (electionRationalCycleEuler content) electionRationalCycleOne) observe
    rw [election_rational_cycle_ENTIRE_EULER_Leibniz_observation,
      election_rational_cycle_ENTIRE_mul_observation,
      election_rational_cycle_ENTIRE_Euler_one_observation,Rat.zero_add]
    rw [election_rational_cycle_ENTIRE_mul_comm_observation]
    exact (Rat.one_mul _).symm
  | succ power ih =>
    rw [electionRationalCyclePower,election_rational_cycle_ENTIRE_EULER_Leibniz_observation]
    have firstTerm := election_rational_cycle_ENTIRE_mul_observation bound
      (electionRationalCycleEuler (electionRationalCyclePower bound content (power+1))) content observe
    rw [ih,←election_rational_cycle_ENTIRE_mul_observation,
      election_rational_cycle_ENTIRE_mul_assoc_observation] at firstTerm
    rw [firstTerm,election_rational_cycle_ENTIRE_mul_comm_observation bound
      (electionRationalCyclePower bound content (power+1)) (electionRationalCycleEuler content)]
    change (power+1 : Nat)*electionRationalCycleObservation
        (electionRationalCycleMul bound (electionRationalCycleEuler content)
          (electionRationalCyclePower bound content (power+1))) observe+
        electionRationalCycleObservation
        (electionRationalCycleMul bound (electionRationalCycleEuler content)
          (electionRationalCyclePower bound content (power+1))) observe=_
    have stepCast : ((power+1+1 : Nat) : Rat)=((power+1 : Nat) : Rat)+1 := Rat.natCast_add _ _
    rw [stepCast,Rat.add_mul,Rat.one_mul]

def ElectionRationalCycleBounded (bound : Nat) (table : ElectionRationalCycleTable) : Prop :=
  ∀ entry,entry ∈ table → entry.fst.sum ≤ bound

theorem election_rational_cycle_ENTIRE_clean_bounded (bound : Nat) (table : ElectionRationalCycleTable) :
    ElectionRationalCycleBounded bound (electionRationalCycleClean bound table) := by
  intro entry member
  exact (of_decide_eq_true (List.mem_filter.mp member).2).2

theorem election_rational_cycle_ENTIRE_one_bounded (bound : Nat) :
    ElectionRationalCycleBounded bound electionRationalCycleOne := by
  intro entry member
  have same := List.mem_singleton.mp member
  subst entry
  exact Nat.zero_le bound

theorem election_rational_cycle_ENTIRE_power_bounded (bound : Nat)
    (content : ElectionRationalCycleTable) (power : Nat) :
    ElectionRationalCycleBounded bound (electionRationalCyclePower bound content power) := by
  cases power with
  | zero => exact election_rational_cycle_ENTIRE_one_bounded bound
  | succ power => exact election_rational_cycle_ENTIRE_clean_bounded _ _

theorem election_rational_cycle_ENTIRE_exp0_state_bounded (bound : Nat)
    (content : ElectionRationalCycleTable) (steps : Nat) :
    ElectionRationalCycleBounded bound (electionRationalCycleExp0State bound content steps).2 := by
  cases steps with
  | zero => exact election_rational_cycle_ENTIRE_one_bounded bound
  | succ steps => exact election_rational_cycle_ENTIRE_clean_bounded _ _

theorem election_rational_cycle_ENTIRE_bounded_observation (bound : Nat)
    (table : ElectionRationalCycleTable) (bounded : ElectionRationalCycleBounded bound table)
    (observe : List Nat → Rat) :
    electionRationalCycleObservation table (fun key => if key.sum ≤ bound then observe key else 0)=
      electionRationalCycleObservation table observe := by
  unfold electionRationalCycleObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry member
  change entry.snd*(if entry.fst.sum ≤ bound then observe entry.fst else 0)=_
  rw [ite_eq_left (bounded entry member)]

theorem election_rational_cycle_ENTIRE_scale_observation (bound : Nat)
    (table : ElectionRationalCycleTable) (scalar : Rat) (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleScale bound table scalar) observe=
      scalar*electionRationalCycleObservation table (fun key => if key.sum ≤ bound then observe key else 0) := by
  unfold electionRationalCycleScale
  rw [election_rational_cycle_ENTIRE_clean_observation]
  unfold electionRationalCycleObservation
  rw [List.map_map]
  simp only [Function.comp_def,Rat.mul_assoc]
  exact election_sparse_rational_ENTIRE_sum_mul_left table scalar _

theorem election_rational_cycle_ENTIRE_scale_bounded_observation (bound : Nat)
    (table : ElectionRationalCycleTable) (bounded : ElectionRationalCycleBounded bound table)
    (scalar : Rat) (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleScale bound table scalar) observe=
      scalar*electionRationalCycleObservation table observe := by
  rw [election_rational_cycle_ENTIRE_scale_observation,
    election_rational_cycle_ENTIRE_bounded_observation bound table bounded]

theorem election_rational_cycle_ENTIRE_add_observation (bound : Nat)
    (tables : List ElectionRationalCycleTable) (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleAdd bound tables) observe=
      (tables.map (fun table => electionRationalCycleObservation table
        (fun key => if key.sum ≤ bound then observe key else 0))).sum := by
  unfold electionRationalCycleAdd
  rw [election_rational_cycle_ENTIRE_clean_observation,
    election_rational_cycle_ENTIRE_accumulate_observation]
  change 0+_=_
  rw [Rat.zero_add,election_rational_cycle_ENTIRE_observation_flatMap]
  rfl

theorem election_rational_cycle_ENTIRE_add_bounded_observation (bound : Nat)
    (tables : List ElectionRationalCycleTable)
    (bounded : ∀ table,table ∈ tables → ElectionRationalCycleBounded bound table)
    (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleAdd bound tables) observe=
      (tables.map (fun table => electionRationalCycleObservation table observe)).sum := by
  rw [election_rational_cycle_ENTIRE_add_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro table member
  exact election_rational_cycle_ENTIRE_bounded_observation bound table (bounded table member) observe

/-- The complete literal accumulator as a finite linear observation;
this retains every loop step and uses the same global cutoff in all powers. -/
theorem election_rational_cycle_ENTIRE_exp0_accumulator_observation (bound : Nat)
    (content : ElectionRationalCycleTable) (steps : Nat) (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleExp0State bound content steps).2 observe=
      electionRationalCycleObservation electionRationalCycleOne observe+
        ((List.range steps).map (fun index => mkRat 1 (Factorial (index+1))*
          electionRationalCycleObservation (electionRationalCyclePower bound content (index+1)) observe)).sum := by
  induction steps with
  | zero => exact (Rat.add_zero _).symm
  | succ steps ih =>
    change electionRationalCycleObservation (electionRationalCycleAdd bound
      [(electionRationalCycleExp0State bound content steps).2,
       electionRationalCycleScale bound
        (electionRationalCycleMul bound (electionRationalCycleExp0State bound content steps).1 content)
        (mkRat 1 (Factorial (steps+1)))]) observe=_
    rw [election_rational_cycle_ENTIRE_exp0_power_state]
    change electionRationalCycleObservation (electionRationalCycleAdd bound
      [(electionRationalCycleExp0State bound content steps).2,
       electionRationalCycleScale bound (electionRationalCyclePower bound content (steps+1))
        (mkRat 1 (Factorial (steps+1)))]) observe=_
    have bounded : ∀ table,table ∈
        [(electionRationalCycleExp0State bound content steps).2,
          electionRationalCycleScale bound (electionRationalCyclePower bound content (steps+1))
            (mkRat 1 (Factorial (steps+1)))] → ElectionRationalCycleBounded bound table := by
      intro table member
      rcases List.mem_cons.mp member with same | later
      · subst table
        exact election_rational_cycle_ENTIRE_exp0_state_bounded _ _ _
      · have same := List.mem_singleton.mp later
        subst table
        exact election_rational_cycle_ENTIRE_clean_bounded _ _
    rw [election_rational_cycle_ENTIRE_add_bounded_observation bound _ bounded]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    rw [election_rational_cycle_ENTIRE_scale_bounded_observation bound _
      (election_rational_cycle_ENTIRE_power_bounded bound content (steps+1)),ih,
      List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    exact Rat.add_assoc _ _ _

theorem election_rational_cycle_ENTIRE_literal_exp0_factorial_observation (bound : Nat)
    (content : ElectionRationalCycleTable) (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleExp0 bound content) observe=
      ((List.range (bound+1)).map (fun power => mkRat 1 (Factorial power)*
        electionRationalCycleObservation (electionRationalCyclePower bound content power) observe)).sum := by
  rw [election_rational_cycle_ENTIRE_range_sum_shift]
  have one : mkRat 1 (Factorial 0)=1 := rfl
  rw [one,Rat.one_mul]
  exact election_rational_cycle_ENTIRE_exp0_accumulator_observation bound content bound observe

theorem election_rational_cycle_ENTIRE_observation_sum {A : Type u} (labels : List A)
    (table : ElectionRationalCycleTable) (observe : A → List Nat → Rat) :
    electionRationalCycleObservation table (fun key => (labels.map (fun a => observe a key)).sum)=
      (labels.map (fun a => electionRationalCycleObservation table (observe a))).sum := by
  induction labels with
  | nil => exact election_rational_cycle_ENTIRE_observation_zero table
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [election_rational_cycle_ENTIRE_observation_add,ih]

theorem election_rational_cycle_ENTIRE_inverse_factorial_successor (power : Nat) :
    mkRat 1 (Factorial (power+1))*(power+1 : Nat)=mkRat 1 (Factorial power) := by
  have cast : ((power+1 : Nat) : Rat)=mkRat (power+1 : Nat) 1 := (mk_rat_integer _).symm
  rw [cast,Rat.mkRat_mul_mkRat,Int.one_mul,Nat.mul_one,Factorial]
  simpa only [Int.mul_one] using
    (Rat.mkRat_mul_left (n := (1 : Int)) (d := Factorial power) (show power+1≠0 by omega))

theorem election_rational_cycle_ENTIRE_Euler_minimum_degree (minimum : Nat)
    (table : ElectionRationalCycleTable) (positive : ElectionRationalCycleMinimumDegree minimum table) :
    ElectionRationalCycleMinimumDegree minimum (electionRationalCycleEuler table) := by
  intro entry member
  obtain ⟨original,originalMember,same⟩ := List.mem_map.mp member
  subst entry
  exact positive original originalMember

/-- The last omitted Euler term is literally an empty sparse output,
for every N, by the independently proved actual power support theorem. -/
theorem election_rational_cycle_ENTIRE_exp0_terminal_product_empty (bound : Nat)
    (content : ElectionRationalCycleTable) (positive : ElectionRationalCycleMinimumDegree 1 content) :
    electionRationalCycleMul bound (electionRationalCycleEuler content)
      (electionRationalCyclePower bound content bound)=[] := by
  have lower := election_rational_cycle_ENTIRE_mul_minimum_degree bound 1 bound
    (electionRationalCycleEuler content) (electionRationalCyclePower bound content bound)
    (election_rational_cycle_ENTIRE_Euler_minimum_degree 1 content positive)
    (election_rational_cycle_ENTIRE_power_minimum_degree bound content positive bound)
  have upper := election_rational_cycle_ENTIRE_clean_bounded bound
    (electionRationalCycleAccumulate (electionRationalCycleMulTerms bound
      (electionRationalCycleEuler content) (electionRationalCyclePower bound content bound)) [])
  cases same : electionRationalCycleMul bound (electionRationalCycleEuler content)
      (electionRationalCyclePower bound content bound) with
  | nil => rfl
  | cons entry rest =>
    have member : entry ∈ electionRationalCycleMul bound (electionRationalCycleEuler content)
        (electionRationalCyclePower bound content bound) := same ▸ List.mem_cons_self
    have large := lower entry member
    have small := upper entry member
    omega

theorem election_rational_cycle_ENTIRE_mul_exp0_factorial_observation (bound : Nat)
    (first content : ElectionRationalCycleTable) (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound first
        (electionRationalCycleExp0 bound content)) observe=
      ((List.range (bound+1)).map (fun power => mkRat 1 (Factorial power)*
        electionRationalCycleObservation (electionRationalCycleMul bound first
          (electionRationalCyclePower bound content power)) observe)).sum := by
  rw [election_rational_cycle_ENTIRE_mul_observation]
  simp only [election_rational_cycle_ENTIRE_literal_exp0_factorial_observation]
  rw [election_rational_cycle_ENTIRE_observation_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro power _
  rw [election_rational_cycle_ENTIRE_observation_scalar,
    ←election_rational_cycle_ENTIRE_mul_observation]

/-- Full source factorial telescope, with the actual last product proved
empty from positive degree support. This is an operator theorem; its
positive-item premise must still be discharged for the actual Adams input. -/
theorem election_rational_cycle_ENTIRE_literal_exp0_SET_EULER_observation (bound : Nat)
    (content : ElectionRationalCycleTable) (positive : ElectionRationalCycleMinimumDegree 1 content)
    (observe : List Nat → Rat) :
    electionRationalCycleObservation (electionRationalCycleEuler (electionRationalCycleExp0 bound content)) observe=
      electionRationalCycleObservation (electionRationalCycleMul bound (electionRationalCycleEuler content)
        (electionRationalCycleExp0 bound content)) observe := by
  have differentiated : electionRationalCycleObservation
        (electionRationalCycleEuler (electionRationalCycleExp0 bound content)) observe=
      ((List.range (bound+1)).map (fun power => mkRat 1 (Factorial power)*
        electionRationalCycleObservation
          (electionRationalCycleEuler (electionRationalCyclePower bound content power)) observe)).sum := by
    rw [election_rational_cycle_ENTIRE_Euler_observation,
      election_rational_cycle_ENTIRE_literal_exp0_factorial_observation]
    apply congrArg List.sum
    apply List.map_congr_left
    intro power _
    rw [election_rational_cycle_ENTIRE_Euler_observation]
  rw [differentiated,election_rational_cycle_ENTIRE_range_sum_shift]
  have zeroTerm : mkRat 1 (Factorial 0)*electionRationalCycleObservation
      (electionRationalCycleEuler (electionRationalCyclePower bound content 0)) observe=0 := by
    change mkRat 1 (Factorial 0)*electionRationalCycleObservation
      (electionRationalCycleEuler electionRationalCycleOne) observe=0
    rw [election_rational_cycle_ENTIRE_Euler_one_observation,Rat.mul_zero]
  rw [zeroTerm,Rat.zero_add]
  have terms : ((List.range bound).map (fun index => mkRat 1 (Factorial (index+1))*
        electionRationalCycleObservation
          (electionRationalCycleEuler (electionRationalCyclePower bound content (index+1))) observe)).sum=
      ((List.range bound).map (fun power => mkRat 1 (Factorial power)*
        electionRationalCycleObservation (electionRationalCycleMul bound (electionRationalCycleEuler content)
          (electionRationalCyclePower bound content power)) observe)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro power _
    rw [election_rational_cycle_ENTIRE_power_CLOSED_EULER_observation,←Rat.mul_assoc,
      election_rational_cycle_ENTIRE_inverse_factorial_successor]
  rw [terms,election_rational_cycle_ENTIRE_mul_exp0_factorial_observation,
    List.range_succ,List.map_append,List.sum_append]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
  rw [election_rational_cycle_ENTIRE_exp0_terminal_product_empty bound content positive]
  change _=_+mkRat 1 (Factorial bound)*0
  rw [Rat.mul_zero,Rat.add_zero]

theorem election_rational_cycle_ENTIRE_observation_actual_get (table : ElectionRationalCycleTable)
    (unique : electionRationalCycleUnique table) (key : List Nat) :
    electionRationalCycleObservation table (fun candidate => if candidate=key then 1 else 0)=
      electionRationalCycleGet table key := by
  rw [←election_rational_cycle_ENTIRE_coefficient_actual_get table unique key]
  unfold electionRationalCycleObservation electionRationalCycleCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  by_cases same : entry.fst=key
  · simp only [ite_eq_left same,Rat.mul_one]
  · simp only [ite_eq_right same,Rat.mul_zero]

theorem election_rational_cycle_ENTIRE_power_CLOSED_EULER_get (bound : Nat)
    (content : ElectionRationalCycleTable) (power : Nat) (key : List Nat) :
    electionRationalCycleGet
        (electionRationalCycleEuler (electionRationalCyclePower bound content (power+1))) key=
      (power+1 : Nat)*electionRationalCycleGet
        (electionRationalCycleMul bound (electionRationalCycleEuler content)
          (electionRationalCyclePower bound content power)) key := by
  have law := election_rational_cycle_ENTIRE_power_CLOSED_EULER_observation bound content power
    (fun candidate => if candidate=key then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _
      (election_rational_cycle_ENTIRE_Euler_unique _ (election_rational_cycle_ENTIRE_power_unique _ _ _)),
    election_rational_cycle_ENTIRE_observation_actual_get _
      (election_rational_cycle_ENTIRE_mul_unique _ _ _)] at law
  exact law

/-- The actual literal exp0 DEFAULT GETTER satisfies the entire SET
Euler equation, at every N/key including cutoff zeros. No exponential
equation or grammar is an input premise. The explicit positive-item
condition remains to be joined to the actual complete Adams producer. -/
theorem election_rational_cycle_ENTIRE_literal_exp0_SET_EULER_get (bound : Nat)
    (content : ElectionRationalCycleTable) (positive : ElectionRationalCycleMinimumDegree 1 content)
    (key : List Nat) :
    (key.sum : Rat)*electionRationalCycleGet (electionRationalCycleExp0 bound content) key=
      electionRationalCycleGet (electionRationalCycleMul bound (electionRationalCycleEuler content)
        (electionRationalCycleExp0 bound content)) key := by
  have law := election_rational_cycle_ENTIRE_literal_exp0_SET_EULER_observation bound content positive
    (fun candidate => if candidate=key then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _
      (election_rational_cycle_ENTIRE_Euler_unique _ (election_rational_cycle_ENTIRE_literal_exp0_unique _ _)),
    election_rational_cycle_ENTIRE_observation_actual_get _
      (election_rational_cycle_ENTIRE_mul_unique _ _ _),election_rational_cycle_ENTIRE_Euler_get] at law
  exact law

theorem election_rational_cycle_ENTIRE_literal_exp0_SET_constant_get (bound : Nat)
    (content : ElectionRationalCycleTable) (positive : ElectionRationalCycleMinimumDegree 1 content) :
    electionRationalCycleGet (electionRationalCycleExp0 bound content) []=1 := by
  rw [election_rational_cycle_ENTIRE_literal_exp0_degree_power_get bound content positive [] (Nat.zero_le bound)]
  change (1 : Rat)*1+0=1
  rw [Rat.one_mul,Rat.add_zero]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal

universe u

theorem election_sparse_rational_ENTIRE_sum_zero {A : Type u} (labels : List A) (weight : A → Rat)
    (zero : ∀ a,a ∈ labels → weight a=0) : (labels.map weight).sum=0 := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    simp only [List.map_cons,List.sum_cons,zero a List.mem_cons_self,
      ih (fun b member => zero b (List.mem_cons_of_mem a member)),Rat.zero_add]

theorem election_sparse_rational_ENTIRE_sum_single {A : Type u} [DecidableEq A]
    (labels : List A) (unique : labels.Nodup) (key : A) (member : key ∈ labels) (value : Rat) :
    (labels.map (fun a => if a=key then value else 0)).sum=value := by
  induction labels with
  | nil => cases member
  | cons a labels ih =>
    have parts := List.nodup_cons.mp unique
    by_cases same : a=key
    · subst a
      rw [List.map_cons,List.sum_cons,ite_eq_left rfl]
      rw [election_sparse_rational_ENTIRE_sum_zero labels _ (by
        intro b present
        change (if b=key then value else 0)=0
        have different : b≠key := fun eq => parts.1 (eq ▸ present)
        exact ite_eq_right different),Rat.add_zero]
    · have later : key ∈ labels := (List.mem_cons.mp member).resolve_left (Ne.symm same)
      rw [List.map_cons,List.sum_cons,ite_eq_right same,Rat.zero_add,ih parts.2 later]

theorem election_sparse_rational_ENTIRE_sum_mul_right {A : Type u} (labels : List A)
    (scalar : Rat) (weight : A → Rat) :
    (labels.map (fun a => weight a*scalar)).sum=(labels.map weight).sum*scalar := by
  calc
    _=(labels.map (fun a => scalar*weight a)).sum :=
      congrArg List.sum (List.map_congr_left (fun a _ => Rat.mul_comm _ _))
    _=scalar*(labels.map weight).sum := election_sparse_rational_ENTIRE_sum_mul_left _ _ _
    _=_ := Rat.mul_comm _ _

/-- Every ordered subinventory is represented in the COMPLETE literal
multiset loop, including the empty and full selections. -/
theorem election_cycle_word_ENTIRE_subinventory_member (word selected : List Nat)
    (ordered : selected.Pairwise (· ≤ ·)) (bounded : ∀ length,selected.count length ≤ word.count length) :
    selected ∈ standaloneUnlabeledMsSubs word := by
  classical
  let counts : FiberSelectionVector (finListing word.length) (massValueTag word) := fun c =>
    ⟨selected.count c.val,Nat.lt_succ_of_le (Nat.le_trans (bounded c.val) (Nat.le_of_eq
      (mass_value_tag_fiber_size word c).symm))⟩
  apply (standalone_unlabeled_ms_subs_support word selected).mpr
  refine ⟨counts,?_⟩
  apply election_sorted_words_ENTIRE_count_injective _ selected (sorted_mass_list_ordered _) ordered
  funext length
  change (histogramSelectedTuple (finListing word.length) (massValueClassListing word)
    (massValueTag word) Subtype.val counts).count length=selected.count length
  by_cases present : length ∈ word
  · exact mass_histogram_selected_tuple_count word counts ⟨length,present⟩
  · have absent : length ∉ histogramSelectedTuple (finListing word.length) (massValueClassListing word)
        (massValueTag word) Subtype.val counts := fun member => present
          (standalone_unlabeled_ms_selected_support word counts length member)
    rw [List.count_eq_zero_of_not_mem absent]
    have zero := List.count_eq_zero_of_not_mem present
    have bound := bounded length
    omega

theorem election_cycle_word_ENTIRE_selected_remainder_concat (word selected : List Nat)
    (ordered : word.Pairwise (· ≤ ·)) (member : selected ∈ standaloneUnlabeledMsSubs word) :
    sortedMassList (selected++standaloneUnlabeledMsSub word selected)=word := by
  apply election_sorted_words_ENTIRE_count_injective _ word (sorted_mass_list_ordered _) ordered
  funext length
  rw [(sorted_mass_list_permutation _).count_eq,List.count_append,standalone_unlabeled_ms_sub_count]
  have bound := standalone_unlabeled_ms_subs_count_bound word selected member length
  omega

theorem election_cycle_word_ENTIRE_matching_pair_selection (word first second : List Nat)
    (firstOrdered : first.Pairwise (· ≤ ·)) (secondOrdered : second.Pairwise (· ≤ ·))
    (same : sortedMassList (first++second)=word) :
    first ∈ standaloneUnlabeledMsSubs word ∧ second=standaloneUnlabeledMsSub word first := by
  have counts : ∀ length,word.count length=first.count length+second.count length := by
    intro length
    rw [←same,(sorted_mass_list_permutation _).count_eq,List.count_append]
  constructor
  · apply election_cycle_word_ENTIRE_subinventory_member word first firstOrdered
    intro length
    rw [counts]
    omega
  · apply election_sorted_words_ENTIRE_count_injective second _ secondOrdered (sorted_mass_list_ordered _)
    funext length
    change second.count length=(standaloneUnlabeledMsSub word first).count length
    rw [standalone_unlabeled_ms_sub_count,counts]
    omega

theorem election_cycle_word_ENTIRE_Cauchy_pair_split (word first second : List Nat)
    (wordOrdered : word.Pairwise (· ≤ ·)) (firstOrdered : first.Pairwise (· ≤ ·))
    (secondOrdered : second.Pairwise (· ≤ ·)) (left right : Rat) :
    (if sortedMassList (first++second)=word then left*right else 0)=
      ((standaloneUnlabeledMsSubs word).map (fun selected =>
        (if first=selected then left else 0)*
          (if second=standaloneUnlabeledMsSub word selected then right else 0))).sum := by
  by_cases same : sortedMassList (first++second)=word
  · have selected := election_cycle_word_ENTIRE_matching_pair_selection word first second firstOrdered secondOrdered same
    rw [ite_eq_left same]
    have cells : ((standaloneUnlabeledMsSubs word).map (fun selected =>
        (if first=selected then left else 0)*(if second=standaloneUnlabeledMsSub word selected then right else 0)))=
        (standaloneUnlabeledMsSubs word).map (fun selected => if selected=first then left*right else 0) := by
      apply List.map_congr_left
      intro candidate _
      by_cases equal : candidate=first
      · subst candidate
        rw [ite_eq_left rfl,ite_eq_left selected.2,ite_eq_left rfl]
      · rw [ite_eq_right (Ne.symm equal),ite_eq_right equal,Rat.zero_mul]
    rw [cells,election_sparse_rational_ENTIRE_sum_single _ (standalone_unlabeled_ms_subs_nodup word)
      first selected.1]
  · rw [ite_eq_right same]
    apply Eq.symm
    apply election_sparse_rational_ENTIRE_sum_zero
    intro selected member
    by_cases leftSame : first=selected
    · have rightDifferent : second≠standaloneUnlabeledMsSub word selected := by
        intro rightSame
        apply same
        rw [leftSame,rightSame]
        exact election_cycle_word_ENTIRE_selected_remainder_concat word selected wordOrdered member
      rw [ite_eq_left leftSame,ite_eq_right rightDifferent,Rat.mul_zero]
    · rw [ite_eq_right leftSame,Rat.zero_mul]

def ElectionRationalCycleOrdered (table : ElectionRationalCycleTable) : Prop :=
  ∀ entry,entry ∈ table → entry.fst.Pairwise (· ≤ ·)

/-- Every literal sorted Cauchy pair is grouped into its UNIQUE full
cycle subinventory. Repeated cycles create NO extra binomial factor. -/
theorem election_rational_cycle_ENTIRE_mul_FULL_multiset_get (bound : Nat)
    (first second : ElectionRationalCycleTable)
    (firstOrdered : ElectionRationalCycleOrdered first) (secondOrdered : ElectionRationalCycleOrdered second)
    (firstUnique : electionRationalCycleUnique first) (secondUnique : electionRationalCycleUnique second)
    (word : List Nat) (ordered : word.Pairwise (· ≤ ·)) (bounded : word.sum ≤ bound) :
    electionRationalCycleGet (electionRationalCycleMul bound first second) word=
      ((standaloneUnlabeledMsSubs word).map (fun selected =>
        electionRationalCycleGet first selected*
          electionRationalCycleGet second (standaloneUnlabeledMsSub word selected))).sum := by
  rw [election_rational_cycle_ENTIRE_mul_full_Cauchy_get bound first second word bounded]
  have rows : ∀ p,p ∈ first → (second.map (fun q =>
        if sortedMassList (p.fst++q.fst)=word then p.snd*q.snd else 0)).sum=
      ((standaloneUnlabeledMsSubs word).map (fun selected =>
        (if p.fst=selected then p.snd else 0)*electionRationalCycleGet second
          (standaloneUnlabeledMsSub word selected))).sum := by
    intro p member
    have split : (second.map (fun q => if sortedMassList (p.fst++q.fst)=word then p.snd*q.snd else 0))=
        second.map (fun q => ((standaloneUnlabeledMsSubs word).map (fun selected =>
          (if p.fst=selected then p.snd else 0)*
            (if q.fst=standaloneUnlabeledMsSub word selected then q.snd else 0))).sum) := by
      apply List.map_congr_left
      intro q qMember
      exact election_cycle_word_ENTIRE_Cauchy_pair_split word p.fst q.fst ordered
        (firstOrdered p member) (secondOrdered q qMember) p.snd q.snd
    rw [split,election_sparse_rational_ENTIRE_sum_exchange]
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    rw [election_sparse_rational_ENTIRE_sum_mul_left,
      ←election_rational_cycle_ENTIRE_coefficient_actual_get second secondUnique]
    rfl
  rw [congrArg List.sum (List.map_congr_left rows),election_sparse_rational_ENTIRE_sum_exchange]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [election_sparse_rational_ENTIRE_sum_mul_right,
    ←election_rational_cycle_ENTIRE_coefficient_actual_get first firstUnique]
  rfl

theorem election_cycle_word_ENTIRE_numeric_selection_rational (profile : NumericCycleProfile)
    (value : List Nat → Rat) :
    ((standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)).map value).sum=
      ((numericCycleVectorArithmeticListing profile).elements.map
        (fun selected => value (standaloneUnlabeledVectorWord profile selected))).sum := by
  have moved := weighted_sum_relabel_rational (standaloneUnlabeledSourceSubsetListing profile)
    (numericCycleVectorArithmeticListing profile) (standaloneUnlabeledSourceSubsetLabels profile)
    (fun word => value word.val) (fun selected => value (standaloneUnlabeledVectorWord profile selected))
    (fun word => congrArg value (standalone_unlabeled_vector_word_inverse profile word.val word.property).symm)
  change (((standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)).attach).map
    (fun word => value word.val)).sum=_ at moved
  rw [List.attach_map_val] at moved
  exact moved

/-- Full actual dictionary multiply getter in the original independent
numeric cycle-inventory coordinates; every repeated-cycle selection occurs once. -/
theorem election_rational_cycle_ENTIRE_mul_FULL_cycle_inventory_get (bound : Nat)
    (first second : ElectionRationalCycleTable)
    (firstOrdered : ElectionRationalCycleOrdered first) (secondOrdered : ElectionRationalCycleOrdered second)
    (firstUnique : electionRationalCycleUnique first) (secondUnique : electionRationalCycleUnique second)
    (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile ≤ bound) :
    electionRationalCycleGet (electionRationalCycleMul bound first second) (unrestrictedCycleProfileWord profile)=
      ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
        electionRationalCycleGet first (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*
        electionRationalCycleGet second (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected)))).sum := by
  rw [election_rational_cycle_ENTIRE_mul_FULL_multiset_get bound first second firstOrdered secondOrdered
    firstUnique secondUnique _ (ggf_profile_word_ordered profile) (by rw [unrestricted_profile_word_weight];exact bounded),
    election_cycle_word_ENTIRE_numeric_selection_rational]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [standalone_unlabeled_vector_word_remainder]
  rfl

theorem election_rational_cycle_ENTIRE_ordered_key (table : ElectionRationalCycleTable)
    (ordered : ElectionRationalCycleOrdered table) (key : List Nat) (member : key ∈ table.map Prod.fst) :
    key.Pairwise (· ≤ ·) := by
  obtain ⟨entry,present,same⟩ := List.mem_map.mp member
  exact same ▸ ordered entry present

theorem election_rational_cycle_ENTIRE_clean_ordered (bound : Nat) (table : ElectionRationalCycleTable)
    (ordered : ElectionRationalCycleOrdered table) :
    ElectionRationalCycleOrdered (electionRationalCycleClean bound table) := by
  intro entry member
  exact ordered entry (List.mem_filter.mp member).1

theorem election_rational_cycle_ENTIRE_Euler_ordered (table : ElectionRationalCycleTable)
    (ordered : ElectionRationalCycleOrdered table) : ElectionRationalCycleOrdered (electionRationalCycleEuler table) := by
  intro entry member
  obtain ⟨original,present,same⟩ := List.mem_map.mp member
  subst entry
  exact ordered original present

theorem election_rational_cycle_ENTIRE_mul_ordered (bound : Nat) (first second : ElectionRationalCycleTable) :
    ElectionRationalCycleOrdered (electionRationalCycleMul bound first second) := by
  intro entry member
  obtain ⟨p,_,q,_,same,_⟩ := election_rational_cycle_ENTIRE_mul_physical_keys bound first second entry.fst
    (List.mem_map.mpr ⟨entry,member,rfl⟩)
  rw [same]
  exact sorted_mass_list_ordered _

theorem election_rational_cycle_ENTIRE_scale_ordered (bound : Nat) (table : ElectionRationalCycleTable)
    (ordered : ElectionRationalCycleOrdered table) (scalar : Rat) :
    ElectionRationalCycleOrdered (electionRationalCycleScale bound table scalar) := by
  apply election_rational_cycle_ENTIRE_clean_ordered
  intro entry member
  obtain ⟨original,present,same⟩ := List.mem_map.mp member
  subst entry
  exact ordered original present

theorem election_rational_cycle_ENTIRE_accumulate_ordered (entries initial : ElectionRationalCycleTable)
    (entriesOrdered : ElectionRationalCycleOrdered entries) (initialOrdered : ElectionRationalCycleOrdered initial) :
    ElectionRationalCycleOrdered (electionRationalCycleAccumulate entries initial) := by
  intro entry member
  have original := election_rational_cycle_ENTIRE_accumulate_keys entries initial entry.fst
    (List.mem_map.mpr ⟨entry,member,rfl⟩)
  rcases original with added | old
  · exact election_rational_cycle_ENTIRE_ordered_key entries entriesOrdered _ added
  · exact election_rational_cycle_ENTIRE_ordered_key initial initialOrdered _ old

theorem election_rational_cycle_ENTIRE_add_ordered (bound : Nat) (tables : List ElectionRationalCycleTable)
    (ordered : ∀ table,table ∈ tables → ElectionRationalCycleOrdered table) :
    ElectionRationalCycleOrdered (electionRationalCycleAdd bound tables) := by
  apply election_rational_cycle_ENTIRE_clean_ordered
  apply election_rational_cycle_ENTIRE_accumulate_ordered
  · intro entry member
    obtain ⟨table,present,entryMember⟩ := List.mem_flatMap.mp member
    exact ordered table present entry entryMember
  · intro entry absent
    cases absent

theorem election_rational_cycle_ENTIRE_one_ordered : ElectionRationalCycleOrdered electionRationalCycleOne := by
  intro entry member
  have same := List.mem_singleton.mp member
  subst entry
  exact List.Pairwise.nil

theorem election_rational_cycle_ENTIRE_exp0_ordered (bound : Nat) (content : ElectionRationalCycleTable) (steps : Nat) :
    ElectionRationalCycleOrdered (electionRationalCycleExp0State bound content steps).2 := by
  induction steps with
  | zero => exact election_rational_cycle_ENTIRE_one_ordered
  | succ steps ih =>
    apply election_rational_cycle_ENTIRE_add_ordered
    intro table member
    rcases List.mem_cons.mp member with same | later
    · subst table
      exact ih
    · have same := List.mem_singleton.mp later
      subst table
      exact election_rational_cycle_ENTIRE_scale_ordered _ _ (election_rational_cycle_ENTIRE_mul_ordered _ _ _) _

/-- Literal sparse exp0 satisfies the FULL independent numeric-cycle
Euler equation. No binomial factor or abstract Cauchy product is assumed. -/
theorem election_rational_cycle_ENTIRE_exp0_FULL_cycle_inventory_EULER (bound : Nat)
    (content : ElectionRationalCycleTable) (ordered : ElectionRationalCycleOrdered content)
    (unique : electionRationalCycleUnique content) (positive : ElectionRationalCycleMinimumDegree 1 content)
    (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile ≤ bound) :
    (numericCycleProfileWeight profile : Rat)*
        electionRationalCycleGet (electionRationalCycleExp0 bound content) (unrestrictedCycleProfileWord profile)=
      ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
        (numericCycleProfileWeight (numericCycleSelectedProfile profile selected) : Rat)*
          electionRationalCycleGet content (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*
          electionRationalCycleGet (electionRationalCycleExp0 bound content)
            (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected)))).sum := by
  have law := election_rational_cycle_ENTIRE_literal_exp0_SET_EULER_get bound content positive
    (unrestrictedCycleProfileWord profile)
  rw [unrestricted_profile_word_weight,
    election_rational_cycle_ENTIRE_mul_FULL_cycle_inventory_get bound (electionRationalCycleEuler content)
      (electionRationalCycleExp0 bound content) (election_rational_cycle_ENTIRE_Euler_ordered content ordered)
      (election_rational_cycle_ENTIRE_exp0_ordered bound content bound)
      (election_rational_cycle_ENTIRE_Euler_unique content unique)
      (election_rational_cycle_ENTIRE_literal_exp0_unique bound content) profile bounded] at law
  simpa only [election_rational_cycle_ENTIRE_Euler_get,unrestricted_profile_word_weight] using law

/-- Finite source cutoff version of the ORIGINAL forest Euler uniqueness
theorem. Only smaller actual profile weights are used in the induction. -/
theorem election_focus_SET_ENTIRE_original_EULER_solution_unique_below (bound : Nat)
    (candidate : NumericCycleProfile → Rat)
    (empty : ∀ profile,numericCycleProfileWeight profile=0 → candidate profile=1)
    (equation : ∀ profile,numericCycleProfileWeight profile ≤ bound →
      (numericCycleProfileWeight profile : Rat)*candidate profile=
        ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
          (numericCycleProfileWeight (numericCycleSelectedProfile profile selected) : Rat)*
            electionOriginalFocusAdamsContentCoefficient (numericCycleSelectedProfile profile selected)*
            candidate (numericCycleRemainderProfile profile selected))).sum) :
    ∀ profile,numericCycleProfileWeight profile ≤ bound →
      candidate profile=electionOriginalFocusForestCycleCoefficient profile := by
  have all : ∀ n,∀ profile,numericCycleProfileWeight profile=n → numericCycleProfileWeight profile ≤ bound →
      candidate profile=electionOriginalFocusForestCycleCoefficient profile := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro profile size bounded
      by_cases zero : numericCycleProfileWeight profile=0
      · exact (empty profile zero).trans (election_focus_SET_ENTIRE_zero_weight_original_coefficient profile zero).symm
      · have terms : ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
            (numericCycleProfileWeight (numericCycleSelectedProfile profile selected) : Rat)*
              electionOriginalFocusAdamsContentCoefficient (numericCycleSelectedProfile profile selected)*
              candidate (numericCycleRemainderProfile profile selected))).sum=
          ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
            (numericCycleProfileWeight (numericCycleSelectedProfile profile selected) : Rat)*
              electionOriginalFocusAdamsContentCoefficient (numericCycleSelectedProfile profile selected)*
              electionOriginalFocusForestCycleCoefficient (numericCycleRemainderProfile profile selected))).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro selected _
          by_cases selectedZero : numericCycleProfileWeight (numericCycleSelectedProfile profile selected)=0
          · rw [selectedZero]
            change (0 : Rat)*_*_=(0 : Rat)*_*_
            simp only [Rat.zero_mul]
          · have split := numeric_selection_profile_weight_split profile selected
            have smaller : numericCycleProfileWeight (numericCycleRemainderProfile profile selected)<n := by omega
            rw [ih (numericCycleProfileWeight (numericCycleRemainderProfile profile selected)) smaller
              (numericCycleRemainderProfile profile selected) rfl (by omega)]
        have same := (equation profile bounded).trans (terms.trans
          (election_numeric_focus_SET_ENTIRE_original_normalized_EULER_recursion profile).symm)
        have scaled := congrArg (fun value : Rat => mkRat 1 (numericCycleProfileWeight profile)*value) same
        have positive : 0<numericCycleProfileWeight profile := Nat.pos_of_ne_zero zero
        rw [←Rat.mul_assoc,rational_reciprocal_nat_cancel _ positive,Rat.one_mul,
          ←Rat.mul_assoc,rational_reciprocal_nat_cancel _ positive,Rat.one_mul] at scaled
        exact scaled
  exact fun profile bounded => all (numericCycleProfileWeight profile) profile rfl bounded

theorem election_cycle_word_ENTIRE_positive_zero_mass_empty (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (zero : word.sum=0) : word=[] := by
  cases word with
  | nil => rfl
  | cons length rest =>
    have lower := positive length List.mem_cons_self
    change length+rest.sum=0 at zero
    omega

/-- Complete original graph-coefficient bridge for the actual literal
exp0 operator, once its input dictionary models the independently proved
original Adams content. Input identification is an explicit separate premise. -/
theorem election_original_focus_forest_ENTIRE_actual_exp0_from_Adams_dictionary (bound : Nat)
    (content : ElectionRationalCycleTable) (ordered : ElectionRationalCycleOrdered content)
    (unique : electionRationalCycleUnique content) (positive : ElectionRationalCycleMinimumDegree 1 content)
    (model : ∀ profile,numericCycleProfileWeight profile ≤ bound →
      electionRationalCycleGet content (unrestrictedCycleProfileWord profile)=
        electionOriginalFocusAdamsContentCoefficient profile) :
    ∀ profile,numericCycleProfileWeight profile ≤ bound →
      electionRationalCycleGet (electionRationalCycleExp0 bound content) (unrestrictedCycleProfileWord profile)=
        electionOriginalFocusForestCycleCoefficient profile := by
  apply election_focus_SET_ENTIRE_original_EULER_solution_unique_below bound
  · intro profile zero
    have empty := election_cycle_word_ENTIRE_positive_zero_mass_empty (unrestrictedCycleProfileWord profile)
      (unrestricted_profile_word_positive profile) ((unrestricted_profile_word_weight profile).trans zero)
    rw [empty,election_rational_cycle_ENTIRE_literal_exp0_SET_constant_get bound content positive]
  · intro profile bounded
    refine (election_rational_cycle_ENTIRE_exp0_FULL_cycle_inventory_EULER bound content ordered unique positive profile bounded).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    rw [model _ (Nat.le_trans (numeric_selected_profile_weight_le profile selected) bounded)]

/-- Independent finite cover of ALL positive sorted monomials of degree
at most N. This is a specification domain, not the source rooted producer. -/
def electionRationalCycleCompleteKeys (bound : Nat) : List (List Nat) :=
  (List.range (bound+1)).flatMap pythonPartsSource

theorem election_rational_cycle_ENTIRE_complete_keys_support (bound : Nat) (word : List Nat) :
    word ∈ electionRationalCycleCompleteKeys bound ↔
      word.sum ≤ bound ∧ (∀ length,length ∈ word → 0<length) ∧ word.Pairwise (· ≤ ·) := by
  constructor
  · intro member
    obtain ⟨degree,present,wordMember⟩ := List.mem_flatMap.mp member
    have within := List.mem_range.mp present
    have valid := (python_parts_source_support_iff degree word).mp wordMember
    exact ⟨by rw [valid.1];omega,valid.2⟩
  · intro valid
    exact List.mem_flatMap.mpr ⟨word.sum,List.mem_range.mpr (by omega),
      (python_parts_source_support_iff word.sum word).mpr ⟨rfl,valid.2⟩⟩

theorem election_rational_cycle_ENTIRE_complete_keys_unique (bound : Nat) :
    (electionRationalCycleCompleteKeys bound).Nodup := by
  apply flatMap_nodup_on (List.nodup_range (n := bound+1))
  · intro degree
    exact python_parts_source_nodup degree
  · intro first _ second _ different left leftMember right rightMember same
    have firstSize := ((python_parts_source_support_iff first left).mp leftMember).1
    have secondSize := ((python_parts_source_support_iff second right).mp rightMember).1
    exact different (firstSize.symm.trans ((congrArg List.sum same).trans secondSize))

theorem election_rational_cycle_ENTIRE_complete_values_get (keys : List (List Nat))
    (value : List Nat → Rat) (key : List Nat) (member : key ∈ keys) :
    electionRationalCycleGet (keys.map (fun word => (word,value word))) key=value key := by
  induction keys with
  | nil => cases member
  | cons head keys ih =>
    by_cases same : head=key
    · subst head
      simp only [List.map_cons,electionRationalCycleGet,ite_true]
    · rw [List.map_cons,electionRationalCycleGet,ite_eq_right same]
      exact ih ((List.mem_cons.mp member).resolve_left (Ne.symm same))

noncomputable def electionOriginalFocusAdamsSpecificationValue (bound : Nat) (word : List Nat) : Rat :=
  ((finListing bound).elements.map (fun period => electionFocusAdamsSourceTerm bound (period.val+1) word)).sum

/-- Complete finite dictionary of the independently counted original
Adams content. The literal adams/mset producer is NOT defined by this
specification and remains a separate implementation correspondence. -/
noncomputable def electionOriginalFocusAdamsSpecificationDictionary (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound ((electionRationalCycleCompleteKeys bound).map
    (fun word => (word,electionOriginalFocusAdamsSpecificationValue bound word)))

theorem election_original_focus_adams_ENTIRE_specification_empty (bound : Nat) :
    electionOriginalFocusAdamsSpecificationValue bound []=0 := by
  apply election_sparse_rational_ENTIRE_sum_zero
  intro period _
  exact election_focus_adams_source_ENTIRE_period_above_degree bound (period.val+1) []
    (by intro length absent;cases absent) (Nat.zero_lt_succ period.val)

theorem election_original_focus_adams_ENTIRE_specification_raw_unique (bound : Nat) :
    electionRationalCycleUnique ((electionRationalCycleCompleteKeys bound).map
      (fun word => (word,electionOriginalFocusAdamsSpecificationValue bound word))) := by
  unfold electionRationalCycleUnique
  rw [List.map_map]
  change ((electionRationalCycleCompleteKeys bound).map id).Nodup
  rw [List.map_id]
  exact election_rational_cycle_ENTIRE_complete_keys_unique bound

theorem election_original_focus_adams_ENTIRE_specification_unique (bound : Nat) :
    electionRationalCycleUnique (electionOriginalFocusAdamsSpecificationDictionary bound) :=
  election_rational_cycle_ENTIRE_clean_unique _ _
    (election_original_focus_adams_ENTIRE_specification_raw_unique bound)

theorem election_original_focus_adams_ENTIRE_specification_ordered (bound : Nat) :
    ElectionRationalCycleOrdered (electionOriginalFocusAdamsSpecificationDictionary bound) := by
  apply election_rational_cycle_ENTIRE_clean_ordered
  intro entry member
  obtain ⟨word,present,same⟩ := List.mem_map.mp member
  subst entry
  exact ((election_rational_cycle_ENTIRE_complete_keys_support bound word).mp present).2.2

/-- Positive support is DERIVED from the full original Adams zero
constant, the independent complete key domain, and literal source cleanup. -/
theorem election_original_focus_adams_ENTIRE_specification_positive (bound : Nat) :
    ElectionRationalCycleMinimumDegree 1 (electionOriginalFocusAdamsSpecificationDictionary bound) := by
  intro entry member
  have keep := List.mem_filter.mp member
  obtain ⟨word,present,same⟩ := List.mem_map.mp keep.1
  subst entry
  have valid := (election_rational_cycle_ENTIRE_complete_keys_support bound word).mp present
  have nonzero : electionOriginalFocusAdamsSpecificationValue bound word≠0 :=
    (of_decide_eq_true keep.2).1
  have mass : word.sum≠0 := by
    intro zero
    have empty := election_cycle_word_ENTIRE_positive_zero_mass_empty word valid.2.1 zero
    subst word
    exact nonzero (election_original_focus_adams_ENTIRE_specification_empty bound)
  exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero mass)

/-- The finite specification dictionary models the TRUE original Adams
coefficient on EVERY cycle profile under the SAME arbitrary global cutoff. -/
theorem election_original_focus_adams_ENTIRE_specification_get (bound : Nat)
    (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile ≤ bound) :
    electionRationalCycleGet (electionOriginalFocusAdamsSpecificationDictionary bound)
        (unrestrictedCycleProfileWord profile)=electionOriginalFocusAdamsContentCoefficient profile := by
  have wordBound : (unrestrictedCycleProfileWord profile).sum ≤ bound := by
    rw [unrestricted_profile_word_weight]
    exact bounded
  have member := (election_rational_cycle_ENTIRE_complete_keys_support bound
    (unrestrictedCycleProfileWord profile)).mpr
      ⟨wordBound,unrestricted_profile_word_positive profile,ggf_profile_word_ordered profile⟩
  unfold electionOriginalFocusAdamsSpecificationDictionary
  rw [election_rational_cycle_ENTIRE_clean_get _ _
      (election_original_focus_adams_ENTIRE_specification_raw_unique bound),ite_eq_left wordBound,
    election_rational_cycle_ENTIRE_complete_values_get _ _ _ member]
  exact election_literal_focus_adams_content_ENTIRE_all_bounds bound profile bounded

/-- ALL original fixed focus forests have exactly the coefficient of
the actual literal exp0 applied to their COMPLETE original Adams content,
for EVERY N/profile of degree ≤ N. The positive support, actual sparse
Euler/base, full cycle-subinventory convolution and original graph Euler
uniqueness are ALL discharged here. No source T producer or cache claim. -/
theorem election_original_focus_forest_ENTIRE_literal_exp0_COMPLETE_Adams_content (bound : Nat)
    (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile ≤ bound) :
    electionRationalCycleGet
        (electionRationalCycleExp0 bound (electionOriginalFocusAdamsSpecificationDictionary bound))
        (unrestrictedCycleProfileWord profile)=electionOriginalFocusForestCycleCoefficient profile := by
  exact election_original_focus_forest_ENTIRE_actual_exp0_from_Adams_dictionary bound
    (electionOriginalFocusAdamsSpecificationDictionary bound)
    (election_original_focus_adams_ENTIRE_specification_ordered bound)
    (election_original_focus_adams_ENTIRE_specification_unique bound)
    (election_original_focus_adams_ENTIRE_specification_positive bound)
    (election_original_focus_adams_ENTIRE_specification_get bound) profile bounded

/-- Literal source adams: filter by sum(p)*k, multiply each tuple
coordinate by k, then perform the original nonzero/cutoff cleanup. -/
def electionRationalCycleAdams (bound : Nat) (table : ElectionRationalCycleTable)
    (period : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound
    ((table.filter (fun entry => decide (entry.fst.sum*period ≤ bound))).map
      (fun entry => (electionPowerSumAdamsKey period entry.fst,entry.snd)))

theorem election_rational_cycle_ENTIRE_filter_key_get (table : ElectionRationalCycleTable)
    (predicate : List Nat → Prop) [DecidablePred predicate] (key : List Nat) :
    electionRationalCycleGet (table.filter (fun entry => decide (predicate entry.fst))) key=
      if predicate key then electionRationalCycleGet table key else 0 := by
  induction table with
  | nil => simp [electionRationalCycleGet]
  | cons entry rest ih =>
    by_cases same : entry.fst=key
    · subst key
      by_cases keep : predicate entry.fst
      · simp only [List.filter_cons,decide_eq_true keep,ite_true,electionRationalCycleGet,ite_eq_left keep]
      · simp only [List.filter_cons,decide_eq_false keep,Bool.false_eq_true,ite_false,
          electionRationalCycleGet,ite_eq_right keep,ih]
    · by_cases keep : predicate entry.fst
      · simp only [List.filter_cons,decide_eq_true keep,ite_true,electionRationalCycleGet,ite_eq_right same,ih]
      · simp only [List.filter_cons,decide_eq_false keep,Bool.false_eq_true,ite_false,
          electionRationalCycleGet,ite_eq_right same,ih]

theorem election_rational_cycle_ENTIRE_Adams_map_unique (table : ElectionRationalCycleTable)
    (unique : electionRationalCycleUnique table) (period : Nat) (positive : 0<period) :
    electionRationalCycleUnique (table.map (fun entry => (electionPowerSumAdamsKey period entry.fst,entry.snd))) := by
  have mapped := nodup_map_on unique (fun first _ second _ same =>
    election_power_sum_adams_ENTIRE_key_injective period positive first second same)
  simpa only [electionRationalCycleUnique,List.map_map,Function.comp_def] using mapped

theorem election_rational_cycle_ENTIRE_Adams_unique (bound : Nat) (table : ElectionRationalCycleTable)
    (unique : electionRationalCycleUnique table) (period : Nat) (positive : 0<period) :
    electionRationalCycleUnique (electionRationalCycleAdams bound table period) := by
  apply election_rational_cycle_ENTIRE_clean_unique
  apply election_rational_cycle_ENTIRE_Adams_map_unique _ _ period positive
  exact List.pairwise_map.mpr (List.Pairwise.filter _ (List.pairwise_map.mp unique))

theorem election_rational_cycle_ENTIRE_Adams_map_get (table : ElectionRationalCycleTable)
    (period : Nat) (positive : 0<period) (key : List Nat) :
    electionRationalCycleGet (table.map (fun entry => (electionPowerSumAdamsKey period entry.fst,entry.snd)))
      (electionPowerSumAdamsKey period key)=electionRationalCycleGet table key := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    by_cases same : entry.fst=key
    · simp only [List.map_cons,electionRationalCycleGet,same,ite_true]
    · have different : electionPowerSumAdamsKey period entry.fst≠electionPowerSumAdamsKey period key :=
        fun eq => same (election_power_sum_adams_ENTIRE_key_injective period positive _ _ eq)
      simp only [List.map_cons,electionRationalCycleGet,ite_eq_right different,ite_eq_right same,ih]

theorem election_rational_cycle_ENTIRE_Adams_lift_get (bound : Nat) (table : ElectionRationalCycleTable)
    (unique : electionRationalCycleUnique table) (period : Nat) (positive : 0<period) (key : List Nat) :
    electionRationalCycleGet (electionRationalCycleAdams bound table period) (electionPowerSumAdamsKey period key)=
      if key.sum*period ≤ bound then electionRationalCycleGet table key else 0 := by
  have filtered : electionRationalCycleUnique (table.filter (fun entry => decide (entry.fst.sum*period ≤ bound))) :=
    List.pairwise_map.mpr (List.Pairwise.filter _ (List.pairwise_map.mp unique))
  unfold electionRationalCycleAdams
  rw [election_rational_cycle_ENTIRE_clean_get _ _
      (election_rational_cycle_ENTIRE_Adams_map_unique _ filtered period positive),
    election_power_sum_adams_ENTIRE_key_weight,election_rational_cycle_ENTIRE_Adams_map_get _ period positive,
    election_rational_cycle_ENTIRE_filter_key_get table (fun word => word.sum*period ≤ bound) key]
  by_cases bounded : key.sum*period ≤ bound
  · simp only [ite_eq_left bounded]
  · simp only [ite_eq_right bounded]

theorem election_power_sum_adams_ENTIRE_key_ordered (period : Nat) (word : List Nat)
    (ordered : word.Pairwise (· ≤ ·)) : (electionPowerSumAdamsKey period word).Pairwise (· ≤ ·) := by
  apply List.pairwise_map.mpr
  exact ordered.imp (fun less => Nat.mul_le_mul_right period less)

theorem election_power_sum_adams_ENTIRE_sorted_quotient_inverse (period : Nat) (word : List Nat)
    (ordered : word.Pairwise (· ≤ ·)) (divides : ∀ length,length ∈ word → period ∣ length) :
    electionPowerSumAdamsKey period (standaloneUnlabeledQuotientWord period word)=word := by
  have perm := (sorted_mass_list_permutation (word.map (fun length => length/period))).map (fun length => length*period)
  have original := election_power_sum_adams_ENTIRE_key_inverse period word divides
  change (electionPowerSumAdamsKey period (standaloneUnlabeledQuotientWord period word)).Perm
    (electionPowerSumAdamsKey period (word.map (fun length => length/period))) at perm
  rw [original] at perm
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ one two => Nat.le_antisymm one two)
    (election_power_sum_adams_ENTIRE_key_ordered _ _ (sorted_mass_list_ordered _)) ordered perm

theorem election_rational_cycle_ENTIRE_Adams_keys_divisible (bound : Nat) (table : ElectionRationalCycleTable)
    (period : Nat) (key : List Nat) (member : key ∈ (electionRationalCycleAdams bound table period).map Prod.fst) :
    ∀ length,length ∈ key → period ∣ length := by
  have raw := election_rational_cycle_ENTIRE_clean_keys bound _ key member
  rw [List.map_map] at raw
  obtain ⟨entry,_,same⟩ := List.mem_map.mp raw
  change electionPowerSumAdamsKey period entry.fst=key at same
  subst key
  intro length present
  obtain ⟨original,_,equal⟩ := List.mem_map.mp present
  subst length
  exact ⟨original,Nat.mul_comm _ _⟩

/-- Actual adams default getter has exactly the divided-key preimage
or zero, for EVERY sorted monomial, with the literal original cutoff. -/
theorem election_rational_cycle_ENTIRE_Adams_FULL_get (bound : Nat) (table : ElectionRationalCycleTable)
    (unique : electionRationalCycleUnique table) (period : Nat) (positive : 0<period)
    (key : List Nat) (ordered : key.Pairwise (· ≤ ·)) :
    electionRationalCycleGet (electionRationalCycleAdams bound table period) key=
      if key.sum ≤ bound ∧ (∀ length,length ∈ key → period ∣ length) then
        electionRationalCycleGet table (standaloneUnlabeledQuotientWord period key) else 0 := by
  classical
  by_cases divides : ∀ length,length ∈ key → period ∣ length
  · have inverse := election_power_sum_adams_ENTIRE_sorted_quotient_inverse period key ordered divides
    have weight := (election_power_sum_adams_ENTIRE_key_weight period
      (standaloneUnlabeledQuotientWord period key)).symm.trans (congrArg List.sum inverse)
    have law := election_rational_cycle_ENTIRE_Adams_lift_get bound table unique period positive
      (standaloneUnlabeledQuotientWord period key)
    rw [inverse,weight] at law
    by_cases bounded : key.sum ≤ bound
    · have condition : key.sum ≤ bound ∧ (∀ length,length ∈ key → period ∣ length) := ⟨bounded,divides⟩
      rw [ite_eq_left condition]
      simpa only [ite_eq_left bounded] using law
    · have condition : ¬(key.sum ≤ bound ∧ (∀ length,length ∈ key → period ∣ length)) := fun valid => bounded valid.1
      rw [ite_eq_right condition]
      simpa only [ite_eq_right bounded] using law
  · rw [ite_eq_right (fun valid => divides valid.2)]
    apply election_rational_cycle_ENTIRE_absent_get
    intro member
    exact divides (election_rational_cycle_ENTIRE_Adams_keys_divisible bound table period key member)

theorem election_rational_cycle_ENTIRE_Adams_ordered (bound : Nat) (table : ElectionRationalCycleTable)
    (ordered : ElectionRationalCycleOrdered table) (period : Nat) :
    ElectionRationalCycleOrdered (electionRationalCycleAdams bound table period) := by
  apply election_rational_cycle_ENTIRE_clean_ordered
  intro entry member
  obtain ⟨original,present,same⟩ := List.mem_map.mp member
  subst entry
  exact election_power_sum_adams_ENTIRE_key_ordered period original.fst
    (ordered original (List.mem_filter.mp present).1)

theorem election_rational_cycle_ENTIRE_Adams_positive (bound : Nat) (table : ElectionRationalCycleTable)
    (minimum : ElectionRationalCycleMinimumDegree 1 table) (period : Nat) (positive : 0<period) :
    ElectionRationalCycleMinimumDegree 1 (electionRationalCycleAdams bound table period) := by
  intro entry member
  obtain ⟨original,present,same⟩ := List.mem_map.mp (List.mem_filter.mp member).1
  subst entry
  rw [election_power_sum_adams_ENTIRE_key_weight]
  have lower := minimum original (List.mem_filter.mp present).1
  exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) positive)

theorem election_rational_cycle_ENTIRE_scale_minimum_degree (bound minimum : Nat)
    (table : ElectionRationalCycleTable) (lower : ElectionRationalCycleMinimumDegree minimum table) (scalar : Rat) :
    ElectionRationalCycleMinimumDegree minimum (electionRationalCycleScale bound table scalar) := by
  intro entry member
  obtain ⟨original,present,same⟩ := List.mem_map.mp (List.mem_filter.mp member).1
  subst entry
  exact lower original present

theorem election_rational_cycle_ENTIRE_add_minimum_degree (bound minimum : Nat)
    (tables : List ElectionRationalCycleTable)
    (lower : ∀ table,table ∈ tables → ElectionRationalCycleMinimumDegree minimum table) :
    ElectionRationalCycleMinimumDegree minimum (electionRationalCycleAdd bound tables) := by
  intro entry member
  have cleaned := election_rational_cycle_ENTIRE_clean_keys bound _ entry.fst
    (List.mem_map.mpr ⟨entry,member,rfl⟩)
  have original := election_rational_cycle_ENTIRE_accumulate_keys (tables.flatMap id) [] entry.fst cleaned
  rcases original with original | absent
  · obtain ⟨old,present,same⟩ := List.mem_map.mp original
    obtain ⟨table,tableMember,oldMember⟩ := List.mem_flatMap.mp present
    rw [←same]
    exact lower table tableMember old oldMember
  · cases absent

theorem election_cycle_word_ENTIRE_divided_positive_bounded (bound period : Nat)
    (periodPositive : 0<period) (word : List Nat) (positive : ∀ length,length ∈ word → 0<length)
    (ordered : word.Pairwise (· ≤ ·)) (bounded : word.sum ≤ bound)
    (divides : ∀ length,length ∈ word → period ∣ length) :
    (∀ length,length ∈ standaloneUnlabeledQuotientWord period word → 0<length) ∧
      (standaloneUnlabeledQuotientWord period word).sum ≤ bound := by
  constructor
  · intro length member
    have original := (sorted_mass_list_permutation (word.map (fun length => length/period))).mem_iff.mp member
    obtain ⟨old,present,same⟩ := List.mem_map.mp original
    subst length
    exact Nat.div_pos (Nat.le_of_dvd (positive old present) (divides old present)) periodPositive
  · have inverse := election_power_sum_adams_ENTIRE_sorted_quotient_inverse period word ordered divides
    have mass := (election_power_sum_adams_ENTIRE_key_weight period
      (standaloneUnlabeledQuotientWord period word)).symm.trans (congrArg List.sum inverse)
    have lower := Nat.mul_le_mul_left (standaloneUnlabeledQuotientWord period word).sum
      (Nat.succ_le_of_lt periodPositive)
    rw [Nat.mul_one,mass] at lower
    exact Nat.le_trans lower bounded

/-- Exact literal scale(adams(T,k),1/k) getter for any complete TRUE
tree input dictionary. The complete operand model is explicit; this is
not a claim that the later rooted source iteration already produces it. -/
theorem election_rational_cycle_ENTIRE_Adams_scaled_original_tree_get (bound : Nat)
    (table : ElectionRationalCycleTable) (unique : electionRationalCycleUnique table)
    (model : ∀ word,(∀ length,length ∈ word → 0<length) → word.Pairwise (· ≤ ·) → word.sum ≤ bound →
      electionRationalCycleGet table word=electionOriginalFocusTreeWordCoefficient word)
    (period : Nat) (periodPositive : 0<period) (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·)) :
    electionRationalCycleGet
      (electionRationalCycleScale bound (electionRationalCycleAdams bound table period) (mkRat 1 period)) word=
        electionFocusAdamsSourceTerm bound period word := by
  classical
  rw [election_rational_cycle_ENTIRE_scale_get bound _ _
    (election_rational_cycle_ENTIRE_Adams_unique bound table unique period periodPositive),
    election_rational_cycle_ENTIRE_Adams_FULL_get bound table unique period periodPositive word ordered]
  unfold electionFocusAdamsSourceTerm
  by_cases bounded : word.sum ≤ bound
  · rw [ite_eq_left bounded]
    by_cases divides : ∀ length,length ∈ word → period ∣ length
    · rw [ite_eq_left ⟨bounded,divides⟩,ite_eq_left ⟨bounded,divides⟩]
      have input := election_cycle_word_ENTIRE_divided_positive_bounded bound period periodPositive word
        positive ordered bounded divides
      rw [model _ input.1 (sorted_mass_list_ordered _) input.2]
    · have excluded : ¬(word.sum ≤ bound ∧ (∀ length,length ∈ word → period ∣ length)) := fun valid => divides valid.2
      rw [ite_eq_right excluded,ite_eq_right excluded,Rat.mul_zero]
  · have excluded : ¬(word.sum ≤ bound ∧ (∀ length,length ∈ word → period ∣ length)) := fun valid => bounded valid.1
    rw [ite_eq_right bounded,ite_eq_right excluded]

/-- Source exponent loop, starting with the empty dictionary and adding
scale(adams(a,k),1/k) for k=1,...,N in that exact order. -/
def electionRationalCycleMsetExponentState (bound : Nat) (content : ElectionRationalCycleTable) :
    Nat → ElectionRationalCycleTable
  | 0 => []
  | steps+1 => electionRationalCycleAdd bound
      [electionRationalCycleMsetExponentState bound content steps,
       electionRationalCycleScale bound (electionRationalCycleAdams bound content (steps+1)) (mkRat 1 (steps+1))]

def electionRationalCycleMset (bound : Nat) (content : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleExp0 bound (electionRationalCycleMsetExponentState bound content bound)

theorem election_rational_cycle_ENTIRE_mset_exponent_literal_schedule (bound : Nat)
    (content : ElectionRationalCycleTable) (steps : Nat) :
    electionRationalCycleMsetExponentState bound content steps=
      (List.range steps).foldl (fun exponent index => electionRationalCycleAdd bound
        [exponent,electionRationalCycleScale bound (electionRationalCycleAdams bound content (index+1))
          (mkRat 1 (index+1))]) [] := by
  induction steps with
  | zero => rfl
  | succ steps ih => rw [List.range_succ,List.foldl_append,←ih];rfl

theorem election_rational_cycle_ENTIRE_mset_exponent_unique (bound : Nat)
    (content : ElectionRationalCycleTable) (steps : Nat) :
    electionRationalCycleUnique (electionRationalCycleMsetExponentState bound content steps) := by
  cases steps with
  | zero => exact List.nodup_nil
  | succ steps => exact election_rational_cycle_ENTIRE_add_unique _ _

theorem election_rational_cycle_ENTIRE_mset_exponent_ordered (bound : Nat)
    (content : ElectionRationalCycleTable) (ordered : ElectionRationalCycleOrdered content) (steps : Nat) :
    ElectionRationalCycleOrdered (electionRationalCycleMsetExponentState bound content steps) := by
  induction steps with
  | zero => intro entry absent;cases absent
  | succ steps ih =>
    apply election_rational_cycle_ENTIRE_add_ordered
    intro table member
    rcases List.mem_cons.mp member with same | later
    · subst table
      exact ih
    · have same := List.mem_singleton.mp later
      subst table
      exact election_rational_cycle_ENTIRE_scale_ordered _ _
        (election_rational_cycle_ENTIRE_Adams_ordered bound content ordered (steps+1)) _

theorem election_rational_cycle_ENTIRE_mset_exponent_positive (bound : Nat)
    (content : ElectionRationalCycleTable) (positive : ElectionRationalCycleMinimumDegree 1 content) (steps : Nat) :
    ElectionRationalCycleMinimumDegree 1 (electionRationalCycleMsetExponentState bound content steps) := by
  induction steps with
  | zero => intro entry absent;cases absent
  | succ steps ih =>
    apply election_rational_cycle_ENTIRE_add_minimum_degree
    intro table member
    rcases List.mem_cons.mp member with same | later
    · subst table
      exact ih
    · have same := List.mem_singleton.mp later
      subst table
      exact election_rational_cycle_ENTIRE_scale_minimum_degree _ _ _
        (election_rational_cycle_ENTIRE_Adams_positive bound content positive (steps+1) (Nat.zero_lt_succ steps)) _

theorem election_rational_cycle_ENTIRE_mset_exponent_original_tree_get (bound : Nat)
    (content : ElectionRationalCycleTable) (unique : electionRationalCycleUnique content)
    (model : ∀ word,(∀ length,length ∈ word → 0<length) → word.Pairwise (· ≤ ·) → word.sum ≤ bound →
      electionRationalCycleGet content word=electionOriginalFocusTreeWordCoefficient word)
    (steps : Nat) (word : List Nat) (positive : ∀ length,length ∈ word → 0<length)
    (ordered : word.Pairwise (· ≤ ·)) :
    electionRationalCycleGet (electionRationalCycleMsetExponentState bound content steps) word=
      if word.sum ≤ bound then RatPrefixSum steps (fun index => electionFocusAdamsSourceTerm bound (index+1) word) else 0 := by
  induction steps with
  | zero => simp [electionRationalCycleMsetExponentState,electionRationalCycleGet,RatPrefixSum]
  | succ steps ih =>
    have allUnique : ∀ table,table ∈
        [electionRationalCycleMsetExponentState bound content steps,
          electionRationalCycleScale bound (electionRationalCycleAdams bound content (steps+1)) (mkRat 1 (steps+1))] →
        electionRationalCycleUnique table := by
      intro table member
      rcases List.mem_cons.mp member with same | later
      · subst table
        exact election_rational_cycle_ENTIRE_mset_exponent_unique _ _ _
      · have same := List.mem_singleton.mp later
        subst table
        exact election_rational_cycle_ENTIRE_scale_unique _ _ _
          (election_rational_cycle_ENTIRE_Adams_unique bound content unique (steps+1) (Nat.zero_lt_succ steps))
    rw [electionRationalCycleMsetExponentState,election_rational_cycle_ENTIRE_add_get bound _ allUnique]
    by_cases bounded : word.sum ≤ bound
    · rw [ite_eq_left bounded,ite_eq_left bounded]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
      rw [ih,ite_eq_left bounded,
        election_rational_cycle_ENTIRE_Adams_scaled_original_tree_get bound content unique model (steps+1)
          (Nat.zero_lt_succ steps) word positive ordered,rat_prefix_sum_succ]
    · rw [ite_eq_right bounded,ite_eq_right bounded]

/-- Whole native mset operator returns the TRUE original forest
coefficient for any complete TRUE tree operand. All actual Adams loop,
support, sparse getter/cutoff and exp0/graph-count joins are discharged;
the operand model is the remaining separate producer contract. -/
theorem election_original_focus_forest_ENTIRE_literal_MSET_from_TRUE_tree_operand (bound : Nat)
    (content : ElectionRationalCycleTable) (ordered : ElectionRationalCycleOrdered content)
    (unique : electionRationalCycleUnique content) (positive : ElectionRationalCycleMinimumDegree 1 content)
    (model : ∀ word,(∀ length,length ∈ word → 0<length) → word.Pairwise (· ≤ ·) → word.sum ≤ bound →
      electionRationalCycleGet content word=electionOriginalFocusTreeWordCoefficient word) :
    ∀ profile,numericCycleProfileWeight profile ≤ bound →
      electionRationalCycleGet (electionRationalCycleMset bound content) (unrestrictedCycleProfileWord profile)=
        electionOriginalFocusForestCycleCoefficient profile := by
  apply election_original_focus_forest_ENTIRE_actual_exp0_from_Adams_dictionary bound
    (electionRationalCycleMsetExponentState bound content bound)
    (election_rational_cycle_ENTIRE_mset_exponent_ordered bound content ordered bound)
    (election_rational_cycle_ENTIRE_mset_exponent_unique bound content bound)
    (election_rational_cycle_ENTIRE_mset_exponent_positive bound content positive bound)
  intro profile bounded
  rw [election_rational_cycle_ENTIRE_mset_exponent_original_tree_get bound content unique model bound
      (unrestrictedCycleProfileWord profile) (unrestricted_profile_word_positive profile) (ggf_profile_word_ordered profile),
    ite_eq_left (show (unrestrictedCycleProfileWord profile).sum ≤ bound by rw [unrestricted_profile_word_weight];exact bounded)]
  exact election_literal_focus_adams_content_ENTIRE_all_bounds bound profile bounded

/-- Independent complete finite TRUE tree coefficient operand. This
specification is distinct from the rooted source's iterative T producer. -/
noncomputable def electionOriginalFocusTreeSpecificationDictionary (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound ((electionRationalCycleCompleteKeys bound).map
    (fun word => (word,electionOriginalFocusTreeWordCoefficient word)))

theorem election_original_focus_tree_ENTIRE_specification_raw_unique (bound : Nat) :
    electionRationalCycleUnique ((electionRationalCycleCompleteKeys bound).map
      (fun word => (word,electionOriginalFocusTreeWordCoefficient word))) := by
  unfold electionRationalCycleUnique
  rw [List.map_map]
  change ((electionRationalCycleCompleteKeys bound).map id).Nodup
  rw [List.map_id]
  exact election_rational_cycle_ENTIRE_complete_keys_unique bound

theorem election_original_focus_tree_ENTIRE_specification_unique (bound : Nat) :
    electionRationalCycleUnique (electionOriginalFocusTreeSpecificationDictionary bound) :=
  election_rational_cycle_ENTIRE_clean_unique _ _
    (election_original_focus_tree_ENTIRE_specification_raw_unique bound)

theorem election_original_focus_tree_ENTIRE_specification_ordered (bound : Nat) :
    ElectionRationalCycleOrdered (electionOriginalFocusTreeSpecificationDictionary bound) := by
  apply election_rational_cycle_ENTIRE_clean_ordered
  intro entry member
  obtain ⟨word,present,same⟩ := List.mem_map.mp member
  subst entry
  exact ((election_rational_cycle_ENTIRE_complete_keys_support bound word).mp present).2.2

theorem election_original_focus_tree_ENTIRE_specification_positive (bound : Nat) :
    ElectionRationalCycleMinimumDegree 1 (electionOriginalFocusTreeSpecificationDictionary bound) := by
  intro entry member
  have keep := List.mem_filter.mp member
  obtain ⟨word,present,same⟩ := List.mem_map.mp keep.1
  subst entry
  have valid := (election_rational_cycle_ENTIRE_complete_keys_support bound word).mp present
  have nonzero : electionOriginalFocusTreeWordCoefficient word≠0 := (of_decide_eq_true keep.2).1
  have mass : word.sum≠0 := by
    intro zero
    have empty := election_cycle_word_ENTIRE_positive_zero_mass_empty word valid.2.1 zero
    subst word
    exact nonzero election_original_focus_tree_ENTIRE_empty_word_coefficient
  exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero mass)

theorem election_original_focus_tree_ENTIRE_specification_FULL_word_get (bound : Nat)
    (word : List Nat) (positive : ∀ length,length ∈ word → 0<length)
    (ordered : word.Pairwise (· ≤ ·)) (bounded : word.sum ≤ bound) :
    electionRationalCycleGet (electionOriginalFocusTreeSpecificationDictionary bound) word=
      electionOriginalFocusTreeWordCoefficient word := by
  have member := (election_rational_cycle_ENTIRE_complete_keys_support bound word).mpr ⟨bounded,positive,ordered⟩
  unfold electionOriginalFocusTreeSpecificationDictionary
  rw [election_rational_cycle_ENTIRE_clean_get _ _ (election_original_focus_tree_ENTIRE_specification_raw_unique bound),
    ite_eq_left bounded,election_rational_cycle_ENTIRE_complete_values_get _ _ _ member]

/-- Unconditional ALL-ORDER original F=MSET(T) coefficient identity
through the ACTUAL literal adams/mset/exp0 operators. The TRUE tree
operand, its complete finite coefficient domain and positive support
are independently defined/proved, and every original forest coefficient
is recovered with the SAME arbitrary global cutoff. This does not
identify the later rooted T fixed-point iteration or certify that PROGRAM. -/
theorem election_original_focus_forest_ENTIRE_literal_MSET_COMPLETE_original_TREE (bound : Nat)
    (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile ≤ bound) :
    electionRationalCycleGet
        (electionRationalCycleMset bound (electionOriginalFocusTreeSpecificationDictionary bound))
        (unrestrictedCycleProfileWord profile)=electionOriginalFocusForestCycleCoefficient profile := by
  exact election_original_focus_forest_ENTIRE_literal_MSET_from_TRUE_tree_operand bound
    (electionOriginalFocusTreeSpecificationDictionary bound)
    (election_original_focus_tree_ENTIRE_specification_ordered bound)
    (election_original_focus_tree_ENTIRE_specification_unique bound)
    (election_original_focus_tree_ENTIRE_specification_positive bound)
    (election_original_focus_tree_ENTIRE_specification_FULL_word_get bound) profile bounded

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}
open Classical

theorem election_cone_assembly_ENTIRE_equal_parent_focus {h p q : V} (cone : RootedConeData V h)
    (same : p=q) (first : SiblingVertex cone.fst p) (second : SiblingVertex cone.fst q)
    (vertices : first.val=second.val) :
    Option.map Subtype.val ((cone.snd.assemblies p).val.fst.val first)=
      Option.map Subtype.val ((cone.snd.assemblies q).val.fst.val second) := by
  cases same
  have equal : first=second := Subtype.ext vertices
  rw [equal]

theorem election_cone_assembly_ENTIRE_equal_parent_direct {h p q : V} (cone : RootedConeData V h)
    (same : p=q) (first : SiblingVertex cone.fst p) (second : SiblingVertex cone.fst q)
    (vertices : first.val=second.val) :
    (cone.snd.assemblies p).val.snd.val first=(cone.snd.assemblies q).val.snd.val second := by
  cases same
  have equal : first=second := Subtype.ext vertices
  rw [equal]

theorem election_option_ENTIRE_projected_transport {A : Type u} {B : Type w}
    (first : A → B) (left : B → W) (project : A → V) (forward : V → W)
    (commutes : ∀ a,left (first a)=forward (project a)) (value : Option A) :
    Option.map left (Option.map first value)=Option.map forward (Option.map project value) := by
  cases value with
  | none => rfl
  | some a => exact congrArg some (commutes a)

/-- Independent transport of actual cone data: parent tree, every
sibling focus/direct assembly and every escape bit, including the root. -/
def electionRootedConeTransportAt {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (cone : RootedConeData V h) : RootedConeData W j := by
  cases roots
  exact ⟨transportParentTree labels cone.fst,transportConeLocals labels cone.snd⟩

theorem election_rooted_cone_ENTIRE_transport_parent {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (cone : RootedConeData V h) (v : V) :
    (electionRootedConeTransportAt labels roots cone).fst.parent (labels.forward v)=
      labels.forward (cone.fst.parent v) := by
  cases roots
  change labels.forward (cone.fst.parent (labels.backward (labels.forward v)))=_
  rw [labels.left_inverse]

theorem election_rooted_cone_ENTIRE_transport_escape {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (cone : RootedConeData V h) (v : V) :
    (electionRootedConeTransportAt labels roots cone).snd.escape (labels.forward v)=cone.snd.escape v := by
  cases roots
  change cone.snd.escape (labels.backward (labels.forward v))=_
  rw [labels.left_inverse]

theorem election_rooted_cone_ENTIRE_strip_grammar_natural {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (cone : RootedConeData V h) :
    assembleTreeGrammar (coneStripRoot (electionRootedConeTransportAt labels roots cone).snd)=
      transportFlatGrammarAt labels roots (assembleTreeGrammar (coneStripRoot cone.snd)) := by
  cases roots
  apply flat_grammar_data_ext
  · rfl
  · funext v
    change assembledFocus (coneStripRoot (transportConeLocals labels cone.snd)) v=
      relabeledGrammarFocus labels (assembledFocus (coneStripRoot cone.snd)) v
    by_cases root : v=labels.forward h
    · subst v
      simp only [assembledFocus,dite_true,relabeledGrammarFocus,labels.left_inverse,Option.map_none]
    · have oldRoot : labels.backward v≠h := (label_iso_nonroot labels v).mp root
      simp only [assembledFocus,dite_eq_right root,relabeledGrammarFocus,dite_eq_right oldRoot,
        coneStripRoot,transportConeLocals,transportParentTree,relabeledParent,
        transportFocusAssembly,transportForest,transportedFocus,relabeledChildLabels]
      refine (election_option_ENTIRE_projected_transport _ Subtype.val Subtype.val labels.forward (fun _ => rfl) _).trans ?_
      apply congrArg (Option.map labels.forward)
      exact election_cone_assembly_ENTIRE_equal_parent_focus cone (labels.left_inverse _) _ _ rfl
  · funext v
    change assembledDirect (coneStripRoot (transportConeLocals labels cone.snd)) v=
      assembledDirect (coneStripRoot cone.snd) (labels.backward v)
    by_cases root : v=labels.forward h
    · subst v
      simp only [assembledDirect,dite_true,labels.left_inverse]
    · have oldRoot : labels.backward v≠h := (label_iso_nonroot labels v).mp root
      simp only [assembledDirect,dite_eq_right root,dite_eq_right oldRoot,
        coneStripRoot,transportConeLocals,transportParentTree,relabeledParent,
        transportFocusAssembly,transportForestDirect,relabeledChildLabels]
      exact election_cone_assembly_ENTIRE_equal_parent_direct cone (labels.left_inverse _) _ _ rfl
  · funext v
    change (v≠labels.forward h ∧ cone.snd.escape (labels.backward v))=
      (labels.backward v≠h ∧ cone.snd.escape (labels.backward v))
    exact propext (and_congr (label_iso_nonroot labels v) Iff.rfl)

theorem election_rooted_cone_ENTIRE_root_bit_natural {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (cone : RootedConeData V h) :
    (coneRootBit (electionRootedConeTransportAt labels roots cone).snd).val=(coneRootBit cone.snd).val := by
  cases roots
  change decide (cone.snd.escape (labels.backward (labels.forward h)))=decide (cone.snd.escape h)
  rw [labels.left_inverse]

/-- BOTH complete cone/flat-grammar+root-bit maps on a nontrivial
physical carrier, before any fixedness or counting assumptions. -/
noncomputable def electionRootedConeGrammarBitLabels (vertices : FiniteListing V) (h : V)
    (nontrivial : ∃ v,v≠h) : LabelIso (RootedConeData V h) (FlatGrammarData V h × Bool) where
  forward cone := (assembleTreeGrammar (coneStripRoot cone.snd),(coneRootBit cone.snd).val)
  backward data := ⟨data.fst.tree,coneRestoreRoot (extractTreeLocals vertices data.fst)
    (freeConeRootBit data.fst.tree nontrivial data.snd)⟩
  left_inverse cone := by
    obtain ⟨tree,locals⟩ := cone
    change Sigma.mk tree (coneRestoreRoot
      (extractTreeLocals vertices (assembleTreeGrammar (coneStripRoot locals)))
      (freeConeRootBit tree nontrivial (coneRootBit locals).val))=Sigma.mk tree locals
    rw [extract_assemble_tree_locals,free_cone_bit_projection,cone_restore_strip]
  right_inverse data := by
    apply Prod.ext
    · change assembleTreeGrammar (coneStripRoot (coneRestoreRoot (extractTreeLocals vertices data.fst)
        (freeConeRootBit data.fst.tree nontrivial data.snd)))=data.fst
      rw [cone_strip_restore,assemble_extract_tree_locals]
    · change (coneRootBit (coneRestoreRoot (extractTreeLocals vertices data.fst)
        (freeConeRootBit data.fst.tree nontrivial data.snd))).val=data.snd
      rw [cone_bit_restore]
      rfl

theorem election_rooted_cone_ENTIRE_strip_bit_injective (vertices : FiniteListing V) {h : V}
    (first second : RootedConeData V h)
    (grammar : assembleTreeGrammar (coneStripRoot first.snd)=assembleTreeGrammar (coneStripRoot second.snd))
    (bit : (coneRootBit first.snd).val=(coneRootBit second.snd).val) : first=second := by
  obtain ⟨firstTree,firstLocals⟩ := first
  obtain ⟨secondTree,secondLocals⟩ := second
  have treeSame : firstTree=secondTree := congrArg FlatGrammarData.tree grammar
  cases treeSame
  have common := congrArg (fun data : FlatGrammarData V h =>
    (Sigma.mk data.tree (extractTreeLocals vertices data) : Sigma (fun tree : RootedParentTree V h => TreeLocalData tree))) grammar
  change Sigma.mk firstTree (extractTreeLocals vertices (assembleTreeGrammar (coneStripRoot firstLocals)))=
    Sigma.mk firstTree (extractTreeLocals vertices (assembleTreeGrammar (coneStripRoot secondLocals))) at common
  rw [extract_assemble_tree_locals,extract_assemble_tree_locals] at common
  have locals : coneStripRoot firstLocals=coneStripRoot secondLocals := eq_of_heq (Sigma.mk.inj common).2
  have bits : coneRootBit firstLocals=coneRootBit secondLocals := Subtype.ext bit
  have restored := congr (congrArg coneRestoreRoot locals) bits
  rw [cone_restore_strip,cone_restore_strip] at restored
  exact congrArg (Sigma.mk firstTree) restored

/-- Independent whole-cone transport has BOTH inverse identities,
including all local assemblies and the actual root escape bit. -/
theorem election_rooted_cone_ENTIRE_transport_roundtrip {h : V} {j : W}
    (source : FiniteListing V) (labels : LabelIso V W) (roots : labels.forward h=j) (cone : RootedConeData V h) :
    electionRootedConeTransportAt labels.symm (label_iso_backward_root labels roots)
      (electionRootedConeTransportAt labels roots cone)=cone := by
  apply election_rooted_cone_ENTIRE_strip_bit_injective source
  · exact (election_rooted_cone_ENTIRE_strip_grammar_natural labels.symm (label_iso_backward_root labels roots)
      (electionRootedConeTransportAt labels roots cone)).trans
      ((congrArg (transportFlatGrammarAt labels.symm (label_iso_backward_root labels roots))
        (election_rooted_cone_ENTIRE_strip_grammar_natural labels roots cone)).trans
        (transported_grammar_roundtrip labels roots (assembleTreeGrammar (coneStripRoot cone.snd))))
  · exact (election_rooted_cone_ENTIRE_root_bit_natural labels.symm (label_iso_backward_root labels roots)
      (electionRootedConeTransportAt labels roots cone)).trans
      (election_rooted_cone_ENTIRE_root_bit_natural labels roots cone)

noncomputable def electionRootedConeTransportLabels {h : V} {j : W}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W) (roots : labels.forward h=j) :
    LabelIso (RootedConeData V h) (RootedConeData W j) where
  forward := electionRootedConeTransportAt labels roots
  backward := electionRootedConeTransportAt labels.symm (label_iso_backward_root labels roots)
  left_inverse := election_rooted_cone_ENTIRE_transport_roundtrip source labels roots
  right_inverse cone := by
    have recovered := election_rooted_cone_ENTIRE_transport_roundtrip target labels.symm
      (label_iso_backward_root labels roots) cone
    exact recovered

/-- BOTH maps between the complete independent cone and the original
valid flat graph with its independent free root bit. All flat graph
validity and decoder conditions come from the protected original bijection. -/
noncomputable def electionRootedConeFlatBitLabels (vertices : FiniteListing V) (h : V)
    (nontrivial : ∃ v,v≠h) : LabelIso (RootedConeData V h) (ValidFlatGraph V h × Bool) :=
  (electionRootedConeGrammarBitLabels vertices h nontrivial).trans {
    forward data := ((electionOriginalFlatGraphGrammarLabels vertices h).backward data.fst,data.snd)
    backward data := ((electionOriginalFlatGraphGrammarLabels vertices h).forward data.fst,data.snd)
    left_inverse data := Prod.ext ((electionOriginalFlatGraphGrammarLabels vertices h).right_inverse data.fst) rfl
    right_inverse data := Prod.ext ((electionOriginalFlatGraphGrammarLabels vertices h).left_inverse data.fst) rfl }

theorem election_rooted_cone_ENTIRE_flat_bit_natural {W : Type u} {h : V} {j : W}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W) (roots : labels.forward h=j)
    (firstNontrivial : ∃ v,v≠h) (secondNontrivial : ∃ v,v≠j) (cone : RootedConeData V h) :
    (electionRootedConeFlatBitLabels target j secondNontrivial).forward
        (electionRootedConeTransportAt labels roots cone)=
      (transportFlatGraphAt labels target roots
        ((electionRootedConeFlatBitLabels source h firstNontrivial).forward cone).fst,
        ((electionRootedConeFlatBitLabels source h firstNontrivial).forward cone).snd) := by
  apply Prod.ext
  · apply Subtype.ext
    change compileFlatGrammar
        (assembleTreeGrammar (coneStripRoot (electionRootedConeTransportAt labels roots cone).snd))
        target.elements target.complete=
      transportedRelation labels
        (compileFlatGrammar (assembleTreeGrammar (coneStripRoot cone.snd)) source.elements source.complete)
    rw [election_rooted_cone_ENTIRE_strip_grammar_natural]
    exact election_flat_grammar_ENTIRE_compile_relation_natural labels source target roots _
  · exact election_rooted_cone_ENTIRE_root_bit_natural labels roots cone

theorem election_rooted_cone_ENTIRE_fixed_iff_flat_invariant (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h)
    (nontrivial : ∃ v,v≠h) (cone : RootedConeData V h) :
    electionRootedConeTransportAt permutation fixed cone=cone ↔
      PermutationInvariant permutation ((electionRootedConeFlatBitLabels vertices h nontrivial).forward cone).fst.val := by
  have natural := election_rooted_cone_ENTIRE_flat_bit_natural vertices vertices permutation fixed nontrivial nontrivial cone
  constructor
  · intro same
    rw [same] at natural
    have graphSame := congrArg Prod.fst natural
    have relationSame := congrArg Subtype.val graphSame
    apply (election_relation_ENTIRE_invariant_iff_transport_fixed permutation _).mpr
    exact relationSame.symm
  · intro invariant
    apply label_iso_injective (electionRootedConeFlatBitLabels vertices h nontrivial)
    refine natural.trans ?_
    apply Prod.ext
    · apply Subtype.ext
      exact (election_relation_ENTIRE_invariant_iff_transport_fixed permutation _).mp invariant
    · rfl

abbrev ElectionFixedRootedCone {h : V} (permutation : LabelIso V V) (fixed : permutation.forward h=h) :=
  {cone : RootedConeData V h // electionRootedConeTransportAt permutation fixed cone=cone}

noncomputable def electionFixedRootedConeListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) :
    FiniteListing (ElectionFixedRootedCone permutation fixed) :=
  subtypeListing (rootedConeDataListing vertices h) _

noncomputable def electionRootedConeFixedFlatBitLabels (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) (nontrivial : ∃ v,v≠h) :
    LabelIso (ElectionFixedRootedCone permutation fixed)
      ({graph : ValidFlatGraph V h // PermutationInvariant permutation graph.val} × Bool) :=
  (restrictedLabelIso (electionRootedConeFlatBitLabels vertices h nontrivial)
    (fun cone => electionRootedConeTransportAt permutation fixed cone=cone)
    (fun data : ValidFlatGraph V h × Bool => PermutationInvariant permutation data.fst.val)
    (election_rooted_cone_ENTIRE_fixed_iff_flat_invariant vertices permutation h fixed nontrivial)).trans {
      forward data := (⟨data.val.fst,data.property⟩,data.val.snd)
      backward data := ⟨(data.fst.val,data.snd),data.fst.property⟩
      left_inverse _data := rfl
      right_inverse _data := rfl }

/-- ENTIRE fixed original cone population equals twice the ENTIRE
fixed original flat-graph population on every nontrivial physical
carrier and arbitrary root-fixing permutation, by BOTH natural maps. -/
theorem election_rooted_cone_ENTIRE_original_fixed_count_double_flat (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) (nontrivial : ∃ v,v≠h) :
    finiteCardinality ⟨electionFixedRootedConeListing vertices permutation h fixed⟩=
      2*finiteCardinality ⟨subtypeListing (validFlatGraphListing vertices h)
        (fun graph => PermutationInvariant permutation graph.val)⟩ := by
  let graphs := subtypeListing (validFlatGraphListing vertices h) (fun graph => PermutationInvariant permutation graph.val)
  let labels := electionRootedConeFixedFlatBitLabels vertices permutation h fixed nontrivial
  have mapped := cardinality_bijection ⟨electionFixedRootedConeListing vertices permutation h fixed⟩
    ⟨productListing graphs boolListing⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have product := cardinality_product ⟨graphs⟩ ⟨boolListing⟩ ⟨productListing graphs boolListing⟩
  have bitCount : finiteCardinality ⟨boolListing⟩=2 := cardinality_from_listing ⟨boolListing⟩ boolListing
  exact mapped.trans (product.trans ((congrArg (finiteCardinality ⟨graphs⟩*·) bitCount).trans (Nat.mul_comm _ _)))

theorem election_rooted_cone_ENTIRE_singleton_fixed {h : V} (singleton : ∀ v,v=h)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (cone : RootedConeData V h) :
    electionRootedConeTransportAt permutation fixed cone=cone :=
  (rooted_cone_singleton_unique singleton _).trans (rooted_cone_singleton_unique singleton cone).symm

/-- The singleton has ONE actual cone and its root escape is forced.
It contributes no free bit, under EVERY physical root-fixing action. -/
theorem election_rooted_cone_ENTIRE_original_singleton_fixed_count (vertices : FiniteListing V)
    (h : V) (singleton : ∀ v,v=h) (permutation : LabelIso V V) (fixed : permutation.forward h=h) :
    finiteCardinality ⟨electionFixedRootedConeListing vertices permutation h fixed⟩=1 := by
  let chosen : ElectionFixedRootedCone permutation fixed :=
    ⟨singletonRootedCone h singleton,election_rooted_cone_ENTIRE_singleton_fixed singleton permutation fixed _⟩
  let labels : LabelIso (ElectionFixedRootedCone permutation fixed) Unit := {
    forward := fun _ => ()
    backward := fun _ => chosen
    left_inverse := fun cone => Subtype.ext (rooted_cone_singleton_unique singleton cone.val).symm
    right_inverse := fun point => by cases point;rfl }
  have mapped := cardinality_bijection ⟨electionFixedRootedConeListing vertices permutation h fixed⟩
    ⟨unitListing⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact mapped.trans (cardinality_from_listing ⟨unitListing⟩ unitListing)

/-- The manuscript F operand is the ORIGINAL flat graph on the full
physical nonroot carrier plus its protected header. It is distinct
from the earlier slot-only focus-forest coefficient. -/
noncomputable def electionRootedFlatFixedNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) : Nat :=
  finiteCardinality ⟨subtypeListing (validFlatGraphListing (optionListing vertices) none)
    (fun graph => PermutationInvariant (protectedOptionLabels permutation) graph.val)⟩

noncomputable def electionRootedConeFixedNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) : Nat :=
  finiteCardinality ⟨electionFixedRootedConeListing (optionListing vertices) (protectedOptionLabels permutation) none rfl⟩

theorem election_rooted_cone_ENTIRE_original_flat_number (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    electionRootedConeFixedNumber vertices permutation=
      if vertices.elements.length=0 then 1 else 2*electionRootedFlatFixedNumber vertices permutation := by
  by_cases zero : vertices.elements.length=0
  · rw [ite_eq_left zero]
    have empty : ∀ v : V,False := by
      intro v
      have member := vertices.complete v
      rw [List.length_eq_zero_iff.mp zero] at member
      cases member
    have singleton : ∀ v : Option V,v=none := by
      intro v
      cases v with
      | none => rfl
      | some v => exact False.elim (empty v)
    exact election_rooted_cone_ENTIRE_original_singleton_fixed_count (optionListing vertices) none singleton
      (protectedOptionLabels permutation) rfl
  · rw [ite_eq_right zero]
    cases same : vertices.elements with
    | nil => exact False.elim (zero (congrArg List.length same))
    | cons v rest =>
      exact election_rooted_cone_ENTIRE_original_fixed_count_double_flat (optionListing vertices)
        (protectedOptionLabels permutation) none rfl ⟨some v,by intro impossible;cases impossible⟩

theorem election_flat_ENTIRE_original_singleton_fixed_count (vertices : FiniteListing V)
    (h : V) (singleton : ∀ v,v=h) (permutation : LabelIso V V) (fixed : permutation.forward h=h) :
    finiteCardinality ⟨subtypeListing (validFlatGraphListing vertices h)
      (fun graph => PermutationInvariant permutation graph.val)⟩=1 := by
  have invariant : ∀ graph : ValidFlatGraph V h,PermutationInvariant permutation graph.val := by
    intro graph
    apply (election_relation_ENTIRE_invariant_iff_transport_fixed permutation graph.val).mpr
    exact congrArg Subtype.val (flat_graph_singleton_unique singleton
      (transportFlatGraphAt permutation vertices fixed graph) graph)
  let chosen : {graph : ValidFlatGraph V h // PermutationInvariant permutation graph.val} :=
    ⟨starFlatGraph vertices h,invariant _⟩
  apply finite_listing_unique_cardinality
    (subtypeListing (validFlatGraphListing vertices h) (fun graph => PermutationInvariant permutation graph.val)) chosen
  intro graph
  exact Subtype.ext (flat_graph_singleton_unique singleton graph.val chosen.val)

noncomputable def electionOriginalFlatCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionRootedFlatFixedNumber (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) : Int) (numericCycleCentralizerFactor profile)

noncomputable def electionOriginalConeRootCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionRootedConeFixedNumber (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) : Int) (numericCycleCentralizerFactor profile)

theorem election_original_flat_ENTIRE_zero_weight_coefficient (profile : NumericCycleProfile)
    (zero : numericCycleProfileWeight profile=0) : electionOriginalFlatCycleCoefficient profile=1 := by
  have empty := numeric_cycle_profile_zero_weight_empty profile zero
  have singleton : ∀ v : Option (NumericCycleProfileVertex profile),v=none := by
    intro v
    cases v with
    | none => rfl
    | some v => exact False.elim (empty v)
  have count := election_flat_ENTIRE_original_singleton_fixed_count
    (optionListing (numericCycleProfileVertexListing profile)) none singleton
    (protectedOptionLabels (numericCycleProfilePermutation profile)) rfl
  have centralizer : numericCycleCentralizerFactor profile=1 :=
    (numeric_centralizer_factor_profile_invariant profile emptyNumericCycleProfile
      ((numeric_cycle_profile_weight_zero_inventory profile).mp zero)).trans rfl
  unfold electionOriginalFlatCycleCoefficient electionRootedFlatFixedNumber
  rw [count,centralizer]
  rfl

/-- Whole actual cone-root/flat coefficient relation on the SAME
physical permutation, with the singleton correction forced by the
original escape rule. This is the G/X part before the separate
pointed-cone substitution/product join. It uses FULL flat graphs,
never a focus forest on unexpanded cone slots. -/
theorem election_original_cone_root_ENTIRE_normalized_flat_shift (profile : NumericCycleProfile) :
    electionOriginalConeRootCycleCoefficient profile=
      2*electionOriginalFlatCycleCoefficient profile-
        (if numericCycleProfileWeight profile=0 then 1 else 0) := by
  have count := election_rooted_cone_ENTIRE_original_flat_number (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile)
  rw [numeric_cycle_profile_vertex_weight] at count
  by_cases zero : numericCycleProfileWeight profile=0
  · rw [ite_eq_left zero] at count
    rw [election_original_flat_ENTIRE_zero_weight_coefficient profile zero,ite_eq_left zero]
    have centralizer : numericCycleCentralizerFactor profile=1 :=
      (numeric_centralizer_factor_profile_invariant profile emptyNumericCycleProfile
        ((numeric_cycle_profile_weight_zero_inventory profile).mp zero)).trans rfl
    unfold electionOriginalConeRootCycleCoefficient
    rw [count,centralizer]
    change (1 : Rat)=(2 : Rat)*1-1
    have twoAdd : (2 : Rat)=1+1 := by
      have cast := Rat.natCast_add 1 1
      change ((2 : Nat) : Rat)=((1 : Nat) : Rat)+((1 : Nat) : Rat) at cast
      simpa only [Rat.natCast_ofNat] using cast
    rw [Rat.mul_one,twoAdd,Rat.add_sub_cancel]
  · rw [ite_eq_right zero] at count
    rw [ite_eq_right zero,Rat.sub_eq_add_neg]
    have negZero : -(0 : Rat)=0 := rfl
    rw [negZero,Rat.add_zero]
    unfold electionOriginalConeRootCycleCoefficient electionOriginalFlatCycleCoefficient
    rw [count,Int.natCast_mul]
    have two : (2 : Rat)=mkRat 2 1 := rfl
    rw [two,Rat.mkRat_mul_mkRat,Nat.one_mul]
    rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal

universe u
variable {V W : Type u}
open Classical

theorem election_decorated_cone_ENTIRE_equal_index_focus {h : V} (data : DecoratedPartition V h)
    {c d : PartitionRoot data.partition} (same : c=d)
    (p : PartitionFiber data.partition c) (q : PartitionFiber data.partition d) (parents : p.val=q.val)
    (first : SiblingVertex (data.trees c) p) (second : SiblingVertex (data.trees d) q)
    (vertices : first.val.val=second.val.val) :
    Option.map (fun child => child.val.val) (((data.cones c).assemblies p).val.fst.val first)=
      Option.map (fun child => child.val.val) (((data.cones d).assemblies q).val.fst.val second) := by
  cases same
  have sameParent : p=q := Subtype.ext parents
  cases sameParent
  have sameChild : first=second := Subtype.ext (Subtype.ext vertices)
  rw [sameChild]

theorem election_decorated_cone_ENTIRE_equal_index_direct {h : V} (data : DecoratedPartition V h)
    {c d : PartitionRoot data.partition} (same : c=d)
    (p : PartitionFiber data.partition c) (q : PartitionFiber data.partition d) (parents : p.val=q.val)
    (first : SiblingVertex (data.trees c) p) (second : SiblingVertex (data.trees d) q)
    (vertices : first.val.val=second.val.val) :
    ((data.cones c).assemblies p).val.snd.val first=((data.cones d).assemblies q).val.snd.val second := by
  cases same
  have sameParent : p=q := Subtype.ext parents
  cases sameParent
  have sameChild : first=second := Subtype.ext (Subtype.ext vertices)
  rw [sameChild]

theorem election_decorated_cone_ENTIRE_equal_index_escape {h : V} (data : DecoratedPartition V h)
    {c d : PartitionRoot data.partition} (same : c=d)
    (first : PartitionFiber data.partition c) (second : PartitionFiber data.partition d)
    (vertices : first.val=second.val) :
    (data.cones c).escape first=(data.cones d).escape second := by
  cases same
  have equal : first=second := Subtype.ext vertices
  rw [equal]

/-- Literal physical top focus/direct fields of the ORIGINAL cone
graft, at each actual pointed cone root. -/
theorem election_decorated_graft_ENTIRE_top_focus {h : V} (data : DecoratedPartition V h)
    (c : PartitionRoot data.partition) :
    (graftDecoratedGrammar data).focus c.val=Option.map Subtype.val (data.top.val.fst.val c) := by
  have child := (graft_root_child_iff data.partition data.trees).mpr c.property
  change assembledFocus (graftDecoratedLocals data) c.val=_
  rw [assembled_focus_child _ child]
  change Option.map Subtype.val ((graftedCell data h).val.fst.val ⟨c.val,child⟩)=_
  unfold graftedCell
  rw [dite_eq_left rfl]
  change Option.map Subtype.val (Option.map (graftRootChildLabels data.partition data.trees).forward
    (data.top.val.fst.val c))=_
  exact option_map_project (graftRootChildLabels data.partition data.trees).forward Subtype.val Subtype.val (fun _ => rfl) _

theorem election_decorated_graft_ENTIRE_top_direct {h : V} (data : DecoratedPartition V h)
    (c : PartitionRoot data.partition) :
    (graftDecoratedGrammar data).direct c.val=data.top.val.snd.val c := by
  have child := (graft_root_child_iff data.partition data.trees).mpr c.property
  change assembledDirect (graftDecoratedLocals data) c.val=_
  rw [assembled_direct_child _ child]
  change (graftedCell data h).val.snd.val ⟨c.val,child⟩=_
  unfold graftedCell
  rw [dite_eq_left rfl]
  rfl

theorem election_decorated_graft_ENTIRE_internal_cell_focus {h : V} (data : DecoratedPartition V h)
    (c : PartitionRoot data.partition) (p : PartitionFiber data.partition c)
    (first : SiblingVertex (graftPartitionTree data.partition data.trees) p.val)
    (second : SiblingVertex (data.trees c) p) (vertices : first.val=second.val.val) :
    Option.map Subtype.val ((graftedCell data p.val).val.fst.val first)=
      Option.map (fun child => child.val.val) (((data.cones c).assemblies p).val.fst.val second) := by
  have nonroot := partition_fiber_ne_root data.partition c p
  unfold graftedCell
  rw [dite_eq_right nonroot]
  change Option.map Subtype.val (Option.map
    (graftInternalChildLabels data.partition data.trees (partitionBlock data.partition p.val nonroot) ⟨p.val,rfl⟩).forward
    (((data.cones (partitionBlock data.partition p.val nonroot)).assemblies ⟨p.val,rfl⟩).val.fst.val
      ((graftInternalChildLabels data.partition data.trees (partitionBlock data.partition p.val nonroot) ⟨p.val,rfl⟩).backward first)))=_
  refine (option_map_project
    (graftInternalChildLabels data.partition data.trees (partitionBlock data.partition p.val nonroot) ⟨p.val,rfl⟩).forward
    Subtype.val (fun child : SiblingVertex (data.trees (partitionBlock data.partition p.val nonroot)) ⟨p.val,rfl⟩ => child.val.val)
    (fun _ => rfl) _).trans ?_
  exact election_decorated_cone_ENTIRE_equal_index_focus data (partition_block_fiber data.partition c p)
    _ p rfl _ second vertices

theorem election_decorated_graft_ENTIRE_internal_cell_direct {h : V} (data : DecoratedPartition V h)
    (c : PartitionRoot data.partition) (p : PartitionFiber data.partition c)
    (first : SiblingVertex (graftPartitionTree data.partition data.trees) p.val)
    (second : SiblingVertex (data.trees c) p) (vertices : first.val=second.val.val) :
    (graftedCell data p.val).val.snd.val first=((data.cones c).assemblies p).val.snd.val second := by
  have nonroot := partition_fiber_ne_root data.partition c p
  unfold graftedCell
  rw [dite_eq_right nonroot]
  exact election_decorated_cone_ENTIRE_equal_index_direct data (partition_block_fiber data.partition c p)
    _ p rfl _ second vertices

/-- Every internal physical focus/direct coordinate is that of the
ENTIRE independently supplied cone, with the cone root excluded exactly. -/
theorem election_decorated_graft_ENTIRE_internal_focus {h : V} (data : DecoratedPartition V h)
    (c : PartitionRoot data.partition) (v : PartitionFiber data.partition c)
    (different : v≠partitionFiberRoot data.partition c) :
    (graftDecoratedGrammar data).focus v.val=
      Option.map Subtype.val ((assembleTreeGrammar (coneStripRoot (data.cones c))).focus v) := by
  let p := (data.trees c).parent v
  have child : TreeChild (data.trees c) p v := ⟨different,rfl⟩
  have global := (graft_internal_child_iff data.partition data.trees c p v).mpr child
  change assembledFocus (graftDecoratedLocals data) v.val=
    Option.map Subtype.val (assembledFocus (coneStripRoot (data.cones c)) v)
  rw [assembled_focus_child _ global,assembled_focus_child _ child]
  refine (election_decorated_graft_ENTIRE_internal_cell_focus data c p ⟨v.val,global⟩ ⟨v,child⟩ rfl).trans ?_
  exact (option_map_project Subtype.val Subtype.val (fun child => child.val.val) (fun _ => rfl) _).symm

theorem election_decorated_graft_ENTIRE_internal_direct {h : V} (data : DecoratedPartition V h)
    (c : PartitionRoot data.partition) (v : PartitionFiber data.partition c)
    (different : v≠partitionFiberRoot data.partition c) :
    (graftDecoratedGrammar data).direct v.val=(assembleTreeGrammar (coneStripRoot (data.cones c))).direct v := by
  let p := (data.trees c).parent v
  have child : TreeChild (data.trees c) p v := ⟨different,rfl⟩
  have global := (graft_internal_child_iff data.partition data.trees c p v).mpr child
  change assembledDirect (graftDecoratedLocals data) v.val=assembledDirect (coneStripRoot (data.cones c)) v
  rw [assembled_direct_child _ global,assembled_direct_child _ child]
  exact election_decorated_graft_ENTIRE_internal_cell_direct data c p ⟨v.val,global⟩ ⟨v,child⟩ rfl

theorem election_decorated_graft_ENTIRE_escape {h : V} (data : DecoratedPartition V h)
    (c : PartitionRoot data.partition) (v : PartitionFiber data.partition c) :
    (graftDecoratedGrammar data).escape v.val=(data.cones c).escape v := by
  have nonroot := partition_fiber_ne_root data.partition c v
  change graftedEscape data v.val=_
  unfold graftedEscape
  rw [dite_eq_right nonroot]
  exact election_decorated_cone_ENTIRE_equal_index_escape data (partition_block_fiber data.partition c v) _ v rfl

/-- Physical fiber transport to a GIVEN target cone root, with no
choice of child order and no graph compiler/decoder in the definition. -/
def electionConeLayerFiberLabels {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (partition : PointedPartition V h)
    (c : PartitionRoot (transportPointedPartition labels roots partition)) :
    LabelIso (PartitionFiber partition (originalPartitionRoot labels roots partition c))
      (PartitionFiber (transportPointedPartition labels roots partition) c) where
  forward v := ⟨labels.forward v.val,by
    change labels.forward (partition.owner (labels.backward (labels.forward v.val)))=c.val
    rw [labels.left_inverse,v.property]
    exact labels.right_inverse c.val⟩
  backward v := ⟨labels.backward v.val,by
    have same := congrArg labels.backward v.property
    change labels.backward (labels.forward (partition.owner (labels.backward v.val)))=labels.backward c.val at same
    exact (labels.left_inverse _).symm.trans same⟩
  left_inverse v := Subtype.ext (labels.left_inverse v.val)
  right_inverse v := Subtype.ext (labels.right_inverse v.val)

theorem election_cone_layer_ENTIRE_fiber_root {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (partition : PointedPartition V h)
    (c : PartitionRoot (transportPointedPartition labels roots partition)) :
    (electionConeLayerFiberLabels labels roots partition c).forward
      (partitionFiberRoot partition (originalPartitionRoot labels roots partition c))=
        partitionFiberRoot (transportPointedPartition labels roots partition) c :=
  Subtype.ext (labels.right_inverse c.val)

def electionDecoratedConeTransport {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (data : DecoratedPartition V h)
    (c : PartitionRoot (transportPointedPartition labels roots data.partition)) :
    RootedConeData (PartitionFiber (transportPointedPartition labels roots data.partition) c)
      (partitionFiberRoot (transportPointedPartition labels roots data.partition) c) :=
  electionRootedConeTransportAt (electionConeLayerFiberLabels labels roots data.partition c)
    (election_cone_layer_ENTIRE_fiber_root labels roots data.partition c)
    ⟨data.trees (originalPartitionRoot labels roots data.partition c),
      data.cones (originalPartitionRoot labels roots data.partition c)⟩

/-- Independent whole original one-step cone substitution action:
physical owner partition, complete internal cone fields and top focus/direct. -/
def electionDecoratedPartitionTransport {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (data : DecoratedPartition V h) : DecoratedPartition W j where
  partition := transportPointedPartition labels roots data.partition
  trees c := (electionDecoratedConeTransport labels roots data c).fst
  cones c := (electionDecoratedConeTransport labels roots data c).snd
  top := transportFocusAssembly (partitionRootLabels labels roots data.partition) data.top

theorem election_decorated_transport_ENTIRE_parent {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (data : DecoratedPartition V h) (w : W) :
    (graftDecoratedGrammar (electionDecoratedPartitionTransport labels roots data)).tree.parent w=
      labels.forward ((graftDecoratedGrammar data).tree.parent (labels.backward w)) := by
  let moved := electionDecoratedPartitionTransport labels roots data
  change graftParent moved.partition moved.trees w=labels.forward (graftParent data.partition data.trees (labels.backward w))
  by_cases root : w=j
  · subst w
    rw [graft_parent_root,label_iso_backward_root labels roots,graft_parent_root,roots]
  · let d := partitionBlock moved.partition w root
    let target : PartitionFiber moved.partition d := ⟨w,rfl⟩
    let c := originalPartitionRoot labels roots data.partition d
    let fiber := electionConeLayerFiberLabels labels roots data.partition d
    let source := fiber.backward target
    have rootMap := election_cone_layer_ENTIRE_fiber_root labels roots data.partition d
    by_cases targetRoot : target=partitionFiberRoot moved.partition d
    · have sourceRoot : source=partitionFiberRoot data.partition c :=
        (congrArg fiber.backward targetRoot).trans (label_iso_backward_root fiber rootMap)
      have targetValue := congrArg Subtype.val targetRoot
      have sourceValue := congrArg Subtype.val sourceRoot
      change w=d.val at targetValue
      change labels.backward w=c.val at sourceValue
      rw [sourceValue,targetValue,graft_parent_block_root,graft_parent_block_root,roots]
    · have sourceNotRoot : source≠partitionFiberRoot data.partition c := by
        intro same
        have images := congrArg fiber.forward same
        exact targetRoot ((fiber.right_inverse target).symm.trans (images.trans rootMap))
      have carried := election_rooted_cone_ENTIRE_transport_parent fiber rootMap
        (⟨data.trees c,data.cones c⟩ : RootedConeData _ _) source
      change (electionDecoratedConeTransport labels roots data d).fst.parent (fiber.forward (fiber.backward target))=
        fiber.forward ((data.trees c).parent source) at carried
      have atTarget := (congrArg (electionDecoratedConeTransport labels roots data d).fst.parent
        (fiber.right_inverse target)).symm.trans carried
      have physical := congrArg Subtype.val atTarget
      change ((moved.trees d).parent target).val=labels.forward (((data.trees c).parent source).val) at physical
      exact (graft_parent_internal moved.partition moved.trees d target targetRoot).trans
        (physical.trans (congrArg labels.forward (graft_parent_internal data.partition data.trees c source sourceNotRoot).symm))

theorem election_decorated_transport_ENTIRE_escape {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (data : DecoratedPartition V h) (w : W) :
    (graftDecoratedGrammar (electionDecoratedPartitionTransport labels roots data)).escape w=
      (graftDecoratedGrammar data).escape (labels.backward w) := by
  let moved := electionDecoratedPartitionTransport labels roots data
  by_cases root : w=j
  · subst w
    change graftedEscape moved j=graftedEscape data (labels.backward j)
    rw [label_iso_backward_root labels roots]
    exact propext ⟨fun impossible => False.elim (grafted_escape_root moved impossible),
      fun impossible => False.elim (grafted_escape_root data impossible)⟩
  · let d := partitionBlock moved.partition w root
    let target : PartitionFiber moved.partition d := ⟨w,rfl⟩
    let c := originalPartitionRoot labels roots data.partition d
    let fiber := electionConeLayerFiberLabels labels roots data.partition d
    let source := fiber.backward target
    have carried := election_rooted_cone_ENTIRE_transport_escape fiber
      (election_cone_layer_ENTIRE_fiber_root labels roots data.partition d)
      (⟨data.trees c,data.cones c⟩ : RootedConeData _ _) source
    change (electionDecoratedConeTransport labels roots data d).snd.escape (fiber.forward (fiber.backward target))=
      (data.cones c).escape source at carried
    have atTarget := (congrArg (electionDecoratedConeTransport labels roots data d).snd.escape
      (fiber.right_inverse target)).symm.trans carried
    exact (election_decorated_graft_ENTIRE_escape moved d target).trans
      (atTarget.trans (election_decorated_graft_ENTIRE_escape data c source).symm)

theorem election_decorated_transport_ENTIRE_focus_direct {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (data : DecoratedPartition V h) (w : W) :
    (graftDecoratedGrammar (electionDecoratedPartitionTransport labels roots data)).focus w=
        Option.map labels.forward ((graftDecoratedGrammar data).focus (labels.backward w)) ∧
      (graftDecoratedGrammar (electionDecoratedPartitionTransport labels roots data)).direct w=
        (graftDecoratedGrammar data).direct (labels.backward w) := by
  let moved := electionDecoratedPartitionTransport labels roots data
  by_cases root : w=j
  · subst w
    rw [label_iso_backward_root labels roots]
    constructor
    · rw [(graftDecoratedGrammar moved).rootFocus,(graftDecoratedGrammar data).rootFocus]
      rfl
    · exact propext ⟨fun selected => False.elim ((graftDecoratedGrammar moved).rootDirect selected),
        fun selected => False.elim ((graftDecoratedGrammar data).rootDirect selected)⟩
  · let d := partitionBlock moved.partition w root
    let target : PartitionFiber moved.partition d := ⟨w,rfl⟩
    let c := originalPartitionRoot labels roots data.partition d
    let fiber := electionConeLayerFiberLabels labels roots data.partition d
    let source := fiber.backward target
    have rootMap := election_cone_layer_ENTIRE_fiber_root labels roots data.partition d
    by_cases targetRoot : target=partitionFiberRoot moved.partition d
    · have sourceRoot : source=partitionFiberRoot data.partition c :=
        (congrArg fiber.backward targetRoot).trans (label_iso_backward_root fiber rootMap)
      have targetValue := congrArg Subtype.val targetRoot
      have sourceValue := congrArg Subtype.val sourceRoot
      change w=d.val at targetValue
      change labels.backward w=c.val at sourceValue
      change (graftDecoratedGrammar moved).focus w=Option.map labels.forward ((graftDecoratedGrammar data).focus (labels.backward w)) ∧
        (graftDecoratedGrammar moved).direct w=(graftDecoratedGrammar data).direct (labels.backward w)
      rw [sourceValue,targetValue,election_decorated_graft_ENTIRE_top_focus,election_decorated_graft_ENTIRE_top_focus,
        election_decorated_graft_ENTIRE_top_direct,election_decorated_graft_ENTIRE_top_direct]
      constructor
      · change Option.map Subtype.val (Option.map (partitionRootLabels labels roots data.partition).forward
          (data.top.val.fst.val c))=Option.map labels.forward (Option.map Subtype.val (data.top.val.fst.val c))
        exact election_option_ENTIRE_projected_transport (partitionRootLabels labels roots data.partition).forward
          Subtype.val Subtype.val labels.forward (fun _ => rfl) _
      · rfl
    · have sourceNotRoot : source≠partitionFiberRoot data.partition c := by
        intro same
        have images := congrArg fiber.forward same
        exact targetRoot ((fiber.right_inverse target).symm.trans (images.trans rootMap))
      let sourceGrammar := assembleTreeGrammar (coneStripRoot (data.cones c))
      have grammar := election_rooted_cone_ENTIRE_strip_grammar_natural fiber rootMap
        (⟨data.trees c,data.cones c⟩ : RootedConeData _ _)
      have focusAt := congrArg (fun grammar => grammar.focus target) grammar
      have directAt := congrArg (fun grammar => grammar.direct target) grammar
      have focusTransport := congrFun (transported_grammar_focus fiber rootMap sourceGrammar) target
      have directTransport := congrFun (transported_grammar_direct fiber rootMap sourceGrammar) target
      have focusCoordinate := focusAt.trans focusTransport
      have directCoordinate := directAt.trans directTransport
      change (assembleTreeGrammar (coneStripRoot (moved.cones d))).focus target=
        Option.map fiber.forward (sourceGrammar.focus source) at focusCoordinate
      change (assembleTreeGrammar (coneStripRoot (moved.cones d))).direct target=sourceGrammar.direct source at directCoordinate
      constructor
      · exact (election_decorated_graft_ENTIRE_internal_focus moved d target targetRoot).trans
          ((congrArg (Option.map Subtype.val) focusCoordinate).trans
            ((election_option_ENTIRE_projected_transport fiber.forward Subtype.val Subtype.val labels.forward
              (fun _ => rfl) (sourceGrammar.focus source)).trans
              (congrArg (Option.map labels.forward)
                (election_decorated_graft_ENTIRE_internal_focus data c source sourceNotRoot).symm)))
      · exact (election_decorated_graft_ENTIRE_internal_direct moved d target targetRoot).trans
          (directCoordinate.trans (election_decorated_graft_ENTIRE_internal_direct data c source sourceNotRoot).symm)

/-- ENTIRE original one-step physical cone graft commutes with the
independently defined owner/cone/top-assembly transport. Every parent,
focus/direct/escape coordinate is proved; no target grammar is assumed. -/
theorem election_decorated_partition_ENTIRE_graft_grammar_natural {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (data : DecoratedPartition V h) :
    graftDecoratedGrammar (electionDecoratedPartitionTransport labels roots data)=
      transportFlatGrammarAt labels roots (graftDecoratedGrammar data) := by
  apply flat_grammar_data_ext
  · rw [transported_grammar_parent]
    exact funext (election_decorated_transport_ENTIRE_parent labels roots data)
  · rw [transported_grammar_focus]
    exact funext (fun w => (election_decorated_transport_ENTIRE_focus_direct labels roots data w).1)
  · rw [transported_grammar_direct]
    exact funext (fun w => (election_decorated_transport_ENTIRE_focus_direct labels roots data w).2)
  · rw [transported_grammar_escape]
    exact funext (election_decorated_transport_ENTIRE_escape labels roots data)

/-- Whole original graph compilation after cone substitution is natural
under EVERY physical label isomorphism, including isomorphic child-cone
permutations. The actual complete graph and all original pins survive. -/
theorem election_decorated_partition_ENTIRE_original_graph_natural {h : V} {j : W}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (roots : labels.forward h=j) (data : DecoratedPartition V h) :
    graftDecoratedGraph target (electionDecoratedPartitionTransport labels roots data)=
      transportFlatGraphAt labels target roots (graftDecoratedGraph source data) := by
  apply Subtype.ext
  change compileFlatGrammar (graftDecoratedGrammar (electionDecoratedPartitionTransport labels roots data))
      target.elements target.complete=
    transportedRelation labels (compileFlatGrammar (graftDecoratedGrammar data) source.elements source.complete)
  rw [election_decorated_partition_ENTIRE_graft_grammar_natural]
  exact election_flat_grammar_ENTIRE_compile_relation_natural labels source target roots _

/-- BOTH original graph/independent one-step cone-substitution maps.
The physical pointed partition, full cones and top focus data remain
in the exact original population; no extra validity premise is supplied. -/
noncomputable def electionOriginalFlatDecoratedPartitionLabels (vertices : FiniteListing V) (h : V) :
    LabelIso (ValidFlatGraph V h) (DecoratedPartition V h) where
  forward := flatGraphToDecoratedPartition vertices
  backward := graftDecoratedGraph vertices
  left_inverse := graph_decorated_graph vertices
  right_inverse := decorated_graph_decorated vertices

theorem election_decorated_partition_ENTIRE_original_extract_natural {h : V} {j : W}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (roots : labels.forward h=j) (graph : ValidFlatGraph V h) :
    flatGraphToDecoratedPartition target (transportFlatGraphAt labels target roots graph)=
      electionDecoratedPartitionTransport labels roots (flatGraphToDecoratedPartition source graph) := by
  apply label_iso_injective (electionOriginalFlatDecoratedPartitionLabels target j).symm
  change graftDecoratedGraph target
      (flatGraphToDecoratedPartition target (transportFlatGraphAt labels target roots graph))=
    graftDecoratedGraph target (electionDecoratedPartitionTransport labels roots (flatGraphToDecoratedPartition source graph))
  exact (graph_decorated_graph target _).trans
    ((election_decorated_partition_ENTIRE_original_graph_natural source target labels roots _).trans
      (congrArg (transportFlatGraphAt labels target roots) (graph_decorated_graph source graph))).symm

theorem election_decorated_partition_ENTIRE_transport_roundtrip {h : V} {j : W}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (roots : labels.forward h=j) (data : DecoratedPartition V h) :
    electionDecoratedPartitionTransport labels.symm (label_iso_backward_root labels roots)
      (electionDecoratedPartitionTransport labels roots data)=data := by
  apply label_iso_injective (electionOriginalFlatDecoratedPartitionLabels source h).symm
  change graftDecoratedGraph source
      (electionDecoratedPartitionTransport labels.symm (label_iso_backward_root labels roots)
        (electionDecoratedPartitionTransport labels roots data))=graftDecoratedGraph source data
  refine (election_decorated_partition_ENTIRE_original_graph_natural target source labels.symm
    (label_iso_backward_root labels roots) _).trans ?_
  refine (congrArg (transportFlatGraphAt labels.symm source (label_iso_backward_root labels roots))
    (election_decorated_partition_ENTIRE_original_graph_natural source target labels roots data)).trans ?_
  apply Subtype.ext
  change transportedRelation labels.symm (transportedRelation labels (graftDecoratedGraph source data).val)=
    (graftDecoratedGraph source data).val
  exact transported_relation_roundtrip labels _

noncomputable def electionDecoratedPartitionTransportLabels {h : V} {j : W}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W) (roots : labels.forward h=j) :
    LabelIso (DecoratedPartition V h) (DecoratedPartition W j) where
  forward := electionDecoratedPartitionTransport labels roots
  backward := electionDecoratedPartitionTransport labels.symm (label_iso_backward_root labels roots)
  left_inverse := election_decorated_partition_ENTIRE_transport_roundtrip source target labels roots
  right_inverse data := election_decorated_partition_ENTIRE_transport_roundtrip target source labels.symm
    (label_iso_backward_root labels roots) data

/-- Fixed original graph edges iff ALL independent original cone
substitution fields are fixed under the actual physical action. -/
theorem election_decorated_partition_ENTIRE_original_invariant_iff_fixed (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) (data : DecoratedPartition V h) :
    PermutationInvariant permutation (graftDecoratedGraph vertices data).val ↔
      electionDecoratedPartitionTransport permutation fixed data=data := by
  have natural := election_decorated_partition_ENTIRE_original_graph_natural vertices vertices permutation fixed data
  constructor
  · intro invariant
    apply label_iso_injective (electionOriginalFlatDecoratedPartitionLabels vertices h).symm
    refine natural.trans ?_
    apply Subtype.ext
    exact (election_relation_ENTIRE_invariant_iff_transport_fixed permutation _).mp invariant
  · intro same
    rw [same] at natural
    exact (election_relation_ENTIRE_invariant_iff_transport_fixed permutation _).mpr
      (congrArg Subtype.val natural).symm

noncomputable def electionOriginalFlatFixedDecoratedPartitionLabels (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) :
    LabelIso {graph : ValidFlatGraph V h // PermutationInvariant permutation graph.val}
      {data : DecoratedPartition V h // electionDecoratedPartitionTransport permutation fixed data=data} :=
  restrictedLabelIso (electionOriginalFlatDecoratedPartitionLabels vertices h) _ _ (fun graph => by
    have recovered := graph_decorated_graph vertices graph
    have same := election_decorated_partition_ENTIRE_original_invariant_iff_fixed vertices permutation h fixed
      (flatGraphToDecoratedPartition vertices graph)
    rw [recovered] at same
    exact same)

noncomputable def electionFixedDecoratedPartitionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) :
    FiniteListing {data : DecoratedPartition V h // electionDecoratedPartitionTransport permutation fixed data=data} :=
  subtypeListing (decoratedPartitionListing vertices h) _

/-- WHOLE original fixed flat graph count equals ALL fixed physical
one-step cone substitutions, including arbitrary repeated/isomorphic
child-cone permutations. Original partitions, full internal cone stocks,
root escape bits and top focus/direct data are retained exactly. -/
theorem election_original_flat_ENTIRE_fixed_physical_cone_substitution_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) :
    finiteCardinality ⟨subtypeListing (validFlatGraphListing vertices h)
      (fun graph => PermutationInvariant permutation graph.val)⟩=
        finiteCardinality ⟨electionFixedDecoratedPartitionListing vertices permutation h fixed⟩ := by
  let labels := electionOriginalFlatFixedDecoratedPartitionLabels vertices permutation h fixed
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- This coefficient is the FULL physical manuscript F, as opposed
to slot-only F0. Its fixed population is the genuine original cone
substitution, with BOTH independent natural maps proved above. The
cycle-index composition/Adams evaluation is still a separate join. -/
theorem election_original_flat_cycle_coefficient_ENTIRE_physical_cone_substitution_population
    (profile : NumericCycleProfile) :
    electionOriginalFlatCycleCoefficient profile=mkRat
      (finiteCardinality ⟨electionFixedDecoratedPartitionListing
        (optionListing (numericCycleProfileVertexListing profile))
        (protectedOptionLabels (numericCycleProfilePermutation profile)) none rfl⟩ : Int)
      (numericCycleCentralizerFactor profile) := by
  unfold electionOriginalFlatCycleCoefficient electionRootedFlatFixedNumber
  rw [election_original_flat_ENTIRE_fixed_physical_cone_substitution_count
    (optionListing (numericCycleProfileVertexListing profile))
    (protectedOptionLabels (numericCycleProfilePermutation profile)) none rfl]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal

universe u
variable {V W : Type u}
open Classical

abbrev ElectionOriginalConeFamily {h : V} (partition : PointedPartition V h) :=
  ∀ c : PartitionRoot partition,RootedConeData (PartitionFiber partition c) (partitionFiberRoot partition c)

abbrev ElectionOriginalConePayload {h : V} (partition : PointedPartition V h) :=
  ElectionOriginalConeFamily partition × FocusAssembly (PartitionRoot partition)

def electionDecoratedPayloadLabels (V : Type u) (h : V) :
    LabelIso (DecoratedPartition V h) (Sigma (fun partition : PointedPartition V h => ElectionOriginalConePayload partition)) where
  forward := decoratedToPartitionChoices
  backward := partitionChoicesToDecorated
  left_inverse := decorated_choices_decorated
  right_inverse := choices_decorated_choices

theorem election_pointed_partition_ENTIRE_transport_fixed_iff_owner {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h=h) (partition : PointedPartition V h) :
    transportPointedPartition permutation fixed partition=partition ↔
      ∀ v,partition.owner (permutation.forward v)=permutation.forward (partition.owner v) := by
  constructor
  · intro same v
    have fields := congrArg (fun p : PointedPartition V h => p.owner (permutation.forward v)) same
    change permutation.forward (partition.owner (permutation.backward (permutation.forward v)))=
      partition.owner (permutation.forward v) at fields
    exact ((congrArg (fun v => permutation.forward (partition.owner v)) (permutation.left_inverse v)).symm.trans fields).symm
  · intro commutes
    apply pointed_partition_ext
    funext v
    change permutation.forward (partition.owner (permutation.backward v))=partition.owner v
    exact (commutes (permutation.backward v)).symm.trans (congrArg partition.owner (permutation.right_inverse v))

def electionConeRootBetween {h : V} {j : W} (labels : LabelIso V W) (roots : labels.forward h=j)
    (first : PointedPartition V h) (second : PointedPartition W j)
    (owners : ∀ v,second.owner (labels.forward v)=labels.forward (first.owner v)) :
    LabelIso (PartitionRoot first) (PartitionRoot second) where
  forward c := ⟨labels.forward c.val,
    (fun same => c.property.1 (label_iso_injective labels (same.trans roots.symm))),
    (owners c.val).trans (congrArg labels.forward c.property.2)⟩
  backward c := ⟨labels.backward c.val,
    (fun same => c.property.1 ((labels.right_inverse c.val).symm.trans ((congrArg labels.forward same).trans roots))),by
      apply label_iso_injective labels
      exact (owners (labels.backward c.val)).symm.trans
        ((congrArg second.owner (labels.right_inverse c.val)).trans (c.property.2.trans (labels.right_inverse c.val).symm))⟩
  left_inverse c := Subtype.ext (labels.left_inverse c.val)
  right_inverse c := Subtype.ext (labels.right_inverse c.val)

def electionConeFiberBetween {h : V} {j : W} (labels : LabelIso V W) (roots : labels.forward h=j)
    (first : PointedPartition V h) (second : PointedPartition W j)
    (owners : ∀ v,second.owner (labels.forward v)=labels.forward (first.owner v))
    (c : PartitionRoot second) :
    LabelIso (PartitionFiber first ((electionConeRootBetween labels roots first second owners).backward c))
      (PartitionFiber second c) where
  forward v := ⟨labels.forward v.val,(owners v.val).trans
    ((congrArg labels.forward v.property).trans (labels.right_inverse c.val))⟩
  backward v := ⟨labels.backward v.val,by
    apply label_iso_injective labels
    exact (owners (labels.backward v.val)).symm.trans
      ((congrArg second.owner (labels.right_inverse v.val)).trans (v.property.trans (labels.right_inverse c.val).symm))⟩
  left_inverse v := Subtype.ext (labels.left_inverse v.val)
  right_inverse v := Subtype.ext (labels.right_inverse v.val)

theorem election_cone_fiber_between_ENTIRE_root {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (first : PointedPartition V h) (second : PointedPartition W j)
    (owners : ∀ v,second.owner (labels.forward v)=labels.forward (first.owner v)) (c : PartitionRoot second) :
    (electionConeFiberBetween labels roots first second owners c).forward
      (partitionFiberRoot first ((electionConeRootBetween labels roots first second owners).backward c))=
        partitionFiberRoot second c := Subtype.ext (labels.right_inverse c.val)

def electionConeFamilyBetween {h : V} {j : W} (labels : LabelIso V W) (roots : labels.forward h=j)
    (first : PointedPartition V h) (second : PointedPartition W j)
    (owners : ∀ v,second.owner (labels.forward v)=labels.forward (first.owner v))
    (family : ElectionOriginalConeFamily first) : ElectionOriginalConeFamily second := fun c =>
  electionRootedConeTransportAt (electionConeFiberBetween labels roots first second owners c)
    (election_cone_fiber_between_ENTIRE_root labels roots first second owners c)
    (family ((electionConeRootBetween labels roots first second owners).backward c))

def electionConePayloadBetween {h : V} {j : W} (labels : LabelIso V W) (roots : labels.forward h=j)
    (first : PointedPartition V h) (second : PointedPartition W j)
    (owners : ∀ v,second.owner (labels.forward v)=labels.forward (first.owner v))
    (payload : ElectionOriginalConePayload first) : ElectionOriginalConePayload second :=
  (electionConeFamilyBetween labels roots first second owners payload.fst,
    transportFocusAssembly (electionConeRootBetween labels roots first second owners) payload.snd)

theorem election_pointed_partition_ENTIRE_moved_owner {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (partition : PointedPartition V h) (v : V) :
    (transportPointedPartition labels roots partition).owner (labels.forward v)=labels.forward (partition.owner v) := by
  change labels.forward (partition.owner (labels.backward (labels.forward v)))=_
  rw [labels.left_inverse]

theorem election_decorated_payload_ENTIRE_actual_transport {h : V} {j : W} (labels : LabelIso V W)
    (roots : labels.forward h=j) (data : DecoratedPartition V h) :
    (electionDecoratedPayloadLabels W j).forward (electionDecoratedPartitionTransport labels roots data)=
      ⟨transportPointedPartition labels roots data.partition,
        electionConePayloadBetween labels roots data.partition (transportPointedPartition labels roots data.partition)
          (election_pointed_partition_ENTIRE_moved_owner labels roots data.partition)
          ((electionDecoratedPayloadLabels V h).forward data).snd⟩ := by
  rfl

def electionInvariantConeRootAction {h : V} (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) : LabelIso (PartitionRoot partition.val) (PartitionRoot partition.val) :=
  pointedPartitionRootPermutation partition.val permutation fixed partition.property

/-- Complete actual cone transport in the inverse physical direction.
Using this orientation avoids any arbitrary child-order identifications;
every fiber still carries the ENTIRE original rooted cone and root bit. -/
def electionInvariantConeInverseStep {h : V} (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) (c : PartitionRoot partition.val) :
    RootedConeData (PartitionFiber partition.val c) (partitionFiberRoot partition.val c) →
      RootedConeData (PartitionFiber partition.val ((electionInvariantConeRootAction permutation fixed partition).backward c))
        (partitionFiberRoot partition.val ((electionInvariantConeRootAction permutation fixed partition).backward c)) :=
  electionRootedConeTransportAt
    (electionConeFiberBetween permutation fixed partition.val partition.val partition.property c).symm
    (label_iso_backward_root _ (election_cone_fiber_between_ENTIRE_root permutation fixed partition.val partition.val partition.property c))

abbrev ElectionInvariantConeFamily {h : V} (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) :=
  EquivariantSection (electionInvariantConeRootAction permutation fixed partition).symm
    (fun c => RootedConeData (PartitionFiber partition.val c) (partitionFiberRoot partition.val c))
    (electionInvariantConeInverseStep permutation fixed partition)

abbrev ElectionInvariantConeTop {h : V} (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) :=
  {top : FocusAssembly (PartitionRoot partition.val) //
    transportFocusAssembly (electionInvariantConeRootAction permutation fixed partition) top=top}

theorem election_cone_family_ENTIRE_covariance_iff_inverse_section {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) (family : ElectionOriginalConeFamily partition.val) :
    electionConeFamilyBetween permutation fixed partition.val partition.val partition.property family=family ↔
      ∀ c,electionInvariantConeInverseStep permutation fixed partition c (family c)=
        family ((electionInvariantConeRootAction permutation fixed partition).backward c) := by
  constructor
  · intro covariance c
    let fiber := electionConeFiberBetween permutation fixed partition.val partition.val partition.property c
    let labels := electionRootedConeTransportLabels
      (partitionFiberListing vertices partition.val ((electionInvariantConeRootAction permutation fixed partition).backward c))
      (partitionFiberListing vertices partition.val c) fiber
      (election_cone_fiber_between_ENTIRE_root permutation fixed partition.val partition.val partition.property c)
    exact (congrArg labels.backward (congrFun covariance c)).symm.trans
      (labels.left_inverse (family ((electionInvariantConeRootAction permutation fixed partition).backward c)))
  · intro covarianceData
    funext c
    let fiber := electionConeFiberBetween permutation fixed partition.val partition.val partition.property c
    let labels := electionRootedConeTransportLabels
      (partitionFiberListing vertices partition.val ((electionInvariantConeRootAction permutation fixed partition).backward c))
      (partitionFiberListing vertices partition.val c) fiber
      (election_cone_fiber_between_ENTIRE_root permutation fixed partition.val partition.val partition.property c)
    exact (congrArg labels.forward (covarianceData c)).symm.trans (labels.right_inverse (family c))

/-- Equality induction is confined to an ABSTRACT physical partition.
The actual pointed partition invariant is derived separately from the
original fixed graph. Both complete cone and top-focus stocks survive. -/
theorem election_cone_payload_ENTIRE_fixed_iff_independent_factors {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) (second : PointedPartition V h)
    (owners : ∀ v,second.owner (permutation.forward v)=permutation.forward (partition.val.owner v))
    (same : second=partition.val) (payload : ElectionOriginalConePayload partition.val) :
    HEq (electionConePayloadBetween permutation fixed partition.val second owners payload) payload ↔
      (∀ c,electionInvariantConeInverseStep permutation fixed partition c (payload.fst c)=
        payload.fst ((electionInvariantConeRootAction permutation fixed partition).backward c)) ∧
      transportFocusAssembly (electionInvariantConeRootAction permutation fixed partition) payload.snd=payload.snd := by
  cases same
  constructor
  · intro heterogeneous
    have equal := eq_of_heq heterogeneous
    exact ⟨(election_cone_family_ENTIRE_covariance_iff_inverse_section vertices permutation fixed partition payload.fst).mp
      (congrArg Prod.fst equal),congrArg Prod.snd equal⟩
  · rintro ⟨cones,top⟩
    apply heq_of_eq
    exact Prod.ext
      ((election_cone_family_ENTIRE_covariance_iff_inverse_section vertices permutation fixed partition payload.fst).mpr cones) top

theorem election_decorated_partition_ENTIRE_actual_fixed_iff_payload {h : V}
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (data : DecoratedPartition V h) :
    electionDecoratedPartitionTransport permutation fixed data=data ↔
      transportPointedPartition permutation fixed data.partition=data.partition ∧
        HEq (electionConePayloadBetween permutation fixed data.partition
          (transportPointedPartition permutation fixed data.partition)
          (election_pointed_partition_ENTIRE_moved_owner permutation fixed data.partition)
          ((electionDecoratedPayloadLabels V h).forward data).snd)
          ((electionDecoratedPayloadLabels V h).forward data).snd := by
  constructor
  · intro same
    have encoded := congrArg (electionDecoratedPayloadLabels V h).forward same
    rw [election_decorated_payload_ENTIRE_actual_transport] at encoded
    exact ⟨(Sigma.mk.inj encoded).1,(Sigma.mk.inj encoded).2⟩
  · rintro ⟨partition,payload⟩
    apply label_iso_injective (electionDecoratedPayloadLabels V h)
    rw [election_decorated_payload_ENTIRE_actual_transport]
    exact Sigma.ext partition payload

def electionOriginalFixedConePartition {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h=h)
    (data : {data : DecoratedPartition V h // electionDecoratedPartitionTransport permutation fixed data=data}) :
    EquivariantPointedPartition permutation h :=
  ⟨data.val.partition,(election_pointed_partition_ENTIRE_transport_fixed_iff_owner permutation fixed data.val.partition).mp
    ((election_decorated_partition_ENTIRE_actual_fixed_iff_payload permutation fixed data.val).mp data.property).1⟩

def electionOriginalFixedConeFactors {h : V} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (fixed : permutation.forward h=h)
    (data : {data : DecoratedPartition V h // electionDecoratedPartitionTransport permutation fixed data=data}) :
    ElectionInvariantConeFamily permutation fixed (electionOriginalFixedConePartition permutation fixed data) ×
      ElectionInvariantConeTop permutation fixed (electionOriginalFixedConePartition permutation fixed data) := by
  let partition := electionOriginalFixedConePartition permutation fixed data
  have encoded := (election_decorated_partition_ENTIRE_actual_fixed_iff_payload permutation fixed data.val).mp data.property
  have factors := (election_cone_payload_ENTIRE_fixed_iff_independent_factors vertices permutation fixed partition
    (transportPointedPartition permutation fixed data.val.partition)
    (election_pointed_partition_ENTIRE_moved_owner permutation fixed data.val.partition) encoded.1
    ((electionDecoratedPayloadLabels V h).forward data.val).snd).mp encoded.2
  exact (⟨((electionDecoratedPayloadLabels V h).forward data.val).snd.fst,factors.1⟩,
    ⟨((electionDecoratedPayloadLabels V h).forward data.val).snd.snd,factors.2⟩)

def electionInvariantConeCompile {h : V} (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h)
    (cones : ElectionInvariantConeFamily permutation fixed partition)
    (top : ElectionInvariantConeTop permutation fixed partition) : DecoratedPartition V h :=
  (electionDecoratedPayloadLabels V h).backward ⟨partition.val,cones.val,top.val⟩

theorem election_invariant_cone_compile_ENTIRE_fixed {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h)
    (cones : ElectionInvariantConeFamily permutation fixed partition)
    (top : ElectionInvariantConeTop permutation fixed partition) :
    electionDecoratedPartitionTransport permutation fixed (electionInvariantConeCompile permutation fixed partition cones top)=
      electionInvariantConeCompile permutation fixed partition cones top := by
  apply (election_decorated_partition_ENTIRE_actual_fixed_iff_payload permutation fixed _).mpr
  have same := (election_pointed_partition_ENTIRE_transport_fixed_iff_owner permutation fixed partition.val).mpr partition.property
  exact ⟨same,(election_cone_payload_ENTIRE_fixed_iff_independent_factors vertices permutation fixed partition
    (transportPointedPartition permutation fixed partition.val)
    (election_pointed_partition_ENTIRE_moved_owner permutation fixed partition.val) same
    (cones.val,top.val)).mpr ⟨cones.property,top.property⟩⟩

abbrev ElectionInvariantConeSubstitution (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) :=
  Sigma (fun partition : EquivariantPointedPartition permutation h =>
    ElectionInvariantConeFamily permutation fixed partition × ElectionInvariantConeTop permutation fixed partition)

/-- BOTH full original fixed-substitution/independent-partition-product
maps. Partition invariance and EVERY cone covariance are derived from
the original fixed population, never supplied as a grammar assumption. -/
def electionOriginalFixedConeSubstitutionLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) :
    LabelIso {data : DecoratedPartition V h // electionDecoratedPartitionTransport permutation fixed data=data}
      (ElectionInvariantConeSubstitution permutation h fixed) where
  forward data := ⟨electionOriginalFixedConePartition permutation fixed data,
    electionOriginalFixedConeFactors vertices permutation fixed data⟩
  backward data := ⟨electionInvariantConeCompile permutation fixed data.fst data.snd.fst data.snd.snd,
    election_invariant_cone_compile_ENTIRE_fixed vertices permutation fixed data.fst data.snd.fst data.snd.snd⟩
  left_inverse data := Subtype.ext ((electionDecoratedPayloadLabels V h).left_inverse data.val)
  right_inverse data := by
    obtain ⟨⟨partition,owners⟩,⟨cones,covariance⟩,⟨top,topFixed⟩⟩ := data
    rfl

noncomputable def electionInvariantConeFamilyListing {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) :
    FiniteListing (ElectionInvariantConeFamily permutation fixed partition) :=
  equivariantSectionListing (partitionRootListing vertices partition.val)
    (electionInvariantConeRootAction permutation fixed partition).symm
    (fun c => RootedConeData (PartitionFiber partition.val c) (partitionFiberRoot partition.val c))
    (fun c => rootedConeDataListing (partitionFiberListing vertices partition.val c) (partitionFiberRoot partition.val c))
    (electionInvariantConeInverseStep permutation fixed partition)

noncomputable def electionInvariantConeTopListing {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) :
    FiniteListing (ElectionInvariantConeTop permutation fixed partition) :=
  subtypeListing (focusAssemblyListing (partitionRootListing vertices partition.val)) _

noncomputable def electionInvariantConeSubstitutionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) :
    FiniteListing (ElectionInvariantConeSubstitution permutation h fixed) :=
  sigmaListing (equivariantPointedPartitionListing vertices permutation h) (fun partition =>
    productListing (electionInvariantConeFamilyListing vertices permutation fixed partition)
      (electionInvariantConeTopListing vertices permutation fixed partition))

/-- ENTIRE original fixed flat graph population, regrouped over ALL
actual invariant pointed physical partitions. The full covariant cone
family and the actual fixed slot-focus forest are INDEPENDENT factors. -/
theorem election_original_flat_ENTIRE_invariant_partition_CONE_times_SLOT_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) :
    finiteCardinality ⟨subtypeListing (validFlatGraphListing vertices h)
      (fun graph => PermutationInvariant permutation graph.val)⟩=
      ((equivariantPointedPartitionListing vertices permutation h).elements.map (fun partition : EquivariantPointedPartition permutation h =>
        finiteCardinality ⟨electionInvariantConeFamilyListing vertices permutation fixed partition⟩*
          finiteCardinality ⟨electionInvariantConeTopListing vertices permutation fixed partition⟩)).sum := by
  let labels := (electionOriginalFlatFixedDecoratedPartitionLabels vertices permutation h fixed).trans
    (electionOriginalFixedConeSubstitutionLabels vertices permutation fixed)
  have mapped := cardinality_bijection
    ⟨subtypeListing (validFlatGraphListing vertices h) (fun graph => PermutationInvariant permutation graph.val)⟩
    ⟨electionInvariantConeSubstitutionListing vertices permutation h fixed⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have sum := cardinality_sigma (equivariantPointedPartitionListing vertices permutation h)
    (fun partition => ⟨productListing (electionInvariantConeFamilyListing vertices permutation fixed partition)
      (electionInvariantConeTopListing vertices permutation fixed partition)⟩)
    ⟨electionInvariantConeSubstitutionListing vertices permutation h fixed⟩
  refine mapped.trans (sum.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  exact cardinality_product
    ⟨electionInvariantConeFamilyListing vertices permutation fixed partition⟩
    ⟨electionInvariantConeTopListing vertices permutation fixed partition⟩
    ⟨productListing (electionInvariantConeFamilyListing vertices permutation fixed partition)
      (electionInvariantConeTopListing vertices permutation fixed partition)⟩

noncomputable def electionConeOrbitCoordinates {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) :=
  (finitePermutationCycleLabels (partitionRootListing vertices partition.val)
    (electionInvariantConeRootAction permutation fixed partition).symm).symm

noncomputable abbrev ElectionConeOrbitPeriod {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) :=
  finiteOrbitPeriod (partitionRootListing vertices partition.val)
    (electionInvariantConeRootAction permutation fixed partition).symm

abbrev ElectionConeCycleFiber {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h)
    (point : CyclicAtlasVertex (ElectionConeOrbitPeriod vertices permutation fixed partition)) :=
  RootedConeData
    (PartitionFiber partition.val ((electionConeOrbitCoordinates vertices permutation fixed partition).forward point))
    (partitionFiberRoot partition.val ((electionConeOrbitCoordinates vertices permutation fixed partition).forward point))

noncomputable def electionConeCycleStep {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) :=
  reindexedSectionStep (electionConeOrbitCoordinates vertices permutation fixed partition)
    (cyclicAtlasPermutation (ElectionConeOrbitPeriod vertices permutation fixed partition)
      (finite_orbit_period_positive (partitionRootListing vertices partition.val)
        (electionInvariantConeRootAction permutation fixed partition).symm))
    (electionInvariantConeRootAction permutation fixed partition).symm
    (finite_orbit_coordinates_vertex_commutes (partitionRootListing vertices partition.val)
      (electionInvariantConeRootAction permutation fixed partition).symm)
    (fun c => RootedConeData (PartitionFiber partition.val c) (partitionFiberRoot partition.val c))
    (electionInvariantConeInverseStep permutation fixed partition)

abbrev ElectionConeCycleSections {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) :=
  EquivariantSection
    (cyclicAtlasPermutation (ElectionConeOrbitPeriod vertices permutation fixed partition)
      (finite_orbit_period_positive (partitionRootListing vertices partition.val)
        (electionInvariantConeRootAction permutation fixed partition).symm))
    (ElectionConeCycleFiber vertices permutation fixed partition) (electionConeCycleStep vertices permutation fixed partition)

/-- Each actual cone orbit retains EVERY complete covariant cone
fiber and its final wrap constraint. No independent pointwise fixation
of child cones, shortened period or scalar return surrogate is imposed. -/
abbrev ElectionConeOrbitFamily {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm) :=
  EquivariantSection
    (cyclicPermutation (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)
      (finite_orbit_period_positive (partitionRootListing vertices partition.val)
        (electionInvariantConeRootAction permutation fixed partition).symm orbit))
    (fun k => ElectionConeCycleFiber vertices permutation fixed partition ⟨orbit,k⟩)
    (fun k => electionConeCycleStep vertices permutation fixed partition ⟨orbit,k⟩)

noncomputable def electionConeCycleReindexLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) :
    LabelIso (ElectionInvariantConeFamily permutation fixed partition)
      (ElectionConeCycleSections vertices permutation fixed partition) :=
  equivariantSectionReindexLabels (electionConeOrbitCoordinates vertices permutation fixed partition)
    (cyclicAtlasPermutation (ElectionConeOrbitPeriod vertices permutation fixed partition)
      (finite_orbit_period_positive (partitionRootListing vertices partition.val)
        (electionInvariantConeRootAction permutation fixed partition).symm))
    (electionInvariantConeRootAction permutation fixed partition).symm
    (finite_orbit_coordinates_vertex_commutes (partitionRootListing vertices partition.val)
      (electionInvariantConeRootAction permutation fixed partition).symm)
    (fun c => RootedConeData (PartitionFiber partition.val c) (partitionFiberRoot partition.val c))
    (electionInvariantConeInverseStep permutation fixed partition)

def electionConeCycleOrbitLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) :
    LabelIso (ElectionConeCycleSections vertices permutation fixed partition)
      (∀ orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm,
        ElectionConeOrbitFamily vertices permutation fixed partition orbit) where
  forward data orbit := ⟨fun k => data.val ⟨orbit,k⟩,fun k => data.property ⟨orbit,k⟩⟩
  backward families := ⟨fun point => (families point.fst).val point.snd,
    fun point => (families point.fst).property point.snd⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := funext (fun _ => Subtype.ext rfl)

noncomputable def electionConeOrbitProductLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) :
    LabelIso (ElectionInvariantConeFamily permutation fixed partition)
      (∀ orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm,
        ElectionConeOrbitFamily vertices permutation fixed partition orbit) :=
  (electionConeCycleReindexLabels vertices permutation fixed partition).trans
    (electionConeCycleOrbitLabels vertices permutation fixed partition)

noncomputable def electionConeOrbitFamilyListing {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm) :
    FiniteListing (ElectionConeOrbitFamily vertices permutation fixed partition orbit) :=
  equivariantSectionListing (finListing (ElectionConeOrbitPeriod vertices permutation fixed partition orbit))
    (cyclicPermutation (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)
      (finite_orbit_period_positive (partitionRootListing vertices partition.val)
        (electionInvariantConeRootAction permutation fixed partition).symm orbit))
    (fun k => ElectionConeCycleFiber vertices permutation fixed partition ⟨orbit,k⟩)
    (fun k => rootedConeDataListing
      (partitionFiberListing vertices partition.val
        ((electionConeOrbitCoordinates vertices permutation fixed partition).forward ⟨orbit,k⟩))
      (partitionFiberRoot partition.val ((electionConeOrbitCoordinates vertices permutation fixed partition).forward ⟨orbit,k⟩)))
    (fun k => electionConeCycleStep vertices permutation fixed partition ⟨orbit,k⟩)

theorem election_cone_family_ENTIRE_actual_full_orbit_product {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) :
    finiteCardinality ⟨electionInvariantConeFamilyListing vertices permutation fixed partition⟩=
      ((quotientListing (partitionRootListing vertices partition.val)
        (permutationOrbitSetoid (electionInvariantConeRootAction permutation fixed partition).symm)).elements.map
        (fun orbit => finiteCardinality ⟨electionConeOrbitFamilyListing vertices permutation fixed partition orbit⟩)).prod := by
  let indices := quotientListing (partitionRootListing vertices partition.val)
    (permutationOrbitSetoid (electionInvariantConeRootAction permutation fixed partition).symm)
  let fibers := electionConeOrbitFamilyListing vertices permutation fixed partition
  let labels := electionConeOrbitProductLabels vertices permutation fixed partition
  exact (cardinality_bijection _ ⟨generalPiListing indices fibers⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse).trans
      (cardinality_pi_general indices (fun orbit => ⟨fibers orbit⟩) ⟨generalPiListing indices fibers⟩)

/-- ENTIRE ORIGINAL fixed flat graph count, with physical partition
sum, complete actual cone-orbit products and actual fixed slot forest.
All complete fibers and final return constraints remain literal. -/
theorem election_original_flat_ENTIRE_invariant_partition_FULL_cone_orbits_SLOT_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) :
    finiteCardinality ⟨subtypeListing (validFlatGraphListing vertices h)
      (fun graph => PermutationInvariant permutation graph.val)⟩=
      ((equivariantPointedPartitionListing vertices permutation h).elements.map (fun partition : EquivariantPointedPartition permutation h =>
        (((quotientListing (partitionRootListing vertices partition.val)
          (permutationOrbitSetoid (electionInvariantConeRootAction permutation fixed partition).symm)).elements.map
            (fun orbit => finiteCardinality ⟨electionConeOrbitFamilyListing vertices permutation fixed partition orbit⟩)).prod)*
          finiteCardinality ⟨electionInvariantConeTopListing vertices permutation fixed partition⟩)).sum := by
  rw [election_original_flat_ENTIRE_invariant_partition_CONE_times_SLOT_count vertices permutation h fixed]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [election_cone_family_ENTIRE_actual_full_orbit_product vertices permutation fixed partition]

theorem election_cone_orbit_ENTIRE_actual_physical_root_step {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h)
    (point : CyclicAtlasVertex (ElectionConeOrbitPeriod vertices permutation fixed partition)) :
    ((electionConeOrbitCoordinates vertices permutation fixed partition).forward
      ((cyclicAtlasPermutation (ElectionConeOrbitPeriod vertices permutation fixed partition)
        (finite_orbit_period_positive (partitionRootListing vertices partition.val)
          (electionInvariantConeRootAction permutation fixed partition).symm)).forward point)).val=
      permutation.backward ((electionConeOrbitCoordinates vertices permutation fixed partition).forward point).val :=
  congrArg Subtype.val (finite_orbit_coordinates_vertex_commutes (partitionRootListing vertices partition.val)
    (electionInvariantConeRootAction permutation fixed partition).symm point)

noncomputable def electionOriginalConeOrbitProduct {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) : Nat :=
  ((quotientListing (partitionRootListing vertices partition.val)
    (permutationOrbitSetoid (electionInvariantConeRootAction permutation fixed partition).symm)).elements.map
      (fun orbit => finiteCardinality ⟨electionConeOrbitFamilyListing vertices permutation fixed partition orbit⟩)).prod

/-- F0 occurs ONLY as the forest on the ACTUAL pointed-cone slots.
All physical cone populations stay in the separate full orbit factor. -/
theorem election_original_flat_ENTIRE_actual_CONE_orbit_times_TRUE_SLOT_model_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) :
    finiteCardinality ⟨subtypeListing (validFlatGraphListing vertices h)
      (fun graph => PermutationInvariant permutation graph.val)⟩=
      ((equivariantPointedPartitionListing vertices permutation h).elements.map
        (fun partition : EquivariantPointedPartition permutation h =>
          electionOriginalConeOrbitProduct vertices permutation fixed partition*
            electionFocusForestFixedNumber (partitionRootListing vertices partition.val)
              (electionInvariantConeRootAction permutation fixed partition))).sum :=
  election_original_flat_ENTIRE_invariant_partition_FULL_cone_orbits_SLOT_count vertices permutation h fixed

/-- TRUE physical manuscript F coefficient, normalized only AFTER
the entire physical partition sum/full cone-orbit product/actual slot
forest count. F0 is never substituted for F in this statement. -/
theorem election_original_flat_cycle_coefficient_ENTIRE_physical_partition_CONE_orbit_SLOT_formula
    (profile : NumericCycleProfile) :
    electionOriginalFlatCycleCoefficient profile=
      ((equivariantPointedPartitionListing (optionListing (numericCycleProfileVertexListing profile))
        (protectedOptionLabels (numericCycleProfilePermutation profile)) none).elements.map
        (fun partition : EquivariantPointedPartition (protectedOptionLabels (numericCycleProfilePermutation profile)) none =>
          mkRat ((electionOriginalConeOrbitProduct (optionListing (numericCycleProfileVertexListing profile))
            (protectedOptionLabels (numericCycleProfilePermutation profile)) rfl partition*
            electionFocusForestFixedNumber
              (partitionRootListing (optionListing (numericCycleProfileVertexListing profile)) partition.val)
              (electionInvariantConeRootAction (protectedOptionLabels (numericCycleProfilePermutation profile)) rfl partition)) : Int)
            (numericCycleCentralizerFactor profile))).sum := by
  unfold electionOriginalFlatCycleCoefficient electionRootedFlatFixedNumber
  rw [election_original_flat_ENTIRE_actual_CONE_orbit_times_TRUE_SLOT_model_count
    (optionListing (numericCycleProfileVertexListing profile))
    (protectedOptionLabels (numericCycleProfilePermutation profile)) none rfl,
    ←sum_map_nat_cast,sum_mk_rat_common_den _ _ (numericCycleCentralizerFactor profile)
      (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  simp only [Int.natCast_mul]

abbrev ElectionOriginalConeOrbitSubstitution (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) :=
  Sigma (fun partition : EquivariantPointedPartition permutation h =>
    (∀ orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm,
      ElectionConeOrbitFamily vertices permutation fixed partition orbit) ×
        ElectionInvariantConeTop permutation fixed partition)

/-- BOTH end-to-end maps from the WHOLE ORIGINAL fixed flat graph
to independent physical partitions, ALL full actual cone orbit stocks,
and the actual fixed slot forest. No cone or return choice is omitted. -/
noncomputable def electionOriginalFlatFixedConeOrbitLabels (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) :
    LabelIso {graph : ValidFlatGraph V h // PermutationInvariant permutation graph.val}
      (ElectionOriginalConeOrbitSubstitution vertices permutation h fixed) :=
  ((electionOriginalFlatFixedDecoratedPartitionLabels vertices permutation h fixed).trans
    (electionOriginalFixedConeSubstitutionLabels vertices permutation fixed)).trans
    (sigmaFiberwiseLabels
      (fun partition : EquivariantPointedPartition permutation h =>
        ElectionInvariantConeFamily permutation fixed partition × ElectionInvariantConeTop permutation fixed partition)
      (fun partition : EquivariantPointedPartition permutation h =>
        (∀ orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm,
          ElectionConeOrbitFamily vertices permutation fixed partition orbit) × ElectionInvariantConeTop permutation fixed partition)
      (fun partition => {
        forward data := ((electionConeOrbitProductLabels vertices permutation fixed partition).forward data.fst,data.snd)
        backward data := ((electionConeOrbitProductLabels vertices permutation fixed partition).backward data.fst,data.snd)
        left_inverse data := Prod.ext ((electionConeOrbitProductLabels vertices permutation fixed partition).left_inverse data.fst) rfl
        right_inverse data := Prod.ext ((electionConeOrbitProductLabels vertices permutation fixed partition).right_inverse data.fst) rfl }))

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

universe u
variable {V W Z : Type u}
open Classical

theorem election_flat_grammar_ENTIRE_transport_identity {h : V} (data : FlatGrammarData V h) :
    transportFlatGrammarAt (LabelIso.identity V) rfl data=data := by
  apply flat_grammar_data_ext
  · rfl
  · rw [transported_grammar_focus]
    funext v
    change Option.map id (data.focus v)=data.focus v
    cases data.focus v <;> rfl
  · rfl
  · rfl

theorem election_flat_grammar_ENTIRE_transport_comp {h : V} {j : W} {k : Z}
    (first : LabelIso V W) (second : LabelIso W Z)
    (firstRoot : first.forward h=j) (secondRoot : second.forward j=k) (data : FlatGrammarData V h) :
    transportFlatGrammarAt second secondRoot (transportFlatGrammarAt first firstRoot data)=
      transportFlatGrammarAt (first.trans second) ((congrArg second.forward firstRoot).trans secondRoot) data := by
  cases firstRoot
  cases secondRoot
  apply flat_grammar_data_ext
  · rfl
  · funext v
    change Option.map second.forward (Option.map first.forward (data.focus (first.backward (second.backward v))))=
      Option.map (fun v => second.forward (first.forward v)) (data.focus (first.backward (second.backward v)))
    exact Option.map_map _ _ _
  · rfl
  · rfl

theorem election_rooted_cone_ENTIRE_transport_identity {h : V} (vertices : FiniteListing V) (cone : RootedConeData V h) :
    electionRootedConeTransportAt (LabelIso.identity V) rfl cone=cone := by
  apply election_rooted_cone_ENTIRE_strip_bit_injective vertices
  · exact (election_rooted_cone_ENTIRE_strip_grammar_natural (LabelIso.identity V) rfl cone).trans
      (election_flat_grammar_ENTIRE_transport_identity _)
  · exact election_rooted_cone_ENTIRE_root_bit_natural (LabelIso.identity V) rfl cone

theorem election_rooted_cone_ENTIRE_transport_comp {h : V} {j : W} {k : Z}
    (target : FiniteListing Z) (first : LabelIso V W) (second : LabelIso W Z)
    (firstRoot : first.forward h=j) (secondRoot : second.forward j=k) (cone : RootedConeData V h) :
    electionRootedConeTransportAt second secondRoot (electionRootedConeTransportAt first firstRoot cone)=
      electionRootedConeTransportAt (first.trans second) ((congrArg second.forward firstRoot).trans secondRoot) cone := by
  apply election_rooted_cone_ENTIRE_strip_bit_injective target
  · exact (election_rooted_cone_ENTIRE_strip_grammar_natural second secondRoot
      (electionRootedConeTransportAt first firstRoot cone)).trans
      ((congrArg (transportFlatGrammarAt second secondRoot)
        (election_rooted_cone_ENTIRE_strip_grammar_natural first firstRoot cone)).trans
        ((election_flat_grammar_ENTIRE_transport_comp first second firstRoot secondRoot _).trans
          (election_rooted_cone_ENTIRE_strip_grammar_natural (first.trans second)
            ((congrArg second.forward firstRoot).trans secondRoot) cone).symm))
  · exact ((election_rooted_cone_ENTIRE_root_bit_natural second secondRoot
      (electionRootedConeTransportAt first firstRoot cone)).trans
      (election_rooted_cone_ENTIRE_root_bit_natural first firstRoot cone)).trans
      (election_rooted_cone_ENTIRE_root_bit_natural (first.trans second)
        ((congrArg second.forward firstRoot).trans secondRoot) cone).symm

theorem election_rooted_cone_ENTIRE_transport_labels_congr {h : V} {j : W}
    (first second : LabelIso V W) (same : first=second)
    (firstRoot : first.forward h=j) (secondRoot : second.forward h=j) (cone : RootedConeData V h) :
    electionRootedConeTransportAt first firstRoot cone=electionRootedConeTransportAt second secondRoot cone := by
  cases same
  rfl

theorem election_pointed_partition_ENTIRE_inverse_power_owner {h : V} (permutation : LabelIso V V)
    (partition : EquivariantPointedPartition permutation h) (n : Nat) (v : V) :
    partition.val.owner ((permutation.symm.power n).forward v)=
      (permutation.symm.power n).forward (partition.val.owner v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [label_power_succ_apply,label_power_succ_apply]
    exact (pointed_partition_owner_backward_commutes partition.val permutation partition.property _).trans
      (congrArg permutation.backward ih)

theorem election_cone_root_ENTIRE_inverse_power_value {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (n : Nat) (c : PartitionRoot partition.val) :
    (((electionInvariantConeRootAction permutation fixed partition).symm.power n).forward c).val=
      (permutation.symm.power n).forward c.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [label_power_succ_apply,label_power_succ_apply]
    exact congrArg permutation.backward ih

def electionConeFiberInversePower {h : V} (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) (n : Nat) (c : PartitionRoot partition.val) :
    LabelIso (PartitionFiber partition.val c)
      (PartitionFiber partition.val (((electionInvariantConeRootAction permutation fixed partition).symm.power n).forward c)) where
  forward v := ⟨(permutation.symm.power n).forward v.val,
    (election_pointed_partition_ENTIRE_inverse_power_owner permutation partition n v.val).trans
      ((congrArg (permutation.symm.power n).forward v.property).trans
        (election_cone_root_ENTIRE_inverse_power_value permutation fixed partition n c).symm)⟩
  backward v := ⟨(permutation.symm.power n).backward v.val,by
    apply label_iso_injective (permutation.symm.power n)
    exact (election_pointed_partition_ENTIRE_inverse_power_owner permutation partition n _).symm.trans
      ((congrArg partition.val.owner ((permutation.symm.power n).right_inverse v.val)).trans
        (v.property.trans (election_cone_root_ENTIRE_inverse_power_value permutation fixed partition n c)))⟩
  left_inverse v := Subtype.ext ((permutation.symm.power n).left_inverse v.val)
  right_inverse v := Subtype.ext ((permutation.symm.power n).right_inverse v.val)

theorem election_cone_fiber_ENTIRE_inverse_power_root {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (n : Nat) (c : PartitionRoot partition.val) :
    (electionConeFiberInversePower permutation fixed partition n c).forward (partitionFiberRoot partition.val c)=
      partitionFiberRoot partition.val (((electionInvariantConeRootAction permutation fixed partition).symm.power n).forward c) :=
  Subtype.ext (election_cone_root_ENTIRE_inverse_power_value permutation fixed partition n c).symm

theorem election_cone_fiber_ENTIRE_equality_root {h : V} (partition : PointedPartition V h)
    {c d : PartitionRoot partition} (same : c=d) :
    (fiberEqualityLabels (PartitionFiber partition) same).forward (partitionFiberRoot partition c)=partitionFiberRoot partition d := by
  cases same
  rfl

theorem election_rooted_cone_ENTIRE_fiber_equality {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) {c d : PartitionRoot partition} (same : c=d)
    (cone : RootedConeData (PartitionFiber partition c) (partitionFiberRoot partition c)) :
    electionRootedConeTransportAt (fiberEqualityLabels (PartitionFiber partition) same)
      (election_cone_fiber_ENTIRE_equality_root partition same) cone=same ▸ cone := by
  cases same
  exact election_rooted_cone_ENTIRE_transport_identity (partitionFiberListing vertices partition c) cone

noncomputable def electionConeOrbitBase {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm) :=
  permutationOrbitRepresentative (electionInvariantConeRootAction permutation fixed partition).symm orbit

noncomputable def electionConeOrbitChart {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm)
    (k : Fin (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)) :
    LabelIso (PartitionFiber partition.val (electionConeOrbitBase permutation fixed partition orbit))
      (PartitionFiber partition.val ((electionConeOrbitCoordinates vertices permutation fixed partition).forward ⟨orbit,k⟩)) :=
  electionConeFiberInversePower permutation fixed partition k.val (electionConeOrbitBase permutation fixed partition orbit)

noncomputable def electionConeOrbitPhysicalStep {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm)
    (k : Fin (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)) :=
  (electionConeFiberBetween permutation fixed partition.val partition.val partition.property
    ((electionConeOrbitCoordinates vertices permutation fixed partition).forward ⟨orbit,k⟩)).symm.trans
    (fiberEqualityLabels (PartitionFiber partition.val)
      (finite_orbit_coordinates_vertex_commutes (partitionRootListing vertices partition.val)
        (electionInvariantConeRootAction permutation fixed partition).symm ⟨orbit,k⟩).symm)

noncomputable def electionConeOrbitPhysicalReturn {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm) :
    LabelIso (PartitionFiber partition.val (electionConeOrbitBase permutation fixed partition orbit))
      (PartitionFiber partition.val (electionConeOrbitBase permutation fixed partition orbit)) :=
  (electionConeFiberInversePower permutation fixed partition (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)
    (electionConeOrbitBase permutation fixed partition orbit)).trans
    (fiberEqualityLabels (PartitionFiber partition.val)
      (finite_orbit_period_exact (partitionRootListing vertices partition.val)
        (electionInvariantConeRootAction permutation fixed partition).symm orbit).2.1)

theorem election_cone_orbit_ENTIRE_chart_value {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm)
    (k : Fin (ElectionConeOrbitPeriod vertices permutation fixed partition orbit))
    (v : PartitionFiber partition.val (electionConeOrbitBase permutation fixed partition orbit)) :
    ((electionConeOrbitChart vertices permutation fixed partition orbit k).forward v).val=
      (permutation.symm.power k.val).forward v.val := rfl

theorem election_cone_orbit_ENTIRE_step_value {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm)
    (k : Fin (ElectionConeOrbitPeriod vertices permutation fixed partition orbit))
    (v : PartitionFiber partition.val ((electionConeOrbitCoordinates vertices permutation fixed partition).forward ⟨orbit,k⟩)) :
    ((electionConeOrbitPhysicalStep vertices permutation fixed partition orbit k).forward v).val=permutation.backward v.val :=
  predicate_fiber_equality_value (fun (v : V) (c : PartitionRoot partition.val) => partition.val.owner v=c.val) _ _

/-- Every vertex of the actual cone, including ALL internal vertices,
is acted on by the FULL original inverse permutation to the orbit length. -/
theorem election_cone_orbit_ENTIRE_full_physical_return_value {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm)
    (v : PartitionFiber partition.val (electionConeOrbitBase permutation fixed partition orbit)) :
    ((electionConeOrbitPhysicalReturn vertices permutation fixed partition orbit).forward v).val=
      (permutation.symm.power (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)).forward v.val :=
  predicate_fiber_equality_value (fun (v : V) (c : PartitionRoot partition.val) => partition.val.owner v=c.val) _ _

theorem election_cone_orbit_ENTIRE_chart_root {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm)
    (k : Fin (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)) :
    (electionConeOrbitChart vertices permutation fixed partition orbit k).forward
      (partitionFiberRoot partition.val (electionConeOrbitBase permutation fixed partition orbit))=
    partitionFiberRoot partition.val ((electionConeOrbitCoordinates vertices permutation fixed partition).forward ⟨orbit,k⟩) :=
  election_cone_fiber_ENTIRE_inverse_power_root permutation fixed partition k.val _

theorem election_cone_orbit_ENTIRE_step_root {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm)
    (k : Fin (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)) :
    (electionConeOrbitPhysicalStep vertices permutation fixed partition orbit k).forward
      (partitionFiberRoot partition.val ((electionConeOrbitCoordinates vertices permutation fixed partition).forward ⟨orbit,k⟩))=
    partitionFiberRoot partition.val ((electionConeOrbitCoordinates vertices permutation fixed partition).forward
      ⟨orbit,(cyclicPermutation (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)
        (finite_orbit_period_positive (partitionRootListing vertices partition.val)
          (electionInvariantConeRootAction permutation fixed partition).symm orbit)).forward k⟩) := by
  let c := (electionConeOrbitCoordinates vertices permutation fixed partition).forward ⟨orbit,k⟩
  let equality := (finite_orbit_coordinates_vertex_commutes (partitionRootListing vertices partition.val)
    (electionInvariantConeRootAction permutation fixed partition).symm ⟨orbit,k⟩).symm
  exact (congrArg (fiberEqualityLabels (PartitionFiber partition.val) equality).forward
    (label_iso_backward_root (electionConeFiberBetween permutation fixed partition.val partition.val partition.property c)
      (election_cone_fiber_between_ENTIRE_root permutation fixed partition.val partition.val partition.property c))).trans
      (election_cone_fiber_ENTIRE_equality_root partition.val equality)

/-- The actual representative cone header returns under the FULL
physical return, while its other vertices may be permuted nontrivially. -/
theorem election_cone_orbit_ENTIRE_full_physical_return_header {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm) :
    (electionConeOrbitPhysicalReturn vertices permutation fixed partition orbit).forward
      (partitionFiberRoot partition.val (electionConeOrbitBase permutation fixed partition orbit))=
      partitionFiberRoot partition.val (electionConeOrbitBase permutation fixed partition orbit) := by
  let equality := (finite_orbit_period_exact (partitionRootListing vertices partition.val)
    (electionInvariantConeRootAction permutation fixed partition).symm orbit).2.1
  exact (congrArg (fiberEqualityLabels (PartitionFiber partition.val) equality).forward
    (election_cone_fiber_ENTIRE_inverse_power_root permutation fixed partition
      (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)
      (electionConeOrbitBase permutation fixed partition orbit))).trans
      (election_cone_fiber_ENTIRE_equality_root partition.val equality)

theorem election_cone_orbit_ENTIRE_chart_next {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm)
    (k : Fin (ElectionConeOrbitPeriod vertices permutation fixed partition orbit))
    (beforeLast : k.val+1<ElectionConeOrbitPeriod vertices permutation fixed partition orbit) :
    (electionConeOrbitChart vertices permutation fixed partition orbit k).trans
      (electionConeOrbitPhysicalStep vertices permutation fixed partition orbit k)=
    electionConeOrbitChart vertices permutation fixed partition orbit
      ((cyclicPermutation (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)
        (finite_orbit_period_positive (partitionRootListing vertices partition.val)
          (electionInvariantConeRootAction permutation fixed partition).symm orbit)).forward k) := by
  apply label_iso_ext
  intro v
  apply Subtype.ext
  rw [LabelIso.trans,election_cone_orbit_ENTIRE_step_value,election_cone_orbit_ENTIRE_chart_value,
    election_cone_orbit_ENTIRE_chart_value,cyclic_permutation_value,Nat.mod_eq_of_lt beforeLast,label_power_succ_apply]
  rfl

theorem election_cone_orbit_ENTIRE_chart_wrap {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm)
    (k : Fin (ElectionConeOrbitPeriod vertices permutation fixed partition orbit))
    (last : k.val+1=ElectionConeOrbitPeriod vertices permutation fixed partition orbit) :
    (electionConeOrbitChart vertices permutation fixed partition orbit k).trans
      (electionConeOrbitPhysicalStep vertices permutation fixed partition orbit k)=
      (electionConeOrbitPhysicalReturn vertices permutation fixed partition orbit).trans
        (electionConeOrbitChart vertices permutation fixed partition orbit
          ((cyclicPermutation (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)
            (finite_orbit_period_positive (partitionRootListing vertices partition.val)
              (electionInvariantConeRootAction permutation fixed partition).symm orbit)).forward k)) := by
  apply label_iso_ext
  intro v
  apply Subtype.ext
  rw [LabelIso.trans,LabelIso.trans,election_cone_orbit_ENTIRE_step_value,election_cone_orbit_ENTIRE_chart_value,
    election_cone_orbit_ENTIRE_chart_value,election_cone_orbit_ENTIRE_full_physical_return_value,
    cyclic_permutation_value,last,Nat.mod_self,label_power_zero_apply]
  change permutation.symm.forward ((permutation.symm.power k.val).forward v.val)=_
  rw [←label_power_succ_apply,last]

theorem election_cone_orbit_ENTIRE_actual_complete_cone_step {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm)
    (k : Fin (ElectionConeOrbitPeriod vertices permutation fixed partition orbit))
    (cone : ElectionConeCycleFiber vertices permutation fixed partition ⟨orbit,k⟩) :
    electionRootedConeTransportAt (electionConeOrbitPhysicalStep vertices permutation fixed partition orbit k)
      (election_cone_orbit_ENTIRE_step_root vertices permutation fixed partition orbit k) cone=
        electionConeCycleStep vertices permutation fixed partition ⟨orbit,k⟩ cone := by
  let c := (electionConeOrbitCoordinates vertices permutation fixed partition).forward ⟨orbit,k⟩
  let step := (electionConeFiberBetween permutation fixed partition.val partition.val partition.property c).symm
  let firstRoot := label_iso_backward_root
    (electionConeFiberBetween permutation fixed partition.val partition.val partition.property c)
    (election_cone_fiber_between_ENTIRE_root permutation fixed partition.val partition.val partition.property c)
  let equality := (finite_orbit_coordinates_vertex_commutes (partitionRootListing vertices partition.val)
    (electionInvariantConeRootAction permutation fixed partition).symm ⟨orbit,k⟩).symm
  let castLabels := fiberEqualityLabels (PartitionFiber partition.val) equality
  let secondRoot := election_cone_fiber_ENTIRE_equality_root partition.val equality
  exact (election_rooted_cone_ENTIRE_transport_comp (partitionFiberListing vertices partition.val _)
    step castLabels firstRoot secondRoot cone).symm.trans
      (election_rooted_cone_ENTIRE_fiber_equality vertices partition.val equality
        (electionRootedConeTransportAt step firstRoot cone))

noncomputable def electionConeOrbitChartLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm)
    (k : Fin (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)) :
    LabelIso (RootedConeData (PartitionFiber partition.val (electionConeOrbitBase permutation fixed partition orbit))
      (partitionFiberRoot partition.val (electionConeOrbitBase permutation fixed partition orbit)))
      (ElectionConeCycleFiber vertices permutation fixed partition ⟨orbit,k⟩) :=
  electionRootedConeTransportLabels
    (partitionFiberListing vertices partition.val (electionConeOrbitBase permutation fixed partition orbit))
    (partitionFiberListing vertices partition.val ((electionConeOrbitCoordinates vertices permutation fixed partition).forward ⟨orbit,k⟩))
    (electionConeOrbitChart vertices permutation fixed partition orbit k)
    (election_cone_orbit_ENTIRE_chart_root vertices permutation fixed partition orbit k)

noncomputable def electionConeOrbitStepLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm)
    (k : Fin (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)) :=
  electionRootedConeTransportLabels
    (partitionFiberListing vertices partition.val ((electionConeOrbitCoordinates vertices permutation fixed partition).forward ⟨orbit,k⟩))
    (partitionFiberListing vertices partition.val ((electionConeOrbitCoordinates vertices permutation fixed partition).forward
      ⟨orbit,(cyclicPermutation (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)
        (finite_orbit_period_positive (partitionRootListing vertices partition.val)
          (electionInvariantConeRootAction permutation fixed partition).symm orbit)).forward k⟩))
    (electionConeOrbitPhysicalStep vertices permutation fixed partition orbit k)
    (election_cone_orbit_ENTIRE_step_root vertices permutation fixed partition orbit k)

noncomputable def electionConeOrbitReturnLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm) :=
  electionRootedConeTransportLabels
    (partitionFiberListing vertices partition.val (electionConeOrbitBase permutation fixed partition orbit))
    (partitionFiberListing vertices partition.val (electionConeOrbitBase permutation fixed partition orbit))
    (electionConeOrbitPhysicalReturn vertices permutation fixed partition orbit)
    (election_cone_orbit_ENTIRE_full_physical_return_header vertices permutation fixed partition orbit)

theorem election_cone_orbit_ENTIRE_complete_chart_next {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm)
    (k : Fin (ElectionConeOrbitPeriod vertices permutation fixed partition orbit))
    (beforeLast : k.val+1<ElectionConeOrbitPeriod vertices permutation fixed partition orbit) :
    (electionConeOrbitChartLabels vertices permutation fixed partition orbit k).trans
      (electionConeOrbitStepLabels vertices permutation fixed partition orbit k)=
    electionConeOrbitChartLabels vertices permutation fixed partition orbit
      ((cyclicPermutation (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)
        (finite_orbit_period_positive (partitionRootListing vertices partition.val)
          (electionInvariantConeRootAction permutation fixed partition).symm orbit)).forward k) := by
  apply label_iso_ext
  intro cone
  exact (election_rooted_cone_ENTIRE_transport_comp (partitionFiberListing vertices partition.val _)
    (electionConeOrbitChart vertices permutation fixed partition orbit k)
    (electionConeOrbitPhysicalStep vertices permutation fixed partition orbit k)
    (election_cone_orbit_ENTIRE_chart_root vertices permutation fixed partition orbit k)
    (election_cone_orbit_ENTIRE_step_root vertices permutation fixed partition orbit k) cone).trans
      (election_rooted_cone_ENTIRE_transport_labels_congr _ _
        (election_cone_orbit_ENTIRE_chart_next vertices permutation fixed partition orbit k beforeLast) _ _ cone)

theorem election_cone_orbit_ENTIRE_complete_chart_wrap {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm)
    (k : Fin (ElectionConeOrbitPeriod vertices permutation fixed partition orbit))
    (last : k.val+1=ElectionConeOrbitPeriod vertices permutation fixed partition orbit) :
    (electionConeOrbitChartLabels vertices permutation fixed partition orbit k).trans
      (electionConeOrbitStepLabels vertices permutation fixed partition orbit k)=
      (electionConeOrbitReturnLabels vertices permutation fixed partition orbit).trans
        (electionConeOrbitChartLabels vertices permutation fixed partition orbit
          ((cyclicPermutation (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)
            (finite_orbit_period_positive (partitionRootListing vertices partition.val)
              (electionInvariantConeRootAction permutation fixed partition).symm orbit)).forward k)) := by
  apply label_iso_ext
  intro cone
  let next := (cyclicPermutation (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)
    (finite_orbit_period_positive (partitionRootListing vertices partition.val)
      (electionInvariantConeRootAction permutation fixed partition).symm orbit)).forward k
  exact (election_rooted_cone_ENTIRE_transport_comp (partitionFiberListing vertices partition.val _)
    (electionConeOrbitChart vertices permutation fixed partition orbit k)
    (electionConeOrbitPhysicalStep vertices permutation fixed partition orbit k)
    (election_cone_orbit_ENTIRE_chart_root vertices permutation fixed partition orbit k)
    (election_cone_orbit_ENTIRE_step_root vertices permutation fixed partition orbit k) cone).trans
      ((election_rooted_cone_ENTIRE_transport_labels_congr _ _
        (election_cone_orbit_ENTIRE_chart_wrap vertices permutation fixed partition orbit k last) _ _ cone).trans
        (election_rooted_cone_ENTIRE_transport_comp (partitionFiberListing vertices partition.val _)
          (electionConeOrbitPhysicalReturn vertices permutation fixed partition orbit)
          (electionConeOrbitChart vertices permutation fixed partition orbit next)
          (election_cone_orbit_ENTIRE_full_physical_return_header vertices permutation fixed partition orbit)
          (election_cone_orbit_ENTIRE_chart_root vertices permutation fixed partition orbit next) cone).symm)

abbrev ElectionCyclicTransportSequence {A : Type u} (returnMap : LabelIso A A) (period : Nat) (positive : 0<period) :=
  {sequence : Fin period → A //
    (∀ k,k.val+1<period → sequence ((cyclicPermutation period positive).forward k)=sequence k) ∧
    (∀ k,k.val+1=period → sequence ((cyclicPermutation period positive).forward k)=returnMap.forward (sequence k))}

theorem election_cyclic_transport_ENTIRE_sequence_constant {A : Type u} (returnMap : LabelIso A A)
    (period : Nat) (positive : 0<period) (sequence : ElectionCyclicTransportSequence returnMap period positive)
    (k : Fin period) : sequence.val k=sequence.val ⟨0,positive⟩ := by
  have all : ∀ n,∀ bound : n<period,sequence.val ⟨n,bound⟩=sequence.val ⟨0,positive⟩ := by
    intro n
    induction n with
    | zero => intro bound;rfl
    | succ n ih =>
      intro bound
      let previous : Fin period := ⟨n,by omega⟩
      have next : (cyclicPermutation period positive).forward previous=(⟨n+1,bound⟩ : Fin period) := by
        apply Fin.ext
        rw [cyclic_permutation_value,Nat.mod_eq_of_lt bound]
      have same := sequence.property.1 previous bound
      rw [next] at same
      exact same.trans (ih previous.isLt)
  exact all k.val k.isLt

theorem election_cyclic_transport_ENTIRE_sequence_return_fixed {A : Type u} (returnMap : LabelIso A A)
    (period : Nat) (positive : 0<period) (sequence : ElectionCyclicTransportSequence returnMap period positive) :
    returnMap.forward (sequence.val ⟨0,positive⟩)=sequence.val ⟨0,positive⟩ := by
  let last : Fin period := ⟨period-1,by omega⟩
  have final : last.val+1=period := by dsimp [last];omega
  have next : (cyclicPermutation period positive).forward last=(⟨0,positive⟩ : Fin period) := by
    apply Fin.ext
    rw [cyclic_permutation_value,final,Nat.mod_self]
  have wrap := sequence.property.2 last final
  rw [next,election_cyclic_transport_ENTIRE_sequence_constant returnMap period positive sequence last] at wrap
  exact wrap.symm

def electionCyclicTransportFixedLabels {A : Type u} (returnMap : LabelIso A A) (period : Nat) (positive : 0<period) :
    LabelIso (ElectionCyclicTransportSequence returnMap period positive) {a : A // returnMap.forward a=a} where
  forward sequence := ⟨sequence.val ⟨0,positive⟩,
    election_cyclic_transport_ENTIRE_sequence_return_fixed returnMap period positive sequence⟩
  backward fixed := ⟨fun _ => fixed.val,(fun _ _ => rfl),(fun _ _ => fixed.property.symm)⟩
  left_inverse sequence := by
    apply Subtype.ext
    funext k
    exact (election_cyclic_transport_ENTIRE_sequence_constant returnMap period positive sequence k).symm
  right_inverse _ := rfl

/-- Generic finite chart calculation, used below ONLY after its
ordinary/wrap laws are proved for the ACTUAL physical cone return. -/
def electionCyclicChartMonodromyLabels {A : Type u} (period : Nat) (positive : 0<period)
    (fiber : Fin period → Type u) (charts : ∀ k,LabelIso A (fiber k))
    (steps : ∀ k,LabelIso (fiber k) (fiber ((cyclicPermutation period positive).forward k)))
    (returnMap : LabelIso A A)
    (ordinary : ∀ k,k.val+1<period → (charts k).trans (steps k)=charts ((cyclicPermutation period positive).forward k))
    (wrap : ∀ k,k.val+1=period → (charts k).trans (steps k)=returnMap.trans (charts ((cyclicPermutation period positive).forward k))) :
    LabelIso (EquivariantSection (cyclicPermutation period positive) fiber (fun k => (steps k).forward))
      {a : A // returnMap.forward a=a} := by
  let aligned : LabelIso
      (EquivariantSection (cyclicPermutation period positive) fiber (fun k => (steps k).forward))
      (ElectionCyclicTransportSequence returnMap period positive) := {
    forward family := by
      let sequence := fun k => (charts k).backward (family.val k)
      have back k : (charts k).forward (sequence k)=family.val k := (charts k).right_inverse (family.val k)
      refine ⟨sequence,?_,?_⟩
      · intro k beforeLast
        let next := (cyclicPermutation period positive).forward k
        apply label_iso_injective (charts next)
        calc
          (charts next).forward (sequence next)=family.val next := back next
          _=(steps k).forward (family.val k) := (family.property k).symm
          _=(steps k).forward ((charts k).forward (sequence k)) := congrArg (steps k).forward (back k).symm
          _=(charts next).forward (sequence k) := congrArg (fun labels => labels.forward (sequence k)) (ordinary k beforeLast)
      · intro k last
        let next := (cyclicPermutation period positive).forward k
        apply label_iso_injective (charts next)
        calc
          (charts next).forward (sequence next)=family.val next := back next
          _=(steps k).forward (family.val k) := (family.property k).symm
          _=(steps k).forward ((charts k).forward (sequence k)) := congrArg (steps k).forward (back k).symm
          _=(charts next).forward (returnMap.forward (sequence k)) :=
            congrArg (fun labels => labels.forward (sequence k)) (wrap k last)
    backward sequence := by
      refine ⟨fun k => (charts k).forward (sequence.val k),?_⟩
      intro k
      by_cases beforeLast : k.val+1<period
      · exact (congrArg (fun labels => labels.forward (sequence.val k)) (ordinary k beforeLast)).trans
          (congrArg (charts ((cyclicPermutation period positive).forward k)).forward (sequence.property.1 k beforeLast).symm)
      · have last : k.val+1=period := by have bound := k.isLt;omega
        exact (congrArg (fun labels => labels.forward (sequence.val k)) (wrap k last)).trans
          (congrArg (charts ((cyclicPermutation period positive).forward k)).forward (sequence.property.2 k last).symm)
    left_inverse family := by
      apply Subtype.ext
      funext k
      exact (charts k).right_inverse (family.val k)
    right_inverse sequence := by
      apply Subtype.ext
      funext k
      exact (charts k).left_inverse (sequence.val k) }
  exact aligned.trans (electionCyclicTransportFixedLabels returnMap period positive)

noncomputable def electionConeOrbitPhysicalFamilyLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm) :
    LabelIso (ElectionConeOrbitFamily vertices permutation fixed partition orbit)
      (EquivariantSection
        (cyclicPermutation (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)
          (finite_orbit_period_positive (partitionRootListing vertices partition.val)
            (electionInvariantConeRootAction permutation fixed partition).symm orbit))
        (fun k => ElectionConeCycleFiber vertices permutation fixed partition ⟨orbit,k⟩)
        (fun k => (electionConeOrbitStepLabels vertices permutation fixed partition orbit k).forward)) where
  forward family := ⟨family.val,fun k =>
    (election_cone_orbit_ENTIRE_actual_complete_cone_step vertices permutation fixed partition orbit k (family.val k)).trans
      (family.property k)⟩
  backward family := ⟨family.val,fun k =>
    (election_cone_orbit_ENTIRE_actual_complete_cone_step vertices permutation fixed partition orbit k (family.val k)).symm.trans
      (family.property k)⟩
  left_inverse _family := Subtype.ext rfl
  right_inverse _family := Subtype.ext rfl

/-- BOTH maps identify one COMPLETE actual cone-orbit family with
ONE ENTIRE rooted cone fixed by the ACTUAL physical full-return
permutation. Header, all internal assemblies and root escape bit remain. -/
noncomputable def electionConeOrbitMonodromyLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm) :
    LabelIso (ElectionConeOrbitFamily vertices permutation fixed partition orbit)
      (ElectionFixedRootedCone (electionConeOrbitPhysicalReturn vertices permutation fixed partition orbit)
        (election_cone_orbit_ENTIRE_full_physical_return_header vertices permutation fixed partition orbit)) :=
  (electionConeOrbitPhysicalFamilyLabels vertices permutation fixed partition orbit).trans
    (electionCyclicChartMonodromyLabels (ElectionConeOrbitPeriod vertices permutation fixed partition orbit)
      (finite_orbit_period_positive (partitionRootListing vertices partition.val)
        (electionInvariantConeRootAction permutation fixed partition).symm orbit)
      (fun k => ElectionConeCycleFiber vertices permutation fixed partition ⟨orbit,k⟩)
      (electionConeOrbitChartLabels vertices permutation fixed partition orbit)
      (electionConeOrbitStepLabels vertices permutation fixed partition orbit)
      (electionConeOrbitReturnLabels vertices permutation fixed partition orbit)
      (election_cone_orbit_ENTIRE_complete_chart_next vertices permutation fixed partition orbit)
      (election_cone_orbit_ENTIRE_complete_chart_wrap vertices permutation fixed partition orbit))

noncomputable def electionConeOrbitReturnFixedListing {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm) :=
  electionFixedRootedConeListing
    (partitionFiberListing vertices partition.val (electionConeOrbitBase permutation fixed partition orbit))
    (electionConeOrbitPhysicalReturn vertices permutation fixed partition orbit)
    (partitionFiberRoot partition.val (electionConeOrbitBase permutation fixed partition orbit))
    (election_cone_orbit_ENTIRE_full_physical_return_header vertices permutation fixed partition orbit)

theorem election_cone_orbit_ENTIRE_original_FULL_return_count {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h) (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm) :
    finiteCardinality ⟨electionConeOrbitFamilyListing vertices permutation fixed partition orbit⟩=
      finiteCardinality ⟨electionConeOrbitReturnFixedListing vertices permutation fixed partition orbit⟩ := by
  let labels := electionConeOrbitMonodromyLabels vertices permutation fixed partition orbit
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

noncomputable def electionOriginalConeFullReturnProduct {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) : Nat :=
  ((quotientListing (partitionRootListing vertices partition.val)
    (permutationOrbitSetoid (electionInvariantConeRootAction permutation fixed partition).symm)).elements.map
      (fun orbit => finiteCardinality ⟨electionConeOrbitReturnFixedListing vertices permutation fixed partition orbit⟩)).prod

theorem election_cone_family_ENTIRE_ALL_actual_FULL_return_product {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h=h)
    (partition : EquivariantPointedPartition permutation h) :
    electionOriginalConeOrbitProduct vertices permutation fixed partition=
      electionOriginalConeFullReturnProduct vertices permutation fixed partition := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_cone_orbit_ENTIRE_original_FULL_return_count vertices permutation fixed partition orbit

/-- WHOLE ORIGINAL fixed flat graph count, over all invariant physical
partitions, one ENTIRE cone fixed by each ACTUAL full physical return,
and the fixed forest on the actual cone slots. No abstract monodromy
map, scalar return factor or pointwise child fixation is substituted. -/
theorem election_original_flat_ENTIRE_physical_partition_FULL_RETURN_cones_TRUE_SLOT_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) :
    finiteCardinality ⟨subtypeListing (validFlatGraphListing vertices h)
      (fun graph => PermutationInvariant permutation graph.val)⟩=
      ((equivariantPointedPartitionListing vertices permutation h).elements.map
        (fun partition : EquivariantPointedPartition permutation h =>
          electionOriginalConeFullReturnProduct vertices permutation fixed partition*
            electionFocusForestFixedNumber (partitionRootListing vertices partition.val)
              (electionInvariantConeRootAction permutation fixed partition))).sum := by
  rw [election_original_flat_ENTIRE_actual_CONE_orbit_times_TRUE_SLOT_model_count vertices permutation h fixed]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [election_cone_family_ENTIRE_ALL_actual_FULL_return_product vertices permutation fixed partition]

/-- True FULL physical F, normalized after the complete original
partition sum and ACTUAL cone return product. F0 remains the actual
slot forest and all physical G-cone populations remain separate. -/
theorem election_original_flat_cycle_coefficient_ENTIRE_physical_FULL_RETURN_cone_SLOT_formula
    (profile : NumericCycleProfile) :
    electionOriginalFlatCycleCoefficient profile=
      ((equivariantPointedPartitionListing (optionListing (numericCycleProfileVertexListing profile))
        (protectedOptionLabels (numericCycleProfilePermutation profile)) none).elements.map
        (fun partition : EquivariantPointedPartition (protectedOptionLabels (numericCycleProfilePermutation profile)) none =>
          mkRat ((electionOriginalConeFullReturnProduct (optionListing (numericCycleProfileVertexListing profile))
            (protectedOptionLabels (numericCycleProfilePermutation profile)) rfl partition*
            electionFocusForestFixedNumber
              (partitionRootListing (optionListing (numericCycleProfileVertexListing profile)) partition.val)
              (electionInvariantConeRootAction (protectedOptionLabels (numericCycleProfilePermutation profile)) rfl partition)) : Int)
            (numericCycleCentralizerFactor profile))).sum := by
  unfold electionOriginalFlatCycleCoefficient electionRootedFlatFixedNumber
  rw [election_original_flat_ENTIRE_physical_partition_FULL_RETURN_cones_TRUE_SLOT_count
    (optionListing (numericCycleProfileVertexListing profile))
    (protectedOptionLabels (numericCycleProfilePermutation profile)) none rfl,
    ←sum_map_nat_cast,sum_mk_rat_common_den _ _ (numericCycleCentralizerFactor profile)
      (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  simp only [Int.natCast_mul]

abbrev ElectionOriginalFullReturnConeSubstitution (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h=h) :=
  Sigma (fun partition : EquivariantPointedPartition permutation h =>
    (∀ orbit : PermutationOrbit (electionInvariantConeRootAction permutation fixed partition).symm,
      ElectionFixedRootedCone (electionConeOrbitPhysicalReturn vertices permutation fixed partition orbit)
        (election_cone_orbit_ENTIRE_full_physical_return_header vertices permutation fixed partition orbit)) ×
        ElectionInvariantConeTop permutation fixed partition)

end ReducibleFlow.Formal
