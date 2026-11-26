module
public import SelfcoreWholeOriginalTerminalListingRecovery
public import NumericMultinomialWeights
public import LevelReturnShooterCoordinates
public import LevelNamedReturnCoordinateTables
public import FiniteWeightedObservationExt
public import LevelReducedReturnNativeTables
public import TowerOriginalIndependentPhysicalGraftPart07
import all TowerOriginalIndependentPhysicalGraftPart07

@[expose] public section

/-! FR465: ENTIRE original graph and all-fuel native census over ALL distinct
numeric physical profiles, with both naming divisions and reference independence.
Returned-node routed recurrence and SOURCE/cache/PROGRAM remain open. -/

set_option autoImplicit false


/-! FR548: complete all-sibling source census and exact ordered-children DP quotient. -/

set_option autoImplicit false

namespace ReducibleFlow.Formal
open Classical
universe u w z

section RefinedCompletePhysicalSiblings
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (depth : Nat)
variable (tag : ∀ q (fat : MarkedTowerPhysicalCellFat frame q),
  MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Fin (depth+1))

noncomputable def markedTowerFiniteRefinedALLChildSourceSignature
    (sources : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q.val q.property depth //
        source.val.2=tag q.val q.property}) : MarkedTowerRefinedSourceSignature :=
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let slots := listingLabelIso roster
  markedTowerRefinedChildrenSiblingSignature depth roster.elements.length (fun i =>
    let q := slots.backward i
    markedTowerFiniteRefinedChildCompleteSourceSignature fuel vertices frame marks ret outer children
      q.val q.property depth (tag q.val q.property) (sources q)) (markedTowerRefinedChildrenZero depth)

/-- The literal simultaneous complete-signature contraction counts the
ENTIRE independent source-column stock across EVERY actual sibling slot.
All marked strata, ordered open bins and settled words are merged. -/
theorem marked_tower_finite_refined_ALL_siblings_ENTIRE_complete_source_stock
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteRefinedALLChildSourceDictionary fuel vertices frame marks ret outer children depth tag) consume=
      ((markedTowerFiniteALLChildFixedTagSourcesListing fuel vertices frame marks ret outer children depth
        (fun q => tag q.val q.property)).elements.map
        (fun sources => consume (markedTowerFiniteRefinedALLChildSourceSignature
          fuel vertices frame marks ret outer children depth tag sources))).sum := by
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let slots := listingLabelIso roster
  let S := fun q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} =>
    {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q.val q.property depth //
      source.val.2=tag q.val q.property}
  let stocks := fun q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} => markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children
    q.val q.property depth (tag q.val q.property)
  let key := fun q (source : S q) => markedTowerFiniteRefinedChildCompleteSourceSignature fuel vertices frame marks ret outer children
    q.val q.property depth (tag q.val q.property) source
  have counted := marked_tower_refined_children_siblings_ENTIRE_independent_product depth roster.elements.length
    (fun i => S (slots.backward i)) (fun i => stocks (slots.backward i))
    (fun i => key (slots.backward i)) _
    (fun i => marked_tower_finite_refined_ENTIRE_complete_child_source_consumer
      fuel vertices frame marks ret outer children (slots.backward i).val (slots.backward i).property
        depth (tag (slots.backward i).val (slots.backward i).property))
    (markedTowerRefinedChildrenZero depth) consume
  let labels := dependentPiReindexLabels slots.symm S
  have reindex := weighted_sum_relabel_integer
    (generalPiListing roster stocks)
    (generalPiListing (finListing roster.elements.length) (fun i => stocks (slots.backward i))) labels
    (fun sources => consume (markedTowerFiniteRefinedALLChildSourceSignature
      fuel vertices frame marks ret outer children depth tag sources))
    (fun sources => consume (markedTowerRefinedChildrenSiblingSignature depth roster.elements.length
      (fun i => key (slots.backward i) (sources i)) (markedTowerRefinedChildrenZero depth))) (fun _ => rfl)
  exact counted.trans reindex.symm

theorem marked_tower_finite_refined_ALL_siblings_ENTIRE_complete_source_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup
      (markedTowerFiniteRefinedALLChildSourceDictionary fuel vertices frame marks ret outer children depth tag) wanted=
      (finiteCardinality ⟨subtypeListing
        (markedTowerFiniteALLChildFixedTagSourcesListing fuel vertices frame marks ret outer children depth
        (fun q => tag q.val q.property))
        (fun sources => markedTowerFiniteRefinedALLChildSourceSignature
          fuel vertices frame marks ret outer children depth tag sources=wanted)⟩ : Int) := by
  exact (marked_tower_finite_refined_ALL_siblings_ENTIRE_complete_source_stock
    fuel vertices frame marks ret outer children depth tag (fun key => if key=wanted then 1 else 0)).trans
      (finite_listing_indicator_count_integer _ _)

end RefinedCompletePhysicalSiblings

section RefinedChildrenActualPhysicalRow
variable {C : Type u} {F M : Type}
variable (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (depth : Nat)
variable (tag : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Fin (depth+1))

/-- The DP's label factor times its actual complete child_options branch
counts independent remaining-pool label allocations AND independent physical
source columns. Its output is precisely the DP's whole state update. -/
theorem marked_tower_finite_refined_children_row_ENTIRE_label_source_census
    (free : FiniteListing F) (marked : FiniteListing M) (row : MarkedTowerNumericChildRow)
    (size : Nat) (acc : MarkedTowerRefinedSourceSignature)
    (consume : MarkedTowerRefinedChildrenState → Int) :
    (markedTowerRefinedChildrenLabelFactor free.elements.length marked.elements.length row : Int)*
      weightedTableObservation (markedTowerRefinedChildOptionAt
        (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q).elements.length depth
        (levelActualReturnShot outer.val (ret.map frame.owner) q)
        (markedTowerFiniteRefinedChildInputSignature fuel vertices frame marks children q fat depth tag))
        (fun added => consume (markedTowerRefinedChildrenAdvance depth row
          (size,marked.elements.length,free.elements.length,acc) added))=
      ((productListing (markedTowerRefinedChildrenLabelChoicesListing free marked row)
        (markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children q fat depth tag)).elements.map
          (fun choices => consume (markedTowerRefinedChildrenAdvance depth row
            (size,marked.elements.length,free.elements.length,acc)
            (markedTowerFiniteRefinedChildCompleteSourceSignature
              fuel vertices frame marks ret outer children q fat depth tag choices.2)))).sum := by
  rw [marked_tower_finite_refined_ENTIRE_complete_child_source_consumer]
  exact marked_tower_refined_children_ENTIRE_label_source_product free marked row _ _

/-- Forgetting complete degree signatures recovers the already proved
simultaneous scalar source count, with every native return guard retained. -/
theorem marked_tower_finite_refined_ALL_siblings_ENTIRE_scalar_refinement
    (tags : MarkedTowerFiniteALLChildShooterTags fuel vertices frame marks children depth) :
    weightedTableObservation
      (markedTowerFiniteRefinedALLChildSourceDictionary fuel vertices frame marks ret outer children depth
        (fun q fat => tags ⟨q,fat⟩)) (fun _ => 1)=
      markedTowerFiniteALLChildFixedTagScalarProduct fuel vertices frame marks ret outer children depth tags := by
  rw [marked_tower_finite_refined_ALL_siblings_ENTIRE_complete_source_stock,finite_listing_ones_integer]
  exact (marked_tower_finite_ENTIRE_ALL_child_fixed_tag_source_inverse_and_scalar_product
    fuel vertices frame marks ret outer children depth tags).2.2

end RefinedChildrenActualPhysicalRow

section RefinedCompleteALLTagRoutes
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (depth : Nat)

/-- All complete sibling source signatures over every independent minimum
exit tag choice. No supplied histogram or recursive grammar restricts it. -/
noncomputable def markedTowerFiniteRefinedALLRoutedChildrenDictionary :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce
    ((markedTowerFiniteALLChildShooterTagsListing fuel vertices frame marks children depth).elements.flatMap
      (fun tags => markedTowerFiniteRefinedALLChildSourceDictionary fuel vertices frame marks ret outer children depth
        (fun q fat => tags ⟨q,fat⟩)))

noncomputable def markedTowerFiniteRefinedRoutedChildrenSignature
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    MarkedTowerRefinedSourceSignature :=
  let tags := markedTowerFiniteRoutedCellsShooterTags fuel vertices frame marks ret outer children depth cells
  let sources := (markedTowerFiniteFixedALLChildTagCellsLabels
    fuel vertices frame marks ret outer children depth tags).forward ⟨cells,rfl⟩
  markedTowerFiniteRefinedALLChildSourceSignature fuel vertices frame marks ret outer children depth
    (fun q fat => tags ⟨q,fat⟩) sources

/-- The whole tagged sibling contraction is the COMPLETE genuine routed
source stock, including its singleton columns. Fixed-tag fibers are joined
through BOTH existing cell/source inverse maps, rather than assumed. -/
theorem marked_tower_finite_refined_ALL_routed_children_ENTIRE_source_stock
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteRefinedALLRoutedChildrenDictionary fuel vertices frame marks ret outer children depth) consume=
      ((markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children).elements.map
        (fun cells => consume (markedTowerFiniteRefinedRoutedChildrenSignature
          fuel vertices frame marks ret outer children depth cells))).sum := by
  let tags := markedTowerFiniteALLChildShooterTagsListing fuel vertices frame marks children depth
  let fibers := markedTowerFiniteFixedALLChildTagCellsListing fuel vertices frame marks ret outer children depth
  have grouped := weighted_sum_relabel_integer
    (markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children)
    (sigmaListing tags fibers)
    (markedTowerFiniteRoutedCellsTagPartitionLabels fuel vertices frame marks ret outer children depth)
    (fun cells => consume (markedTowerFiniteRefinedRoutedChildrenSignature fuel vertices frame marks ret outer children depth cells))
    (fun data => consume (markedTowerFiniteRefinedALLChildSourceSignature fuel vertices frame marks ret outer children depth
      (fun q fat => data.fst ⟨q,fat⟩)
      ((markedTowerFiniteFixedALLChildTagCellsLabels fuel vertices frame marks ret outer children depth data.fst).forward data.snd)))
    (fun _ => rfl)
  rw [weighted_sigma_sum_integer] at grouped
  rw [markedTowerFiniteRefinedALLRoutedChildrenDictionary,weighted_table_coalesce_observation]
  change (_ : List Int).sum=_
  rw [flat_map_weight_sum_integer]
  refine (congrArg List.sum (List.map_congr_left (fun tag _ => ?_))).trans grouped.symm
  change weightedTableObservation
    (markedTowerFiniteRefinedALLChildSourceDictionary fuel vertices frame marks ret outer children depth
      (fun q fat => tag ⟨q,fat⟩)) consume=_
  rw [marked_tower_finite_refined_ALL_siblings_ENTIRE_complete_source_stock]
  let labels := markedTowerFiniteFixedALLChildTagCellsLabels fuel vertices frame marks ret outer children depth tag
  exact (weighted_sum_relabel_integer (fibers tag)
    (markedTowerFiniteALLChildFixedTagSourcesListing fuel vertices frame marks ret outer children depth tag) labels
    (fun cells => consume (markedTowerFiniteRefinedALLChildSourceSignature fuel vertices frame marks ret outer children depth
      (fun q fat => tag ⟨q,fat⟩) (labels.forward cells)))
    (fun sources => consume (markedTowerFiniteRefinedALLChildSourceSignature fuel vertices frame marks ret outer children depth
      (fun q fat => tag ⟨q,fat⟩) sources)) (fun _ => rfl)).symm

theorem marked_tower_finite_refined_ALL_routed_children_ENTIRE_source_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup
      (markedTowerFiniteRefinedALLRoutedChildrenDictionary fuel vertices frame marks ret outer children depth) wanted=
      (finiteCardinality ⟨subtypeListing
        (markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children)
        (fun cells => markedTowerFiniteRefinedRoutedChildrenSignature
          fuel vertices frame marks ret outer children depth cells=wanted)⟩ : Int) := by
  exact (marked_tower_finite_refined_ALL_routed_children_ENTIRE_source_stock
    fuel vertices frame marks ret outer children depth (fun key => if key=wanted then 1 else 0)).trans
      (finite_listing_indicator_count_integer _ _)

end RefinedCompleteALLTagRoutes

end ReducibleFlow.Formal


/-! FR549: whole physical child-stratum census with actual assembled-parent degrees. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u w z

/-- Direct census over the entire list of sibling strata, without a sequential
state or dictionary. Each ancestor bin retains its original index. -/
def markedTowerRefinedChildrenDirectCensus (depth : Nat)
    (keys : List MarkedTowerRefinedSourceSignature) : MarkedTowerRefinedSourceSignature :=
  ((List.range depth).map (fun i => (keys.map (fun key => key.1.getD i 0)).sum),
   (List.range depth).map (fun i => sortedMassList (keys.flatMap (fun key => key.2.1.getD i []))),
   sortedMassList (keys.flatMap (fun key => key.2.2)))

theorem marked_tower_refined_children_direct_ENTIRE_empty (depth : Nat) :
    markedTowerRefinedChildrenDirectCensus depth []=markedTowerRefinedChildrenZero depth := by
  simp [markedTowerRefinedChildrenDirectCensus,markedTowerRefinedChildrenZero,sortedMassList,List.map_const']

theorem marked_tower_refined_children_direct_ENTIRE_append (depth : Nat)
    (keys : List MarkedTowerRefinedSourceSignature) (added : MarkedTowerRefinedSourceSignature) :
    markedTowerRefinedChildrenMerge depth (markedTowerRefinedChildrenDirectCensus depth keys) added=
      markedTowerRefinedChildrenDirectCensus depth (keys++[added]) := by
  apply Prod.ext
  · apply List.map_congr_left
    intro i member
    have bound := List.mem_range.mp member
    simp only [markedTowerRefinedChildrenDirectCensus,
      List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range bound,Option.map_some,Option.getD_some,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
  · apply Prod.ext
    · apply List.map_congr_left
      intro i member
      have bound := List.mem_range.mp member
      simp only [markedTowerRefinedChildrenDirectCensus,
        List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range bound,Option.map_some,Option.getD_some,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        marked_tower_refined_degree_lift_ENTIRE_sort_left]
    · simp only [markedTowerRefinedChildrenMerge,markedTowerRefinedChildrenDirectCensus,
        List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        marked_tower_refined_degree_lift_ENTIRE_sort_left]

/-- The actual sequential sibling merge is exactly the direct whole-stock
census, including the zero-sibling boundary and empty bins. -/
theorem marked_tower_refined_children_siblings_ENTIRE_direct_census (depth n : Nat)
    (keys : Fin n → MarkedTowerRefinedSourceSignature)
    (prior : List MarkedTowerRefinedSourceSignature) :
    markedTowerRefinedChildrenSiblingSignature depth n keys
      (markedTowerRefinedChildrenDirectCensus depth prior)=
      markedTowerRefinedChildrenDirectCensus depth
        (prior++(finListing n).elements.map keys) := by
  induction n generalizing prior with
  | zero => simp [markedTowerRefinedChildrenSiblingSignature,finListing,List.finRange]
  | succ n ih =>
    rw [markedTowerRefinedChildrenSiblingSignature,marked_tower_refined_children_direct_ENTIRE_append,ih]
    simp [finListing,List.finRange_succ,List.map_map,Function.comp_def,List.append_assoc]

section RefinedPhysicalFamily
variable {Q : Type w} {V : Q → Type u} (quotients : FiniteListing Q)
variable (vertices : ∀ q,FiniteListing (V q)) (selected : ∀ q,V q → Prop)

/-- Both disjoint-family maps retain the actual child slot and vertex. -/
noncomputable def markedTowerRefinedPhysicalFamilyLabels :
    LabelIso {a : Sigma V // selected a.fst a.snd}
      (Sigma (fun q : Q => {v : V q // selected q v})) where
  forward a := ⟨a.val.fst,⟨a.val.snd,a.property⟩⟩
  backward a := ⟨⟨a.fst,a.snd.val⟩,a.snd.property⟩
  left_inverse := by intro a; rfl
  right_inverse := by intro a; rfl

theorem marked_tower_refined_physical_family_ENTIRE_count :
    (subtypeListing (sigmaListing quotients vertices) (fun a => selected a.fst a.snd)).elements.length=
      (quotients.elements.map (fun q => (subtypeListing (vertices q) (selected q)).elements.length)).sum := by
  let labels := markedTowerRefinedPhysicalFamilyLabels selected
  exact (bijection_listing_length _
    (sigmaListing quotients (fun q => subtypeListing (vertices q) (selected q)))
      labels.forward labels.backward labels.left_inverse labels.right_inverse).trans (listSigma_length _ _)

theorem marked_tower_refined_physical_family_ENTIRE_degree_word (degree : ∀ q,V q → Nat) :
    ((subtypeListing (sigmaListing quotients vertices) (fun a => selected a.fst a.snd)).elements.map
      (fun a => degree a.val.fst a.val.snd)).Perm
      (quotients.elements.flatMap (fun q =>
        (subtypeListing (vertices q) (selected q)).elements.map (fun a => degree q a.val))) := by
  let labels := markedTowerRefinedPhysicalFamilyLabels selected
  have perm := (label_iso_listing_permutation
    (subtypeListing (sigmaListing quotients vertices) (fun a => selected a.fst a.snd))
    (sigmaListing quotients (fun q => subtypeListing (vertices q) (selected q))) labels).map
      (fun a => degree a.fst a.snd.val)
  simpa only [List.map_map,Function.comp_def,labels,markedTowerRefinedPhysicalFamilyLabels,
    sigmaListing,listSigma,List.map_flatMap] using perm

end RefinedPhysicalFamily

theorem marked_tower_refined_physical_stratum_ENTIRE_hard_coordinate
    {V : Type u} (depth : Nat) (marks shoot : V → Prop)
    (tag : {v : V // shoot v} → Fin (depth+1)) (vertices : FiniteListing V)
    (degree : V → Nat) (i : Nat) (bound : i<depth) :
    (markedTowerRefinedPhysicalStratumSignature marks shoot tag vertices degree).1.getD i 0=
      (subtypeListing vertices (fun v => marks v ∧ ∃ hit : shoot v,
        tag ⟨v,hit⟩=(⟨i,bound⟩ : Fin depth).castSucc)).elements.length := by
  have coord : (List.finRange depth)[i]' (by simpa using bound)=(⟨i,bound⟩ : Fin depth) := by
    simpa only [Fin.cast] using List.getElem_finRange (n:=depth) (i:=i) (by simpa using bound)
  simp only [markedTowerRefinedPhysicalStratumSignature,finListing,List.getD_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_eq_getElem (by simpa using bound : i<(List.finRange depth).length),
    Option.map_some,Option.getD_some]
  exact congrArg (fun j : Fin depth => (subtypeListing vertices
    (fun v => marks v ∧ ∃ hit : shoot v,tag ⟨v,hit⟩=j.castSucc)).elements.length) coord

theorem marked_tower_refined_physical_stratum_ENTIRE_open_coordinate
    {V : Type u} (depth : Nat) (marks shoot : V → Prop)
    (tag : {v : V // shoot v} → Fin (depth+1)) (vertices : FiniteListing V)
    (degree : V → Nat) (i : Nat) (bound : i<depth) :
    (markedTowerRefinedPhysicalStratumSignature marks shoot tag vertices degree).2.1.getD i []=
      sortedMassList ((subtypeListing vertices (fun v => ¬marks v ∧ ∃ hit : shoot v,
        tag ⟨v,hit⟩=(⟨i,bound⟩ : Fin depth).castSucc)).elements.map (fun a => degree a.val)) := by
  have coord : (List.finRange depth)[i]' (by simpa using bound)=(⟨i,bound⟩ : Fin depth) := by
    simpa only [Fin.cast] using List.getElem_finRange (n:=depth) (i:=i) (by simpa using bound)
  simp only [markedTowerRefinedPhysicalStratumSignature,finListing,List.getD_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_eq_getElem (by simpa using bound : i<(List.finRange depth).length),
    Option.map_some,Option.getD_some]
  exact congrArg (fun j : Fin depth => sortedMassList ((subtypeListing vertices
    (fun v => ¬marks v ∧ ∃ hit : shoot v,tag ⟨v,hit⟩=j.castSucc)).elements.map (fun a => degree a.val))) coord

/-- Sorting each disjoint cell before their union preserves the entire
physical degree multiset; cell boundaries supply no multiplicity. -/
theorem marked_tower_refined_physical_ENTIRE_sorted_union
    {Q : Type w} (qs : List Q) (word : Q → List Nat) :
    sortedMassList (qs.flatMap (fun q => sortedMassList (word q)))=
      sortedMassList (qs.flatMap word) := by
  apply sorted_mass_permutation_equal
  induction qs with
  | nil => exact List.Perm.refl _
  | cons q qs ih => exact (sorted_mass_list_permutation (word q)).append ih

/-- Every coordinate is the direct census on the ENTIRE physical disjoint
child pool. Sorting inside cells does not alter any whole-pool degree bin. -/
theorem marked_tower_refined_physical_stratum_ENTIRE_family
    {Q : Type w} {V : Q → Type u} (depth : Nat)
    (quotients : FiniteListing Q) (vertices : ∀ q,FiniteListing (V q))
    (marks shoot : ∀ q,V q → Prop) (tag : ∀ q,{v : V q // shoot q v} → Fin (depth+1))
    (degree : ∀ q,V q → Nat) :
    markedTowerRefinedChildrenDirectCensus depth (quotients.elements.map (fun q =>
      markedTowerRefinedPhysicalStratumSignature (marks q) (shoot q) (tag q) (vertices q) (degree q)))=
      markedTowerRefinedPhysicalStratumSignature (fun a : Sigma V => marks a.fst a.snd)
        (fun a => shoot a.fst a.snd) (fun a => tag a.val.fst ⟨a.val.snd,a.property⟩)
        (sigmaListing quotients vertices) (fun a => degree a.fst a.snd) := by
  have hard (q : Q) (i : Nat) (bound : i<depth) :=
    marked_tower_refined_physical_stratum_ENTIRE_hard_coordinate depth (marks q) (shoot q)
      (tag q) (vertices q) (degree q) i bound
  have opened (q : Q) (i : Nat) (bound : i<depth) :=
    marked_tower_refined_physical_stratum_ENTIRE_open_coordinate depth (marks q) (shoot q)
      (tag q) (vertices q) (degree q) i bound
  simp only [markedTowerRefinedPhysicalStratumSignature,finListing] at hard opened
  apply Prod.ext
  · apply List.ext_getElem
    · simp [markedTowerRefinedChildrenDirectCensus,markedTowerRefinedPhysicalStratumSignature,finListing]
    · intro i hi hj
      have bound : i<depth := by simpa [markedTowerRefinedChildrenDirectCensus] using hi
      have coord : (List.finRange depth)[i]' (by simpa using bound)=(⟨i,bound⟩ : Fin depth) := by
        simpa only [Fin.cast] using List.getElem_finRange (n:=depth) (i:=i) (by simpa using bound)
      simp only [markedTowerRefinedChildrenDirectCensus,markedTowerRefinedPhysicalStratumSignature,
        finListing,List.getElem_map,List.getElem_range,List.map_map,Function.comp_def]
      rw [coord]
      simp only [hard _ i bound]
      exact (marked_tower_refined_physical_family_ENTIRE_count quotients vertices
        (fun q v => marks q v ∧ ∃ hit : shoot q v,tag q ⟨v,hit⟩=(⟨i,bound⟩ : Fin depth).castSucc)).symm
  · apply Prod.ext
    · apply List.ext_getElem
      · simp [markedTowerRefinedChildrenDirectCensus,markedTowerRefinedPhysicalStratumSignature,finListing]
      · intro i hi hj
        have bound : i<depth := by simpa [markedTowerRefinedChildrenDirectCensus] using hi
        have coord : (List.finRange depth)[i]' (by simpa using bound)=(⟨i,bound⟩ : Fin depth) := by
          simpa only [Fin.cast] using List.getElem_finRange (n:=depth) (i:=i) (by simpa using bound)
        simp only [markedTowerRefinedChildrenDirectCensus,markedTowerRefinedPhysicalStratumSignature,
          finListing,List.getElem_map,List.getElem_range,List.flatMap_map]
        rw [coord]
        simp only [opened _ i bound]
        rw [marked_tower_refined_physical_ENTIRE_sorted_union]
        exact sorted_mass_permutation_equal
          (marked_tower_refined_physical_family_ENTIRE_degree_word quotients vertices
            (fun q v => ¬marks q v ∧ ∃ hit : shoot q v,tag q ⟨v,hit⟩=(⟨i,bound⟩ : Fin depth).castSucc) degree).symm
    · change sortedMassList _=sortedMassList _
      simp only [List.flatMap_map,markedTowerRefinedPhysicalStratumSignature]
      rw [marked_tower_refined_physical_ENTIRE_sorted_union]
      exact sorted_mass_permutation_equal
        (marked_tower_refined_physical_family_ENTIRE_degree_word quotients vertices
          (fun q v => ¬marks q v ∧ ∀ hit : shoot q v,tag q ⟨v,hit⟩=Fin.last depth) degree).symm

theorem marked_tower_refined_children_direct_ENTIRE_permutation (depth : Nat)
    {first second : List MarkedTowerRefinedSourceSignature} (same : first.Perm second) :
    markedTowerRefinedChildrenDirectCensus depth first=markedTowerRefinedChildrenDirectCensus depth second := by
  apply Prod.ext
  · apply List.map_congr_left
    intro i _
    exact permutation_sum_nat (same.map (fun key => key.1.getD i 0))
  · apply Prod.ext
    · apply List.map_congr_left
      intro i _
      exact sorted_mass_permutation_equal (same.flatMap_right (fun key => key.2.1.getD i []))
    · exact sorted_mass_permutation_equal (same.flatMap_right (fun key => key.2.2))

section RefinedALLPhysicalChildPool
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)

/-- All physical vertices in actual fat cells, retaining their owner. -/
abbrev MarkedTowerRefinedALLPhysicalChildPool :=
  Sigma (fun q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} =>
    SelfcoreTowerCell frame.owner q.val)

noncomputable def markedTowerRefinedALLPhysicalChildPoolListing :
    FiniteListing (MarkedTowerRefinedALLPhysicalChildPool frame) :=
  sigmaListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame))
    (fun q => subtypeListing vertices (fun a => frame.owner a=q.val))

/-- These inverse maps identify the disjoint child pool with the direct
physical parent population. Every physical vertex occurs once. -/
noncomputable def markedTowerRefinedALLPhysicalChildPoolLabels :
    LabelIso (MarkedTowerRefinedALLPhysicalChildPool frame)
      {a : C // MarkedTowerPhysicalCellFat frame (frame.owner a)} where
  forward a := ⟨a.snd.val,by rw [a.snd.property]; exact a.fst.property⟩
  backward a := ⟨⟨frame.owner a.val,a.property⟩,⟨a.val,rfl⟩⟩
  left_inverse := by
    rintro ⟨⟨q,fat⟩,⟨a,owned⟩⟩
    cases owned
    rfl
  right_inverse := by intro a; rfl

variable (fuel : Nat) (marks : C → Prop)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (depth : Nat)
variable (tag : ∀ q (fat : MarkedTowerPhysicalCellFat frame q),
  MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Fin (depth+1))

/-- One census on the whole physical child population, with actual child
return shooters and marks. The degree is measured on every vertex, including
nonshooters and unmarked entries. -/
noncomputable def markedTowerFiniteRefinedALLPhysicalChildSignature
    (degree : ∀ q (_fat : MarkedTowerPhysicalCellFat frame q),SelfcoreTowerCell frame.owner q → Nat) :
    MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedPhysicalStratumSignature
    (fun a : MarkedTowerRefinedALLPhysicalChildPool frame => marks a.snd.val)
    (fun a => markedTowerPhysicalTreeRelation
      (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children a.fst.val a.fst.property) (some a.snd) none)
    (fun a => tag a.val.fst.val a.val.fst.property ⟨a.val.snd,a.property⟩)
    (markedTowerRefinedALLPhysicalChildPoolListing vertices frame)
    (fun a => degree a.fst.val a.fst.property a.snd)

variable (ret : Option C) (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (sources : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
  {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q.val q.property depth //
    source.val.2=tag q.val q.property})

/-- The simultaneous source contraction's entire signature is the direct
whole-parent census on all physical child vertices, with their source-edge
degree increments. This is stronger than a scalar refinement or shooter count. -/
theorem marked_tower_finite_refined_ALL_siblings_ENTIRE_physical_census :
    markedTowerFiniteRefinedALLChildSourceSignature fuel vertices frame marks ret outer children depth tag sources=
      markedTowerFiniteRefinedALLPhysicalChildSignature vertices frame fuel marks children depth tag
        (fun q fat => markedTowerRefinedPhysicalExtendedDegree
          (fun a => markedTowerPhysicalTreeRelation
            (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none)
          (tag q fat) (markedTowerFiniteReturnedBodyPartialDegree fuel vertices frame marks children q fat)
          (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
          ((markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q fat depth
            (tag q fat)).forward (sources ⟨q,fat⟩)).val) := by
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let slots := listingLabelIso roster
  let key := fun q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} =>
    markedTowerFiniteRefinedChildCompleteSourceSignature fuel vertices frame marks ret outer children
      q.val q.property depth (tag q.val q.property) (sources q)
  have merged := marked_tower_refined_children_siblings_ENTIRE_direct_census depth roster.elements.length
    (fun i => key (slots.backward i)) []
  rw [marked_tower_refined_children_direct_ENTIRE_empty,List.nil_append] at merged
  have reindex := marked_tower_refined_children_direct_ENTIRE_permutation depth
    ((label_iso_listing_permutation (finListing roster.elements.length) roster slots.symm).map key)
  simp only [List.map_map,Function.comp_def] at reindex
  exact merged.trans (reindex.trans
    (marked_tower_refined_physical_stratum_ENTIRE_family depth roster
      (fun q => subtypeListing vertices (fun a => frame.owner a=q.val))
      (fun _ a => marks a.val)
      (fun q a => markedTowerPhysicalTreeRelation
        (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q.val q.property) (some a) none)
      (fun q => tag q.val q.property)
      (fun q => markedTowerRefinedPhysicalExtendedDegree
        (fun a => markedTowerPhysicalTreeRelation
          (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q.val q.property) (some a) none)
        (tag q.val q.property) (markedTowerFiniteReturnedBodyPartialDegree fuel vertices frame marks children q.val q.property)
        (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q.val)
        ((markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q.val q.property depth
          (tag q.val q.property)).forward (sources q)).val)))

end RefinedALLPhysicalChildPool

/-- The native return is outside EVERY actual fat cell. This is derived from
the original return and root restrictions, rather than an extra degree premise. -/
theorem marked_tower_finite_native_ENTIRE_return_outside_ALL_fat_cells
    {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
    (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    ret.map frame.owner≠some q := by
  intro same
  have proper : q≠frame.root := by
    intro atRoot
    obtain ⟨a,b,ha,hb,ne⟩ := fat
    exact ne ((frame.singletonRoot a (ha.trans atRoot)).trans
      (frame.singletonRoot b (hb.trans atRoot)).symm)
  exact (outer.property.properReturn q same).2 (Or.inr ⟨proper,fat⟩)

section RefinedALLActualParentDegrees
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
variable (root : frame.entry frame.root=header)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node})
variable (depth : Nat) (tag : ∀ q (fat : MarkedTowerPhysicalCellFat frame q),
  MarkedTowerFiniteReturnedShooters fuel vertices frame marks node.val.snd.2 q fat → Fin (depth+1))
variable (sources : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
  {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret node.val.fst node.val.snd.2 q.val q.property depth //
    source.val.2=tag q.val q.property})

/-- ALL sibling words simultaneously read the ACTUAL assembled parent graph.
No parent-degree or outside-return assumption is supplied for any child. -/
theorem marked_tower_finite_refined_ALL_siblings_ENTIRE_actual_parent_census
    (same : ∀ q,(sources q).val.val.1=
      ((markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).forward node).snd.snd q.val) :
    markedTowerFiniteRefinedALLChildSourceSignature fuel vertices frame marks ret node.val.fst node.val.snd.2 depth tag sources=
      markedTowerFiniteRefinedALLPhysicalChildSignature vertices frame fuel marks node.val.snd.2 depth tag
        (fun _ _ a => levelActualNonReturnDegree vertices
          (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
            (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val))) ret a.val) := by
  rw [marked_tower_finite_refined_ALL_siblings_ENTIRE_physical_census]
  apply congrArg (markedTowerFiniteRefinedALLPhysicalChildSignature vertices frame fuel marks node.val.snd.2 depth tag)
  funext q fat a
  exact marked_tower_finite_refined_ENTIRE_complete_child_actual_parent_degree fuel vertices frame header marks ret node root
    q fat depth (tag q fat) (sources ⟨q,fat⟩) (same ⟨q,fat⟩) a
    (marked_tower_finite_native_ENTIRE_return_outside_ALL_fat_cells frame marks ret node.val.fst q fat)

end RefinedALLActualParentDegrees

section RefinedRoutedParentPhysicalCensus
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
variable (root : frame.entry frame.root=header)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (bodies : MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children)
variable (depth : Nat)

/-- The actual compatible parent assembled from each independent routed
source choice, using the protected covered-source inverse. -/
noncomputable def markedTowerFiniteRefinedRoutedChildrenParent
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node} :=
  (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).backward
    ⟨outer,⟨children,bodies⟩,markedTowerFiniteRoutedCellsErase fuel vertices frame marks ret outer children depth cells⟩

/-- Every complete output signature in the routed source stock reads actual
nonreturn degrees of its independently assembled compatible parent, over the
ENTIRE physical child pool. All source coordinates and returns are derived. -/
theorem marked_tower_finite_refined_ALL_routed_children_ENTIRE_actual_parent_signature
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    markedTowerFiniteRefinedRoutedChildrenSignature fuel vertices frame marks ret outer children depth cells=
      markedTowerFiniteRefinedALLPhysicalChildSignature vertices frame fuel marks children depth
        (fun q fat => markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth q fat (cells q))
        (fun _ _ a => levelActualNonReturnDegree vertices
          (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
            (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret
              (markedTowerFiniteRefinedRoutedChildrenParent fuel vertices frame header marks ret root outer children bodies depth cells).val)))
          ret a.val) := by
  let tags := markedTowerFiniteRoutedCellsShooterTags fuel vertices frame marks ret outer children depth cells
  let sources := (markedTowerFiniteFixedALLChildTagCellsLabels fuel vertices frame marks ret outer children depth tags).forward ⟨cells,rfl⟩
  let node := markedTowerFiniteRefinedRoutedChildrenParent fuel vertices frame header marks ret root outer children bodies depth cells
  have same : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      (sources q).val.val.1=
        ((markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).forward node).snd.snd q.val := by
    intro q
    have recovered := (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).right_inverse
      (⟨outer,⟨children,bodies⟩,markedTowerFiniteRoutedCellsErase fuel vertices frame marks ret outer children depth cells⟩ :
        MarkedTowerFiniteReturnedLiftContents fuel vertices frame marks ret)
    have payload := eq_of_heq (Sigma.mk.inj recovered).2
    have rows := eq_of_heq (Sigma.mk.inj payload).2
    apply Eq.trans ?_ (congrFun rows q.val).symm
    simp only [sources,markedTowerFiniteFixedALLChildTagCellsLabels,markedTowerFiniteRoutedCellsErase,
      markedTowerFiniteRoutedCellErase,dite_eq_left q.property]
    rfl
  exact marked_tower_finite_refined_ALL_siblings_ENTIRE_actual_parent_census fuel vertices frame header marks ret root node depth
    (fun q fat => tags ⟨q,fat⟩) sources same

/-- The ENTIRE routed source dictionary is the exact signed census of the
actual assembled-parent physical degree signatures, for every output consumer.
The called recursive W dictionary is not used as an assumption. -/
theorem marked_tower_finite_refined_ALL_routed_children_ENTIRE_actual_parent_census
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteRefinedALLRoutedChildrenDictionary fuel vertices frame marks ret outer children depth) consume=
      ((markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children).elements.map
        (fun cells => consume (markedTowerFiniteRefinedALLPhysicalChildSignature vertices frame fuel marks children depth
          (fun q fat => markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth q fat (cells q))
          (fun _ _ a => levelActualNonReturnDegree vertices
            (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
              (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret
                (markedTowerFiniteRefinedRoutedChildrenParent fuel vertices frame header marks ret root outer children bodies depth cells).val)))
            ret a.val)))).sum := by
  rw [marked_tower_finite_refined_ALL_routed_children_ENTIRE_source_stock]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cells _
  exact congrArg consume (marked_tower_finite_refined_ALL_routed_children_ENTIRE_actual_parent_signature
    fuel vertices frame header marks ret root outer children bodies depth cells)

/-- Direct physical output key of the independently assembled parent. -/
noncomputable def markedTowerFiniteRefinedRoutedChildrenParentSignature
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    MarkedTowerRefinedSourceSignature :=
  markedTowerFiniteRefinedALLPhysicalChildSignature vertices frame fuel marks children depth
    (fun q fat => markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth q fat (cells q))
    (fun _ _ a => levelActualNonReturnDegree vertices
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret
          (markedTowerFiniteRefinedRoutedChildrenParent fuel vertices frame header marks ret root outer children bodies depth cells).val)))
      ret a.val)

/-- Each full physical assembled-parent signature fiber is the exact
nonnegative cardinality, also for keys absent from the source dictionary. -/
theorem marked_tower_finite_refined_ALL_routed_children_ENTIRE_actual_parent_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup
      (markedTowerFiniteRefinedALLRoutedChildrenDictionary fuel vertices frame marks ret outer children depth) wanted=
      (finiteCardinality ⟨subtypeListing
        (markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children)
        (fun cells => markedTowerFiniteRefinedRoutedChildrenParentSignature
          fuel vertices frame header marks ret root outer children bodies depth cells=wanted)⟩ : Int) := by
  exact (marked_tower_finite_refined_ALL_routed_children_ENTIRE_actual_parent_census
    fuel vertices frame header marks ret root outer children bodies depth
    (fun key => if key=wanted then 1 else 0)).trans (finite_listing_indicator_count_integer _ _)

end RefinedRoutedParentPhysicalCensus

end ReducibleFlow.Formal

/-! FR550: whole ordinary-parent source census, including singleton/root
contributions, every child vertex, and exact independent source-tag fibers.
Varying-child W recurrence and whole PROGRAM joins remain open. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u w

/-- Direct whole physical census using the parent's actual optional ancestor
tag. The absent tag is settled; ancestor bins keep their original indices. -/
noncomputable def markedTowerRefinedPhysicalParentSignature
    {V : Type u} {depth : Nat} (vertices : FiniteListing V) (hard : V → Prop)
    (route : V → Option (Fin depth)) (degree : V → Nat) : MarkedTowerRefinedSourceSignature :=
  ((finListing depth).elements.map (fun i =>
      (subtypeListing vertices (fun a => hard a ∧ route a=some i)).elements.length),
   (finListing depth).elements.map (fun i => sortedMassList
      ((subtypeListing vertices (fun a => ¬hard a ∧ route a=some i)).elements.map (fun a => degree a.val))),
   sortedMassList ((subtypeListing vertices (fun a => ¬hard a ∧ route a=none)).elements.map (fun a => degree a.val)))

theorem marked_tower_refined_physical_ENTIRE_selected_degree_transport
    {V : Type u} {W : Type w} (vertices : FiniteListing V) (targets : FiniteListing W)
    (labels : LabelIso V W) (selected : V → Prop) (wanted : W → Prop)
    (same : ∀ a,wanted (labels.forward a) ↔ selected a)
    (degree : V → Nat) (targetDegree : W → Nat)
    (degrees : ∀ a,targetDegree (labels.forward a)=degree a) :
    ((subtypeListing vertices selected).elements.map (fun a => degree a.val)).Perm
      ((subtypeListing targets wanted).elements.map (fun a => targetDegree a.val)) := by
  let restricted := markedSubtypeLabels labels selected wanted same
  have word := (label_iso_listing_permutation (subtypeListing vertices selected)
    (subtypeListing targets wanted) restricted).map (fun a => targetDegree a.val)
  simpa only [List.map_map,Function.comp_def,restricted,markedSubtypeLabels,degrees] using word

/-- Both physical label maps preserve every hard count and every degree in
every open/settled bin; no choice of listing changes the output key. -/
theorem marked_tower_refined_physical_parent_ENTIRE_transport
    {V : Type u} {W : Type w} (depth : Nat)
    (vertices : FiniteListing V) (targets : FiniteListing W) (labels : LabelIso V W)
    (hard : V → Prop) (targetHard : W → Prop)
    (route : V → Option (Fin depth)) (targetRoute : W → Option (Fin depth))
    (degree : V → Nat) (targetDegree : W → Nat)
    (colors : ∀ a,targetHard (labels.forward a) ↔ hard a)
    (routes : ∀ a,targetRoute (labels.forward a)=route a)
    (degrees : ∀ a,targetDegree (labels.forward a)=degree a) :
    markedTowerRefinedPhysicalParentSignature vertices hard route degree=
      markedTowerRefinedPhysicalParentSignature targets targetHard targetRoute targetDegree := by
  apply Prod.ext
  · apply List.map_congr_left
    intro i _
    exact bijection_listing_length _ _
      (markedSubtypeLabels labels _ _ (fun a => by rw [colors,routes])).forward
      (markedSubtypeLabels labels _ _ (fun a => by rw [colors,routes])).backward
      (markedSubtypeLabels labels _ _ (fun a => by rw [colors,routes])).left_inverse
      (markedSubtypeLabels labels _ _ (fun a => by rw [colors,routes])).right_inverse
  · apply Prod.ext
    · apply List.map_congr_left
      intro i _
      exact sorted_mass_permutation_equal
        (marked_tower_refined_physical_ENTIRE_selected_degree_transport vertices targets labels _ _
          (fun a => by rw [colors,routes]) degree targetDegree degrees)
    · exact sorted_mass_permutation_equal
        (marked_tower_refined_physical_ENTIRE_selected_degree_transport vertices targets labels _ _
          (fun a => by rw [colors,routes]) degree targetDegree degrees)

/-- The direct census on two disjoint physical populations is exactly the
literal source merge, including all empty-bin and zero-depth boundaries. -/
theorem marked_tower_refined_physical_parent_ENTIRE_sum
    {V : Type u} {W : Type w} (depth : Nat) (first : FiniteListing V) (second : FiniteListing W)
    (hard : V → Prop) (otherHard : W → Prop)
    (route : V → Option (Fin depth)) (otherRoute : W → Option (Fin depth))
    (degree : V → Nat) (otherDegree : W → Nat) :
    markedTowerRefinedChildrenMerge depth
      (markedTowerRefinedPhysicalParentSignature first hard route degree)
      (markedTowerRefinedPhysicalParentSignature second otherHard otherRoute otherDegree)=
      markedTowerRefinedPhysicalParentSignature (sumListing first second)
        (Sum.elim hard otherHard) (Sum.elim route otherRoute) (Sum.elim degree otherDegree) := by
  have count (i : Fin depth) := selection_size_marked_sum first second
    (fun a => hard a ∧ route a=some i) (fun a => otherHard a ∧ otherRoute a=some i)
  simp only [←selection_size_listing] at count
  have words (selected : V → Prop) (wanted : W → Prop) :
      ((subtypeListing (sumListing first second) (Sum.elim selected wanted)).elements.map
        (fun a => Sum.elim degree otherDegree a.val)).Perm
      (((subtypeListing first selected).elements.map (fun a => degree a.val))++
        ((subtypeListing second wanted).elements.map (fun a => otherDegree a.val))) := by
    have moved := (label_iso_listing_permutation
      (subtypeListing (sumListing first second) (Sum.elim selected wanted))
      (sumListing (subtypeListing first selected) (subtypeListing second wanted))
      (markedSumLabels selected wanted)).map
        (Sum.elim (fun a => degree a.val) (fun a => otherDegree a.val))
    have same : (fun a : {a : Sum V W // Sum.elim selected wanted a} =>
        Sum.elim (fun a => degree a.val) (fun a => otherDegree a.val)
          ((markedSumLabels selected wanted).forward a))=
        (fun a => Sum.elim degree otherDegree a.val) := by
      funext a; rcases a with ⟨a,h⟩; cases a <;> rfl
    simp only [List.map_map,Function.comp_def] at moved
    rw [same] at moved
    simpa [sumListing] using moved
  have bin (i : Fin depth) :
      (fun a : Sum V W => Sum.elim hard otherHard a ∧ Sum.elim route otherRoute a=some i)=
        Sum.elim (fun a => hard a ∧ route a=some i) (fun a => otherHard a ∧ otherRoute a=some i) := by
    funext a; cases a <;> rfl
  have openBin (i : Fin depth) :
      (fun a : Sum V W => ¬Sum.elim hard otherHard a ∧ Sum.elim route otherRoute a=some i)=
        Sum.elim (fun a => ¬hard a ∧ route a=some i) (fun a => ¬otherHard a ∧ otherRoute a=some i) := by
    funext a; cases a <;> rfl
  have settled :
      (fun a : Sum V W => ¬Sum.elim hard otherHard a ∧ Sum.elim route otherRoute a=none)=
        Sum.elim (fun a => ¬hard a ∧ route a=none) (fun a => ¬otherHard a ∧ otherRoute a=none) := by
    funext a; cases a <;> rfl
  apply Prod.ext
  · apply List.ext_getElem
    · simp [markedTowerRefinedChildrenMerge,markedTowerRefinedPhysicalParentSignature,finListing]
    · intro i hi hj
      have bound : i<depth := by simpa [markedTowerRefinedChildrenMerge] using hi
      have coord : (List.finRange depth)[i]'(by simpa using bound)=(⟨i,bound⟩ : Fin depth) := by
        simpa only [Fin.cast] using List.getElem_finRange (n:=depth) (i:=i) (by simpa using bound)
      simp only [markedTowerRefinedChildrenMerge,markedTowerRefinedPhysicalParentSignature,finListing,
        List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,List.getElem?_map,
        List.getElem?_eq_getElem (show i<(List.finRange depth).length by simpa using bound),
        Option.map_some,Option.getD_some]
      rw [coord,bin]
      exact (count ⟨i,bound⟩).symm
  · apply Prod.ext
    · apply List.ext_getElem
      · simp [markedTowerRefinedChildrenMerge,markedTowerRefinedPhysicalParentSignature,finListing]
      · intro i hi hj
        have bound : i<depth := by simpa [markedTowerRefinedChildrenMerge] using hi
        have coord : (List.finRange depth)[i]'(by simpa using bound)=(⟨i,bound⟩ : Fin depth) := by
          simpa only [Fin.cast] using List.getElem_finRange (n:=depth) (i:=i) (by simpa using bound)
        simp only [markedTowerRefinedChildrenMerge,markedTowerRefinedPhysicalParentSignature,finListing,
          List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,List.getElem?_map,
          List.getElem?_eq_getElem (show i<(List.finRange depth).length by simpa using bound),
        Option.map_some,Option.getD_some]
        rw [coord,openBin,marked_tower_refined_degree_lift_ENTIRE_sort_left,
          marked_tower_refined_degree_lift_ENTIRE_sort_right]
        exact sorted_mass_permutation_equal (words _ _).symm
    · simp only [markedTowerRefinedChildrenMerge,markedTowerRefinedPhysicalParentSignature]
      rw [marked_tower_refined_degree_lift_ENTIRE_sort_left,
        marked_tower_refined_degree_lift_ENTIRE_sort_right,settled]
      exact sorted_mass_permutation_equal (words _ _).symm

/-- The child's last exit is settled at its parent; earlier exits retain
exactly their ancestor coordinate. Nonshooters are settled too. -/
noncomputable def markedTowerRefinedChildParentRoute {V : Type u} (depth : Nat)
    (shoot : V → Prop) (tag : {v : V // shoot v} → Fin (depth+1)) (a : V) : Option (Fin depth) :=
  if hit : shoot a then markedTowerParentTagPrefix depth (some (tag ⟨a,hit⟩)) else none

theorem marked_tower_refined_child_parent_route_ENTIRE_some {V : Type u} (depth : Nat)
    (shoot : V → Prop) (tag : {v : V // shoot v} → Fin (depth+1)) (a : V) (i : Fin depth) :
    markedTowerRefinedChildParentRoute depth shoot tag a=some i ↔
      ∃ hit : shoot a,tag ⟨a,hit⟩=i.castSucc := by
  by_cases hit : shoot a
  · simp only [markedTowerRefinedChildParentRoute,dite_eq_left hit,
      marked_tower_ENTIRE_parent_tag_prefix_some_coordinate]
    exact ⟨fun h => ⟨hit,h⟩,fun ⟨_,h⟩ => h⟩
  · simp [markedTowerRefinedChildParentRoute,hit]

theorem marked_tower_refined_child_parent_route_ENTIRE_none {V : Type u} (depth : Nat)
    (shoot : V → Prop) (tag : {v : V // shoot v} → Fin (depth+1)) (a : V) :
    markedTowerRefinedChildParentRoute depth shoot tag a=none ↔
      ∀ hit : shoot a,tag ⟨a,hit⟩=Fin.last depth := by
  by_cases hit : shoot a
  · simp only [markedTowerRefinedChildParentRoute,dite_eq_left hit]
    constructor
    · intro same other
      have recovered := marked_tower_ENTIRE_parent_tag_prefix_extend depth (tag ⟨a,hit⟩)
      rw [same] at recovered
      exact recovered.symm
    · intro last
      rw [last hit]
      exact marked_tower_ENTIRE_parent_tag_prefix_extend_option depth none
  · simp [markedTowerRefinedChildParentRoute,hit]

/-- The whole child key is the direct optional-tag census, including every
unmarked nonshooter and every last-stratum degree. -/
theorem marked_tower_refined_physical_stratum_ENTIRE_parent_route {V : Type u} (depth : Nat)
    (vertices : FiniteListing V) (marks shoot : V → Prop)
    (tag : {v : V // shoot v} → Fin (depth+1)) (degree : V → Nat) :
    markedTowerRefinedPhysicalStratumSignature marks shoot tag vertices degree=
      markedTowerRefinedPhysicalParentSignature vertices marks
        (markedTowerRefinedChildParentRoute depth shoot tag) degree := by
  let labels : LabelIso V V := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  have earlier (hard : V → Prop) (i : Fin depth) (a : V) :
      (hard a ∧ markedTowerRefinedChildParentRoute depth shoot tag a=some i) ↔
        (hard a ∧ ∃ hit : shoot a,tag ⟨a,hit⟩=i.castSucc) :=
    and_congr_right (fun _ => marked_tower_refined_child_parent_route_ENTIRE_some depth shoot tag a i)
  have settled (a : V) : (¬marks a ∧ markedTowerRefinedChildParentRoute depth shoot tag a=none) ↔
      (¬marks a ∧ ∀ hit : shoot a,tag ⟨a,hit⟩=Fin.last depth) :=
    and_congr_right (fun _ => marked_tower_refined_child_parent_route_ENTIRE_none depth shoot tag a)
  apply Prod.ext
  · apply List.map_congr_left
    intro i _
    let restricted := markedSubtypeLabels labels
      (fun a => marks a ∧ ∃ hit : shoot a,tag ⟨a,hit⟩=i.castSucc)
      (fun a => marks a ∧ markedTowerRefinedChildParentRoute depth shoot tag a=some i)
      (earlier marks i)
    exact (bijection_listing_length _ _ restricted.forward restricted.backward
      restricted.left_inverse restricted.right_inverse)
  · apply Prod.ext
    · apply List.map_congr_left
      intro i _
      exact (sorted_mass_permutation_equal
        (marked_tower_refined_physical_ENTIRE_selected_degree_transport vertices vertices labels _ _
          (earlier (fun a => ¬marks a) i) degree degree (fun _ => rfl)))
    · exact (sorted_mass_permutation_equal
        (marked_tower_refined_physical_ENTIRE_selected_degree_transport vertices vertices labels _ _
          settled degree degree (fun _ => rfl)))

/-- The actual header is in the singleton root and hence in no fat cell. -/
theorem marked_tower_refined_physical_ENTIRE_fat_not_header {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C) (header : C) (root : frame.entry frame.root=header)
    (a : C) (fat : MarkedTowerPhysicalCellFat frame (frame.owner a)) : a≠header := by
  intro same
  have owned : frame.owner a=frame.root := by rw [same,←root]; exact frame.entryIn _
  obtain ⟨b,c,hb,hc,ne⟩ := fat
  exact ne ((frame.singletonRoot b (hb.trans owned)).trans
    (frame.singletonRoot c (hc.trans owned)).symm)

section RefinedOrdinaryPhysicalPool
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))

abbrev MarkedTowerRefinedThinOrdinaryPool :=
  {a : C // ¬MarkedTowerPhysicalCellFat frame (frame.owner a) ∧ ret≠some a}

noncomputable def markedTowerRefinedThinOrdinaryPoolListing :
    FiniteListing (MarkedTowerRefinedThinOrdinaryPool frame ret) := subtypeListing vertices _

/-- These are actual physical allocation maps: thin ordinary vertices and all
fat-cell vertices partition the parent's ordinary stock, each exactly once. -/
noncomputable def markedTowerRefinedOrdinaryPoolLabels :
    LabelIso {a : C // ret≠some a}
      (Sum (MarkedTowerRefinedThinOrdinaryPool frame ret) (MarkedTowerRefinedALLPhysicalChildPool frame)) where
  forward a := if fat : MarkedTowerPhysicalCellFat frame (frame.owner a.val) then
    .inr ⟨⟨frame.owner a.val,fat⟩,⟨a.val,rfl⟩⟩ else .inl ⟨a.val,fat,a.property⟩
  backward a := match a with
    | .inl a => ⟨a.val,a.property.2⟩
    | .inr a => ⟨a.snd.val,by
        intro same
        have outside := marked_tower_finite_native_ENTIRE_return_outside_ALL_fat_cells frame marks ret outer
          a.fst.val a.fst.property
        apply outside
        rw [same]
        exact congrArg some a.snd.property⟩
  left_inverse := by
    intro a
    apply Subtype.ext
    by_cases fat : MarkedTowerPhysicalCellFat frame (frame.owner a.val)
    · simp only [dite_eq_left fat]
    · simp only [dite_eq_right fat]
  right_inverse := by
    intro a
    cases a with
    | inl a => simp only [dite_eq_right a.property.1]
    | inr a =>
      rcases a with ⟨⟨q,fat⟩,⟨a,owned⟩⟩
      cases owned
      simp only [dite_eq_left fat]

end RefinedOrdinaryPhysicalPool

section RefinedWholeParentPhysicalSignature
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
variable (root : frame.entry frame.root=header)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (depth : Nat)
variable (hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth)
variable (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q)

/-- Every child vertex, including a nonshooter, has its actual optional
parent coordinate. This is a whole-pool equality, not only a shooter law. -/
theorem marked_tower_finite_refined_ENTIRE_child_pool_parent_route
    (a : MarkedTowerRefinedALLPhysicalChildPool frame) :
    markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells a.snd.val=
      markedTowerRefinedChildParentRoute depth
        (fun a : MarkedTowerRefinedALLPhysicalChildPool frame => markedTowerPhysicalTreeRelation
          (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children a.fst.val a.fst.property) (some a.snd) none)
        (fun a => markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth
          a.val.fst.val a.val.fst.property (cells a.val.fst.val) ⟨a.val.snd,a.property⟩) a := by
  rcases a with ⟨⟨q,fat⟩,⟨a,owned⟩⟩
  cases owned
  simp only [markedTowerFiniteHardAndChildParentTag,dite_eq_left fat,markedTowerRefinedChildParentRoute]

include root

/-- The ENTIRE physical parent census is the literal merge of its actual
singleton/root stock and its complete child pool. The header is hard even when
unmarked; the actual fresh return is excluded, with no loss of child vertices. -/
theorem marked_tower_finite_refined_ENTIRE_whole_parent_physical_signature (degree : C → Nat) :
    markedTowerRefinedChildrenMerge depth
      (markedTowerRefinedPhysicalParentSignature (markedTowerRefinedThinOrdinaryPoolListing vertices frame ret)
        (fun a => marks a.val ∨ a.val=header)
        (fun a => markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells a.val)
        (fun a => degree a.val))
      (markedTowerFiniteRefinedALLPhysicalChildSignature vertices frame fuel marks children depth
        (fun q fat => markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth q fat (cells q))
        (fun _ _ a => degree a.val))=
      markedTowerRefinedPhysicalParentSignature (subtypeListing vertices (fun a => ret≠some a))
        (fun a => marks a.val ∨ a.val=header)
        (fun a => markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells a.val)
        (fun a => degree a.val) := by
  let thin := markedTowerRefinedThinOrdinaryPoolListing vertices frame ret
  let pool := markedTowerRefinedALLPhysicalChildPoolListing vertices frame
  let labels := (markedTowerRefinedOrdinaryPoolLabels frame marks ret outer).symm
  let route := markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells
  have merged := marked_tower_refined_physical_parent_ENTIRE_sum depth thin pool
    (fun a => marks a.val ∨ a.val=header) (fun a => marks a.snd.val)
    (fun a => route a.val)
    (markedTowerRefinedChildParentRoute depth
      (fun a : MarkedTowerRefinedALLPhysicalChildPool frame => markedTowerPhysicalTreeRelation
        (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children a.fst.val a.fst.property) (some a.snd) none)
      (fun a => markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth
        a.val.fst.val a.val.fst.property (cells a.val.fst.val) ⟨a.val.snd,a.property⟩))
    (fun a => degree a.val) (fun a => degree a.snd.val)
  rw [←marked_tower_refined_physical_stratum_ENTIRE_parent_route] at merged
  apply merged.trans
  apply marked_tower_refined_physical_parent_ENTIRE_transport depth (sumListing thin pool)
    (subtypeListing vertices (fun a => ret≠some a)) labels
  · intro a
    cases a with
    | inl a => rfl
    | inr a =>
      change (marks a.snd.val ∨ a.snd.val=header) ↔ marks a.snd.val
      have ne := marked_tower_refined_physical_ENTIRE_fat_not_header frame header root a.snd.val
        (by rw [a.snd.property]; exact a.fst.property)
      simp only [ne,or_false]
  · intro a
    cases a with
    | inl a => rfl
    | inr a =>
        exact marked_tower_finite_refined_ENTIRE_child_pool_parent_route
          fuel vertices frame marks ret outer children depth hard cells a
  · intro a; cases a <;> rfl

end RefinedWholeParentPhysicalSignature

/-- A singleton source has no internal edge and its unique physical source
must cover every quotient arc. Its nonreturn degree is exactly the outer one. -/
theorem marked_tower_inflation_ENTIRE_singleton_nonreturn_degree
    {V Q : Type u} (vertices : FiniteListing V) (quotients : FiniteListing Q) (root : Q)
    {outer : Q → Q → Prop} {owner : V → Q} {entry : Q → V}
    (entryIn : ∀ q,owner (entry q)=q) (loopless : Loopless outer)
    (data : SingleEntryInflationData outer owner entry) (ret : Option Q) (a : V)
    (outside : ret≠some (owner a)) (singleton : ∀ b,owner b=owner a → b=a) :
    levelActualNonReturnDegree vertices (singleEntryInflationRelation data) (ret.map entry) a=
      levelActualNonReturnDegree quotients outer ret (owner a) := by
  rw [marked_tower_inflation_ENTIRE_nonreturn_degree vertices quotients root entryIn loopless data ret a outside]
  have internal : graphOutDegree vertices data.internal a=0 := by
    rw [graph_outdegree_row_count,selection_size_listing]
    apply (selection_size_zero_iff_absent vertices _).mpr
    intro b edge
    have same := singleton b (data.internal_supported a b edge).symm
    exact data.internal_loopless a (same ▸ edge)
  have row (r : Q) : data.outgoing a r ↔ outer (owner a) r := by
    constructor
    · exact data.outgoing_supported a r
    · intro edge
      obtain ⟨b,owned,shot⟩ := data.outgoing_covered (owner a) r edge
      exact (singleton b owned) ▸ shot
  change graphOutDegree vertices data.internal a+_= _
  rw [internal,Nat.zero_add]
  apply congrArg (selectionSize quotients.elements)
  funext r
  exact propext (and_congr_right (fun _ => row r))

/-- For EVERY compatible native parent, singleton degrees equal its actual
native outer degrees. The fresh exclusion is derived from native return pins. -/
theorem marked_tower_finite_refined_ENTIRE_thin_actual_parent_degree
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
    (frame : MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
    (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node})
    (a : MarkedTowerRefinedThinOrdinaryPool frame ret) :
    levelActualNonReturnDegree vertices
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val))) ret a.val=
      levelActualNonReturnDegree frame.vertices node.val.fst.val (ret.map frame.owner) (frame.owner a.val) := by
  let actual := markedTowerPhysicalNativeContentsFrame frame marks (ret.map frame.owner) node.val.fst
  let children := markedTowerFiniteRootDecodedChildren fuel vertices frame marks node.val.snd.2
  have accepted := marked_tower_finite_native_ENTIRE_recursive_node_accepted fuel vertices frame header marks ret node.val node.property
  let data := markedTowerPhysicalTreeInflationData vertices actual node.val.snd.1 children accepted.2.1
  have pins := marked_tower_physical_native_ENTIRE_return_coordinates actual node.val.snd.1 children marks ret accepted.1
  have degree := marked_tower_inflation_ENTIRE_singleton_nonreturn_degree vertices frame.vertices frame.root
    actual.entryIn node.val.fst.property.loopless data (ret.map frame.owner) a.val (pins.2 a.val a.property.2)
    (fun b owned => by
      apply Classical.byContradiction
      intro different
      exact a.property.1 ⟨b,a.val,owned,rfl,different⟩)
  have pin : (ret.map frame.owner).map actual.entry=ret := pins.1
  have inflation : singleEntryInflationRelation data=markedTowerPhysicalTreeRelation (.node actual node.val.snd.1 children) :=
    marked_tower_physical_tree_ENTIRE_independent_inflation vertices actual node.val.snd.1 children accepted.2.1
  have sameRet := congrArg (fun r => levelActualNonReturnDegree vertices (singleEntryInflationRelation data) r a.val) pin
  have sameGraph := congrArg (fun E => levelActualNonReturnDegree vertices E ret a.val) inflation
  exact sameGraph.symm.trans (sameRet.symm.trans degree)

section RefinedThinParentSignature
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner)) (depth : Nat)
variable (hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth)

/-- Only the native outer row and the independent singleton tags enter the
thin/root key. No returned child or child source choice enters this value. -/
noncomputable def markedTowerFiniteRefinedThinParentSignature : MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedPhysicalParentSignature (markedTowerRefinedThinOrdinaryPoolListing vertices frame ret)
    (fun a => marks a.val ∨ a.val=header)
    (fun a => if shot : levelActualReturnShot outer.val (ret.map frame.owner) (frame.owner a.val)=true then
      some (hard ⟨frame.owner a.val,a.property.1,shot⟩) else none)
    (fun a => levelActualNonReturnDegree frame.vertices outer.val (ret.map frame.owner) (frame.owner a.val))

/-- The singleton/root contribution of the actual assembled parent is fixed
by the outer graph and thin tags, independently of ALL child source choices. -/
theorem marked_tower_finite_refined_ENTIRE_thin_parent_signature
    (root : frame.entry frame.root=header)
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (bodies : MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children)
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    markedTowerRefinedPhysicalParentSignature (markedTowerRefinedThinOrdinaryPoolListing vertices frame ret)
      (fun a => marks a.val ∨ a.val=header)
      (fun a => markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells a.val)
      (fun a => levelActualNonReturnDegree vertices
        (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
          (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret
            (markedTowerFiniteRefinedRoutedChildrenParent fuel vertices frame header marks ret root outer children bodies depth cells).val))) ret a.val)=
      markedTowerFiniteRefinedThinParentSignature vertices frame header marks ret outer depth hard := by
  let node := markedTowerFiniteRefinedRoutedChildrenParent fuel vertices frame header marks ret root outer children bodies depth cells
  let labels : LabelIso (MarkedTowerRefinedThinOrdinaryPool frame ret) (MarkedTowerRefinedThinOrdinaryPool frame ret) :=
    ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  apply marked_tower_refined_physical_parent_ENTIRE_transport depth _ _ labels
  · intro a; rfl
  · intro a
    change _=markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells a.val
    simp only [markedTowerFiniteHardAndChildParentTag,dite_eq_right a.property.1]
    rfl
  · intro a
    exact (marked_tower_finite_refined_ENTIRE_thin_actual_parent_degree fuel vertices frame header marks ret node a).symm

end RefinedThinParentSignature

section RefinedWholeSourcePhysicalCensus
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
variable (root : frame.entry frame.root=header)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (bodies : MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children) (depth : Nat)

/-- Direct whole ordinary-parent signature of the actual assembled graph,
using its independently routed optional parent tags. -/
noncomputable def markedTowerFiniteRefinedRoutedWholeParentSignature
    (hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth)
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedPhysicalParentSignature (subtypeListing vertices (fun a => ret≠some a))
    (fun a => marks a.val ∨ a.val=header)
    (fun a => markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells a.val)
    (fun a => levelActualNonReturnDegree vertices
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret
          (markedTowerFiniteRefinedRoutedChildrenParent fuel vertices frame header marks ret root outer children bodies depth cells).val))) ret a.val)

/-- The literal singleton/root-plus-child merge is the ENTIRE actual parent
signature: every ordinary physical vertex appears once, with its actual degree. -/
theorem marked_tower_finite_refined_ENTIRE_routed_whole_parent_signature
    (hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth)
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    markedTowerRefinedChildrenMerge depth
      (markedTowerFiniteRefinedThinParentSignature vertices frame header marks ret outer depth hard)
      (markedTowerFiniteRefinedRoutedChildrenSignature fuel vertices frame marks ret outer children depth cells)=
      markedTowerFiniteRefinedRoutedWholeParentSignature fuel vertices frame header marks ret root outer children bodies depth hard cells := by
  let degree := fun a => levelActualNonReturnDegree vertices
    (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
      (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret
        (markedTowerFiniteRefinedRoutedChildrenParent fuel vertices frame header marks ret root outer children bodies depth cells).val))) ret a
  have thin := marked_tower_finite_refined_ENTIRE_thin_parent_signature fuel vertices frame header marks ret outer depth hard root children bodies cells
  have child := marked_tower_finite_refined_ALL_routed_children_ENTIRE_actual_parent_signature
    fuel vertices frame header marks ret root outer children bodies depth cells
  apply Eq.trans ?_ (marked_tower_finite_refined_ENTIRE_whole_parent_physical_signature
    fuel vertices frame header marks ret root outer children depth hard cells degree)
  rw [←thin,child]

/-- Full parent source contraction for prescribed singleton tags. The existing
all-sibling dictionary supplies all child choices and actual source-edge lifts. -/
noncomputable def markedTowerFiniteRefinedWholeParentDictionaryAt
    (hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTablePushforward (markedTowerRefinedChildrenMerge depth
    (markedTowerFiniteRefinedThinParentSignature vertices frame header marks ret outer depth hard))
    (markedTowerFiniteRefinedALLRoutedChildrenDictionary fuel vertices frame marks ret outer children depth)

theorem marked_tower_finite_refined_ENTIRE_whole_parent_dictionary_at
    (hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerFiniteRefinedWholeParentDictionaryAt fuel vertices frame header marks ret outer children depth hard) consume=
      ((markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children).elements.map
        (fun cells => consume (markedTowerFiniteRefinedRoutedWholeParentSignature
          fuel vertices frame header marks ret root outer children bodies depth hard cells))).sum := by
  rw [markedTowerFiniteRefinedWholeParentDictionaryAt,weighted_table_pushforward_observation,
    marked_tower_finite_refined_ALL_routed_children_ENTIRE_source_stock]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cells _
  exact congrArg consume (marked_tower_finite_refined_ENTIRE_routed_whole_parent_signature
    fuel vertices frame header marks ret root outer children bodies depth hard cells)

noncomputable def markedTowerFiniteRefinedALLThinTagsListing :
    FiniteListing (MarkedTowerFiniteHardParentTags frame marks ret outer depth) :=
  generalPiListing (markedTowerFiniteHardShootersListing frame marks ret outer) (fun _ => finListing depth)

/-- Complete independent source and optional-parent-tag population, before
any output-key restriction. Both protected source/routed maps are retained. -/
noncomputable def markedTowerFiniteRefinedWholeSourceParentTagsListing :
    FiniteListing (MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer children depth) :=
  sigmaListing (markedTowerFiniteReturnedCoveredCellProductListing fuel vertices frame marks ret outer children)
    (fun sources => subtypeListing (generalPiListing vertices (fun _ => optionListing (finListing depth)))
      (fun tag => ∀ q (a : SelfcoreTowerCell frame.owner q),
        markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children q (sources q) a ↔ tag a.val≠none))

/-- The graph here is assembled directly from the independent source columns.
Its optional ancestor tag comes directly from the same whole source object. -/
noncomputable def markedTowerFiniteRefinedWholeSourceParentSignature
    (data : MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer children depth) :
    MarkedTowerRefinedSourceSignature :=
  let parent := (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).backward
    ⟨outer,⟨children,bodies⟩,data.fst⟩
  markedTowerRefinedPhysicalParentSignature (subtypeListing vertices (fun a => ret≠some a))
    (fun a => marks a.val ∨ a.val=header) (fun a => data.snd.val a.val)
    (fun a => levelActualNonReturnDegree vertices
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret parent.val))) ret a.val)

/-- Sum ALL singleton tags before any output-key grouping; this keeps the
zero-depth/empty-source boundary and all signed coefficients literal. -/
noncomputable def markedTowerFiniteRefinedWholeParentDictionary :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce ((markedTowerFiniteRefinedALLThinTagsListing frame marks ret outer depth).elements.flatMap
    (markedTowerFiniteRefinedWholeParentDictionaryAt fuel vertices frame header marks ret outer children depth))

/-- The full source contraction counts the ENTIRE independent physical source
population under every signed consumer, through BOTH protected source maps.
This includes singleton/root bins and every ordinary child vertex and degree. -/
theorem marked_tower_finite_refined_ENTIRE_whole_source_parent_census
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteRefinedWholeParentDictionary fuel vertices frame header marks ret outer children depth) consume=
      ((markedTowerFiniteRefinedWholeSourceParentTagsListing fuel vertices frame marks ret outer children depth).elements.map
        (fun data => consume (markedTowerFiniteRefinedWholeSourceParentSignature
          fuel vertices frame header marks ret root outer children bodies depth data))).sum := by
  rw [markedTowerFiniteRefinedWholeParentDictionary,weighted_table_coalesce_observation]
  simp only [weightedTableObservation,flat_map_weight_sum_integer]
  change ((markedTowerFiniteRefinedALLThinTagsListing frame marks ret outer depth).elements.map (fun hard =>
    weightedTableObservation (markedTowerFiniteRefinedWholeParentDictionaryAt fuel vertices frame header marks ret outer children depth hard) consume)).sum=_
  simp only [marked_tower_finite_refined_ENTIRE_whole_parent_dictionary_at fuel vertices frame header marks ret root outer children bodies depth]
  have product := weighted_product_sum_integer
    (markedTowerFiniteRefinedALLThinTagsListing frame marks ret outer depth)
    (markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children)
    (fun pair => consume (markedTowerFiniteRefinedRoutedWholeParentSignature
      fuel vertices frame header marks ret root outer children bodies depth pair.1 pair.2))
  apply product.symm.trans
  exact weighted_sum_relabel_integer _ _
    (markedTowerFiniteWholeSourceHardRoutedLabels fuel vertices frame marks ret outer children depth).symm _ _ (fun _ => rfl)

/-- Every full output fiber is exactly the cardinality of its independent
source population; absent dictionary keys have the same zero count. -/
theorem marked_tower_finite_refined_ENTIRE_whole_source_parent_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup
      (markedTowerFiniteRefinedWholeParentDictionary fuel vertices frame header marks ret outer children depth) wanted=
      (finiteCardinality ⟨subtypeListing
        (markedTowerFiniteRefinedWholeSourceParentTagsListing fuel vertices frame marks ret outer children depth)
        (fun data => markedTowerFiniteRefinedWholeSourceParentSignature
          fuel vertices frame header marks ret root outer children bodies depth data=wanted)⟩ : Int) := by
  exact (marked_tower_finite_refined_ENTIRE_whole_source_parent_census
    fuel vertices frame header marks ret root outer children bodies depth (fun key => if key=wanted then 1 else 0)).trans
    (finite_listing_indicator_count_integer _ _)

end RefinedWholeSourcePhysicalCensus

end ReducibleFlow.Formal


/-! Refined ALL-child source census on the entire original returned graph domain. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

section RefinedVaryingReturnedChildren
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
variable (root : frame.entry frame.root=header)
variable (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
variable (depth : Nat) (fresh : C) (returned : ret=some fresh)

/-- The direct physical key of an actual native parent. Its graph and all
ancestor tags are read before applying the source allocator. -/
noncomputable def markedTowerFiniteRefinedNativeParentSignature
    (data : MarkedTowerFiniteWholeNativeParentTags fuel vertices frame marks ret header indexing key depth fresh) :
    MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedPhysicalParentSignature (subtypeListing vertices (fun a => ret≠some a))
    (fun a => marks a.val ∨ a.val=header) (fun a => data.fst a.val)
    (fun a => levelActualNonReturnDegree vertices
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret data.snd.val.val.val))) ret a.val)

noncomputable def markedTowerFiniteRefinedWholeFULLKeySourceParentSignature
    (data : MarkedTowerFiniteWholeFULLKeySourceParentTags fuel vertices frame marks ret indexing key depth) :
    MarkedTowerRefinedSourceSignature :=
  markedTowerFiniteRefinedWholeSourceParentSignature fuel vertices frame header marks ret root
    data.fst.val data.snd.fst.val data.snd.fst.property depth data.snd.snd

/-- Both protected graph/source maps retain the entire decoded native parent,
including its independently varying returned children. -/
theorem marked_tower_finite_refined_ENTIRE_native_source_parent_recovery
    (data : MarkedTowerFiniteWholeNativeParentTags fuel vertices frame marks ret header indexing key depth fresh) :
    let sources := (markedTowerFiniteWholeNativeSourceParentTagLabels
      fuel vertices frame marks ret header root indexing key depth fresh returned).forward data
    (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).backward
      ⟨sources.fst.val,sources.snd.fst,sources.snd.snd.fst⟩=data.snd.val.val := by
  change (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).backward
    ((markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).forward data.snd.val.val)=_
  exact LabelIso.left_inverse _ _

/-- Every hard count and every ordinary-vertex degree in every open/settled
bin survives the actual native/source maps, without fixing any child body. -/
theorem marked_tower_finite_refined_ENTIRE_native_source_parent_signature
    (data : MarkedTowerFiniteWholeNativeParentTags fuel vertices frame marks ret header indexing key depth fresh) :
    markedTowerFiniteRefinedWholeFULLKeySourceParentSignature fuel vertices frame header marks ret root indexing key depth
      ((markedTowerFiniteWholeNativeSourceParentTagLabels fuel vertices frame marks ret header root indexing key depth fresh returned).forward data)=
      markedTowerFiniteRefinedNativeParentSignature fuel vertices frame header marks ret indexing key depth fresh data := by
  have recovered := marked_tower_finite_refined_ENTIRE_native_source_parent_recovery
    fuel vertices frame header marks ret root indexing key depth fresh returned data
  change markedTowerRefinedPhysicalParentSignature _ _ _
    (fun a : {a : C // ret≠some a} => levelActualNonReturnDegree vertices
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret
          ((markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).backward _).val))) ret a.val)=_
  dsimp only at recovered
  rw [recovered]
  rfl

noncomputable def markedTowerFiniteRefinedWholeNativeParentTagsListing :
    FiniteListing (MarkedTowerFiniteWholeNativeParentTags fuel vertices frame marks ret header indexing key depth fresh) :=
  sigmaListing (generalPiListing vertices (fun _ => optionListing (finListing depth)))
    (fun tag => markedTowerFiniteParentTagNativeFULLKeyListing fuel vertices frame marks ret header indexing key depth tag fresh)

noncomputable def markedTowerFiniteRefinedWholeFULLKeySourceParentTagsListing :
    FiniteListing (MarkedTowerFiniteWholeFULLKeySourceParentTags fuel vertices frame marks ret indexing key depth) :=
  sigmaListing (markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key)
    (fun outer => sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks)
      (fun children => markedTowerFiniteRefinedWholeSourceParentTagsListing fuel vertices frame marks ret outer.val children.val depth))

/-- The complete refined source contraction varies over EVERY independently
accepted returned-child family and EVERY actual outer graph in the FULL key. -/
noncomputable def markedTowerFiniteRefinedVaryingChildrenFULLKeyDictionary :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce
    ((markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key).elements.flatMap
      (fun outer => (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.flatMap
        (fun children => markedTowerFiniteRefinedWholeParentDictionary
          fuel vertices frame header marks ret outer.val children.val depth)))

/-- The whole varying-child source dictionary is its genuine independent
source population, retaining the actual assembled graph in the output key. -/
theorem marked_tower_finite_refined_ENTIRE_varying_children_FULL_key_source_census
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteRefinedVaryingChildrenFULLKeyDictionary fuel vertices frame header marks ret indexing key depth) consume=
      ((markedTowerFiniteRefinedWholeFULLKeySourceParentTagsListing fuel vertices frame marks ret indexing key depth).elements.map
        (fun data => consume (markedTowerFiniteRefinedWholeFULLKeySourceParentSignature
          fuel vertices frame header marks ret root indexing key depth data))).sum := by
  rw [markedTowerFiniteRefinedVaryingChildrenFULLKeyDictionary,weighted_table_coalesce_observation]
  change (_ : List Int).sum=_
  rw [flat_map_weight_sum_integer]
  have grouped := weighted_sigma_sum_integer
    (markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key)
    (fun outer => sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks)
      (fun children => markedTowerFiniteRefinedWholeSourceParentTagsListing fuel vertices frame marks ret outer.val children.val depth))
    (fun data => consume (markedTowerFiniteRefinedWholeFULLKeySourceParentSignature
      fuel vertices frame header marks ret root indexing key depth data))
  refine (congrArg List.sum (List.map_congr_left (fun outer _ => ?_))).trans grouped.symm
  rw [flat_map_weight_sum_integer]
  have childGroup := weighted_sigma_sum_integer
    (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks)
    (fun children => markedTowerFiniteRefinedWholeSourceParentTagsListing fuel vertices frame marks ret outer.val children.val depth)
    (fun data => consume (markedTowerFiniteRefinedWholeFULLKeySourceParentSignature
      fuel vertices frame header marks ret root indexing key depth ⟨outer,data⟩))
  refine (congrArg List.sum (List.map_congr_left (fun children _ => ?_))).trans childGroup.symm
  exact marked_tower_finite_refined_ENTIRE_whole_source_parent_census
    fuel vertices frame header marks ret root outer.val children.val children.property depth consume

include root returned in
/-- At every fuel, the source contraction counts the ENTIRE actual native
parent graph/tag population for this FULL key, with all returned children
varying independently through their exact accepted graph populations. -/
theorem marked_tower_finite_refined_ENTIRE_varying_children_FULL_key_native_census
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteRefinedVaryingChildrenFULLKeyDictionary fuel vertices frame header marks ret indexing key depth) consume=
      ((markedTowerFiniteRefinedWholeNativeParentTagsListing fuel vertices frame header marks ret indexing key depth fresh).elements.map
        (fun data => consume (markedTowerFiniteRefinedNativeParentSignature
          fuel vertices frame header marks ret indexing key depth fresh data))).sum := by
  rw [marked_tower_finite_refined_ENTIRE_varying_children_FULL_key_source_census
    fuel vertices frame header marks ret root]
  exact (weighted_sum_relabel_integer
    (markedTowerFiniteRefinedWholeNativeParentTagsListing fuel vertices frame header marks ret indexing key depth fresh)
    (markedTowerFiniteRefinedWholeFULLKeySourceParentTagsListing fuel vertices frame marks ret indexing key depth)
    (markedTowerFiniteWholeNativeSourceParentTagLabels fuel vertices frame marks ret header root indexing key depth fresh returned)
    (fun data => consume (markedTowerFiniteRefinedNativeParentSignature fuel vertices frame header marks ret indexing key depth fresh data))
    (fun data => consume (markedTowerFiniteRefinedWholeFULLKeySourceParentSignature fuel vertices frame header marks ret root indexing key depth data))
    (fun data => congrArg consume (marked_tower_finite_refined_ENTIRE_native_source_parent_signature
      fuel vertices frame header marks ret root indexing key depth fresh returned data).symm)).symm

include root returned in
theorem marked_tower_finite_refined_ENTIRE_varying_children_FULL_key_native_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup
      (markedTowerFiniteRefinedVaryingChildrenFULLKeyDictionary fuel vertices frame header marks ret indexing key depth) wanted=
      (finiteCardinality ⟨subtypeListing
        (markedTowerFiniteRefinedWholeNativeParentTagsListing fuel vertices frame header marks ret indexing key depth fresh)
        (fun data => markedTowerFiniteRefinedNativeParentSignature
          fuel vertices frame header marks ret indexing key depth fresh data=wanted)⟩ : Int) := by
  exact (marked_tower_finite_refined_ENTIRE_varying_children_FULL_key_native_census
    fuel vertices frame header marks ret root indexing key depth fresh returned
    (fun signature => if signature=wanted then 1 else 0)).trans (finite_listing_indicator_count_integer _ _)

end RefinedVaryingReturnedChildren

section RefinedVaryingChildNaming
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
variable (root : frame.entry frame.root=header)
variable (depth : Nat) (fresh : C) (returned : ret=some fresh)

/-- Actual native parents and supported ancestor tags, without any child
indexing or FULL-key coordinate. This population precedes source allocation. -/
abbrev MarkedTowerFiniteRefinedNativeTaggedParents :=
  Sigma (fun node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node} =>
    {tag : C → Option (Fin depth) // ∀ a,markedTowerPhysicalTreeRelation
      (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val)) a fresh ↔ tag a≠none})

noncomputable def markedTowerFiniteRefinedNativeTaggedParentsListing :
    FiniteListing (MarkedTowerFiniteRefinedNativeTaggedParents fuel vertices frame header marks ret depth fresh) :=
  sigmaListing (markedTowerFiniteNativeCompatibleRecursiveNodeListing fuel vertices frame header marks ret)
    (fun node => subtypeListing (generalPiListing vertices (fun _ => optionListing (finListing depth)))
      (fun tag => ∀ a,markedTowerPhysicalTreeRelation
        (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
          (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val)) a fresh ↔ tag a≠none))

noncomputable def markedTowerFiniteRefinedUnindexedNativeParentSignature
    (data : MarkedTowerFiniteRefinedNativeTaggedParents fuel vertices frame header marks ret depth fresh) :
    MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedPhysicalParentSignature (subtypeListing vertices (fun a => ret≠some a))
    (fun a => marks a.val ∨ a.val=header) (fun a => data.snd.val a.val)
    (fun a => levelActualNonReturnDegree vertices
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret data.fst.val))) ret a.val)

/-- BOTH FULL-key partition maps keep the actual native parent and every tag.
Every parent occurs once for each independently supplied child indexing. -/
noncomputable def markedTowerFiniteRefinedNativeFULLKeyPartitionLabels
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    LabelIso (Sigma (fun key : MarkedTowerFiniteNativeFullKey frame =>
      MarkedTowerFiniteWholeNativeParentTags fuel vertices frame marks ret header indexing key depth fresh))
      (MarkedTowerFiniteRefinedNativeTaggedParents fuel vertices frame header marks ret depth fresh) where
  forward data := ⟨data.snd.snd.val.val,⟨data.snd.fst,data.snd.snd.property⟩⟩
  backward data := ⟨levelActualNamedChildInputKey frame.vertices indexing data.fst.val.fst,
    ⟨data.snd.val,⟨⟨data.fst,rfl⟩,data.snd.property⟩⟩⟩
  left_inverse := by
    rintro ⟨key,tag,⟨⟨node,same⟩,pattern⟩⟩
    cases same
    rfl
  right_inverse := by intro data; rfl

/-- ALL actual FULL keys for one child indexing. Keys are partition bins;
zero/absent bins introduce no additional parent or tag choices. -/
noncomputable def markedTowerFiniteRefinedALLFULLKeysDictionary
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce
    ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.flatMap
      (fun key => markedTowerFiniteRefinedVaryingChildrenFULLKeyDictionary
        fuel vertices frame header marks ret indexing key depth))

include root returned in
/-- The complete varying-child contraction is independent of a child naming
under EVERY signed physical-signature consumer, through BOTH partition maps. -/
theorem marked_tower_finite_refined_ENTIRE_ALL_keys_unindexed_native_census
    (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteRefinedALLFULLKeysDictionary fuel vertices frame header marks ret depth indexing) consume=
      ((markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame header marks ret depth fresh).elements.map
        (fun data => consume (markedTowerFiniteRefinedUnindexedNativeParentSignature
          fuel vertices frame header marks ret depth fresh data))).sum := by
  rw [markedTowerFiniteRefinedALLFULLKeysDictionary,weighted_table_coalesce_observation]
  change (_ : List Int).sum=_
  rw [flat_map_weight_sum_integer]
  let keys := levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))
  let stocks := fun key => markedTowerFiniteRefinedWholeNativeParentTagsListing
    fuel vertices frame header marks ret indexing key depth fresh
  have grouped := weighted_sigma_sum_integer keys stocks
    (fun data => consume (markedTowerFiniteRefinedNativeParentSignature
      fuel vertices frame header marks ret indexing data.fst depth fresh data.snd))
  refine (congrArg List.sum (List.map_congr_left (fun key _ =>
    marked_tower_finite_refined_ENTIRE_varying_children_FULL_key_native_census
      fuel vertices frame header marks ret root indexing key depth fresh returned consume))).trans ?_
  apply grouped.symm.trans
  exact weighted_sum_relabel_integer (sigmaListing keys stocks)
    (markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame header marks ret depth fresh)
    (markedTowerFiniteRefinedNativeFULLKeyPartitionLabels fuel vertices frame header marks ret depth fresh indexing)
    _ _ (fun _ => rfl)

/-- ALL independent child indexings are summed before division; this is an
actual finite naming stock, rather than a postulated symmetry factor. -/
noncomputable def markedTowerFiniteRefinedALLChildNamingsDictionary :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce ((markedTowerFiniteNativeChildIndexingListing frame).elements.flatMap
    (markedTowerFiniteRefinedALLFULLKeysDictionary fuel vertices frame header marks ret depth))

include root returned in
/-- Exact J! multiplicity holds separately under every physical-signature
consumer, even with signed observations and when an output key is absent. -/
theorem marked_tower_finite_refined_ENTIRE_varying_children_J_factorial_census
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices frame header marks ret depth) consume=
      (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)*
      ((markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame header marks ret depth fresh).elements.map
        (fun data => consume (markedTowerFiniteRefinedUnindexedNativeParentSignature
          fuel vertices frame header marks ret depth fresh data))).sum := by
  rw [markedTowerFiniteRefinedALLChildNamingsDictionary,weighted_table_coalesce_observation]
  change (_ : List Int).sum=_
  rw [flat_map_weight_sum_integer]
  change ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
    weightedTableObservation
      (markedTowerFiniteRefinedALLFULLKeysDictionary fuel vertices frame header marks ret depth indexing) consume)).sum=_
  simp only [marked_tower_finite_refined_ENTIRE_ALL_keys_unindexed_native_census
    fuel vertices frame header marks ret root depth fresh returned]
  rw [finite_listing_constant_integer,marked_tower_finite_native_ENTIRE_ALL_child_indexings_J_factorial,Int.mul_comm]

include root returned in
/-- Each output fiber has the exact ALL-key/ALL-naming numerator, and exact
division recovers its genuine native-parent cardinality. This does not assert
divisibility of a single production temporary key before its other loops. -/
theorem marked_tower_finite_refined_ENTIRE_varying_children_J_factorial_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    let count := (finiteCardinality ⟨subtypeListing
      (markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame header marks ret depth fresh)
      (fun data => markedTowerFiniteRefinedUnindexedNativeParentSignature
        fuel vertices frame header marks ret depth fresh data=wanted)⟩ : Int)
    let numerator := weightedTableLookup
      (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices frame header marks ret depth) wanted
    let names := (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)
    numerator=names*count ∧ numerator/names=count ∧ numerator%names=0 := by
  dsimp only
  have counted := (marked_tower_finite_refined_ENTIRE_varying_children_J_factorial_census
    fuel vertices frame header marks ret root depth fresh returned (fun signature => if signature=wanted then 1 else 0)).trans
      (congrArg (fun total : Int =>
        (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)*total)
        (finite_listing_indicator_count_integer _ _))
  change weightedTableLookup
    (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices frame header marks ret depth) wanted=_ at counted
  refine ⟨counted,?_⟩
  rw [counted]
  have nonzero : (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)≠0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _))
  exact ⟨Int.mul_ediv_cancel_left _ nonzero,Int.mul_emod_right _ _⟩

end RefinedVaryingChildNaming

section RefinedOriginalReturnedGraphCensus
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)

/-- The original returned graph domain, with arbitrary-depth actual ancestor
assignments. Support is the graph's actual fresh column, including depth zero. -/
abbrev MarkedTowerRefinedOriginalReturnedTaggedGraphs :=
  Sigma (fun graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh) =>
    {tag : C → Option (Fin depth) // ∀ a,graph.val.val.val a fresh ↔ tag a≠none})

noncomputable def markedTowerRefinedOriginalReturnedTaggedGraphListing :
    FiniteListing (MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices header marks fresh depth) :=
  sigmaListing (markedTowerFiniteOriginalReturnedJointCoreGraphListing vertices header marks (some fresh))
    (fun graph => subtypeListing (generalPiListing vertices (fun _ => optionListing (finListing depth)))
      (fun tag => ∀ a,graph.val.val.val a fresh ↔ tag a≠none))

noncomputable def markedTowerRefinedOriginalReturnedGraphSignature
    (data : MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices header marks fresh depth) :
    MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedPhysicalParentSignature (subtypeListing vertices (fun a => some fresh≠some a))
    (fun a => marks a.val ∨ a.val=header) (fun a => data.snd.val a.val)
    (fun a => levelActualNonReturnDegree vertices data.fst.val.val.val (some fresh) a.val)

/-- Independently varying recursive parents over ALL actual physical entry
shapes. The shape and accepted children have not been extracted from a graph. -/
abbrev MarkedTowerFiniteRefinedALLShapeTaggedParents :=
  Sigma (fun shape : MarkedTowerFiniteNativeShape vertices header marks (some fresh) =>
    MarkedTowerFiniteRefinedNativeTaggedParents fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks (some fresh) depth fresh)

noncomputable def markedTowerFiniteRefinedALLShapeTaggedParentsListing :
    FiniteListing (MarkedTowerFiniteRefinedALLShapeTaggedParents fuel vertices header marks fresh depth) :=
  sigmaListing (markedTowerFiniteNativeShapeListing vertices header marks (some fresh))
    (fun shape => markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks (some fresh) depth fresh)

/-- BOTH complete shape/recursive-content maps to the original graph domain.
Only the proved actual-size coverage bound is used; there is no grammar premise. -/
noncomputable def markedTowerFiniteRefinedALLShapeOriginalGraphLabels
    (bound : 2*vertices.elements.length≤fuel+1) :
    LabelIso
      (Sigma (fun shape : MarkedTowerFiniteNativeShape vertices header marks (some fresh) =>
        {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices
            (markedTowerFiniteEntryShapeFrame vertices shape.val) marks (some fresh) //
          MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices
            (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks (some fresh) node}))
      (MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh)) :=
  (sigmaFiberwiseLabels _ _ (fun shape : MarkedTowerFiniteNativeShape vertices header marks (some fresh) =>
    (markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks (some fresh)).symm)).trans
    ((markedTowerFiniteNativePopulationNodeLabels fuel vertices header marks (some fresh)).symm.trans
      (markedTowerFiniteReturnedNativeOriginalAtFuelLabels (fuel+1) vertices header marks (some fresh) bound))

/-- Actual graph edges survive BOTH complete parent maps. -/
theorem marked_tower_finite_refined_ENTIRE_ALL_shape_original_graph
    (bound : 2*vertices.elements.length≤fuel+1)
    (data : Sigma (fun shape : MarkedTowerFiniteNativeShape vertices header marks (some fresh) =>
      {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val) marks (some fresh) //
        MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks (some fresh) node})) :
    ((markedTowerFiniteRefinedALLShapeOriginalGraphLabels fuel vertices header marks fresh bound).forward data).val.val.val=
      markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices
        (markedTowerFiniteEntryShapeFrame vertices data.fst.val) marks (some fresh)
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices
          (markedTowerFiniteEntryShapeFrame vertices data.fst.val) marks (some fresh) data.snd.val)) := rfl

/-- BOTH original graph/independent ALL-shape maps retain every actual tag.
No extra choice of shape, returned body, or ancestor assignment is introduced. -/
noncomputable def markedTowerFiniteRefinedALLShapeOriginalTaggedGraphLabels
    (bound : 2*vertices.elements.length≤fuel+1) :
    LabelIso (MarkedTowerFiniteRefinedALLShapeTaggedParents fuel vertices header marks fresh depth)
      (MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices header marks fresh depth) :=
  (show LabelIso (MarkedTowerFiniteRefinedALLShapeTaggedParents fuel vertices header marks fresh depth)
    (Sigma (fun data => {tag : C → Option (Fin depth) // ∀ a,
      ((markedTowerFiniteRefinedALLShapeOriginalGraphLabels fuel vertices header marks fresh bound).forward data).val.val.val a fresh ↔ tag a≠none})) from {
      forward := fun data => ⟨⟨data.fst,data.snd.fst⟩,data.snd.snd⟩
      backward := fun data => ⟨data.fst.fst,data.fst.snd,data.snd⟩
      left_inverse := by intro data; rfl
      right_inverse := by intro data; rfl }).trans
    (dependentSigmaReindexLabels
      (markedTowerFiniteRefinedALLShapeOriginalGraphLabels fuel vertices header marks fresh bound)
      (fun graph => {tag : C → Option (Fin depth) // ∀ a,graph.val.val.val a fresh ↔ tag a≠none}))

/-- All open and settled degree words are the original physical graph's
words under the complete ALL-shape graph/source maps. -/
theorem marked_tower_finite_refined_ENTIRE_ALL_shape_original_signature
    (bound : 2*vertices.elements.length≤fuel+1)
    (data : MarkedTowerFiniteRefinedALLShapeTaggedParents fuel vertices header marks fresh depth) :
    markedTowerRefinedOriginalReturnedGraphSignature vertices header marks fresh depth
      ((markedTowerFiniteRefinedALLShapeOriginalTaggedGraphLabels fuel vertices header marks fresh depth bound).forward data)=
      markedTowerFiniteRefinedUnindexedNativeParentSignature fuel vertices
        (markedTowerFiniteEntryShapeFrame vertices data.fst.val) header marks (some fresh) depth fresh data.snd := rfl

/-- At every sufficient fuel the independent ALL-shape source contraction,
with its exact J! naming division, is the ENTIRE original returned-graph census
under every signed physical-signature consumer. Actual children still vary. -/
theorem marked_tower_finite_refined_ENTIRE_original_returned_graph_source_census
    (bound : 2*vertices.elements.length≤fuel+1) (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerFiniteNativeShapeListing vertices header marks (some fresh)).elements.map (fun shape =>
      let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
      weightedTableObservation
        (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices frame header marks (some fresh) depth) consume /
          (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int))).sum=
      ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
        (fun data => consume (markedTowerRefinedOriginalReturnedGraphSignature vertices header marks fresh depth data))).sum := by
  have shapeCount : ∀ shape : MarkedTowerFiniteNativeShape vertices header marks (some fresh),
      let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
      weightedTableObservation
        (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices frame header marks (some fresh) depth) consume /
          (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)=
      ((markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame header marks (some fresh) depth fresh).elements.map
        (fun data => consume (markedTowerFiniteRefinedUnindexedNativeParentSignature
          fuel vertices frame header marks (some fresh) depth fresh data))).sum := by
    intro shape
    dsimp only
    rw [marked_tower_finite_refined_ENTIRE_varying_children_J_factorial_census
      fuel vertices _ header marks (some fresh) shape.property.1 depth fresh rfl]
    apply Int.mul_ediv_cancel_left
    exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _))
  refine (congrArg List.sum (List.map_congr_left (fun shape _ => shapeCount shape))).trans ?_
  have grouped := weighted_sigma_sum_integer
    (markedTowerFiniteNativeShapeListing vertices header marks (some fresh))
    (fun shape => markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks (some fresh) depth fresh)
    (fun data => consume (markedTowerFiniteRefinedUnindexedNativeParentSignature fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices data.fst.val) header marks (some fresh) depth fresh data.snd))
  apply grouped.symm.trans
  exact weighted_sum_relabel_integer
    (markedTowerFiniteRefinedALLShapeTaggedParentsListing fuel vertices header marks fresh depth)
    (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
    (markedTowerFiniteRefinedALLShapeOriginalTaggedGraphLabels fuel vertices header marks fresh depth bound)
    _ _ (fun _ => rfl)

/-- Every full physical-signature coefficient, including zero/absent keys,
counts the original graph fiber after exact naming division at each actual shape. -/
theorem marked_tower_finite_refined_ENTIRE_original_returned_graph_source_fiber
    (bound : 2*vertices.elements.length≤fuel+1) (wanted : MarkedTowerRefinedSourceSignature) :
    ((markedTowerFiniteNativeShapeListing vertices header marks (some fresh)).elements.map (fun shape =>
      let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
      weightedTableLookup
        (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices frame header marks (some fresh) depth) wanted /
          (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int))).sum=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
        (fun data => markedTowerRefinedOriginalReturnedGraphSignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_finite_refined_ENTIRE_original_returned_graph_source_census fuel vertices header marks fresh depth bound
    (fun signature => if signature=wanted then 1 else 0)).trans (finite_listing_indicator_count_integer _ _)

end RefinedOriginalReturnedGraphCensus
end ReducibleFlow.Formal


/-! FR552: full refined physical-label/profile grouping of the original returned-graph source census. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

section RefinedPhysicalFrameTransport
variable {C D : Type u} (fuel : Nat) (vertices : FiniteListing C) (target : FiniteListing D)
variable (first : MarkedTowerPhysicalLevelFrame C) (second : MarkedTowerPhysicalLevelFrame D)
variable (labels : LabelIso C D) (coords : MarkedTowerPhysicalFrameCoordinates labels first second)
variable (marks : C → Prop) (otherMarks : D → Prop)
variable (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
variable (header fresh : C) (depth : Nat)

/-- Actual compatible recursive parents, transported before attaching any tag.
The complete physical graph, every child and the fixed fresh return are retained. -/
noncomputable def markedTowerFrameFiniteRefinedCompatibleParentLabels :
    LabelIso
      {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices first marks (some fresh) //
        MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices first header marks (some fresh) node}
      {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel target second otherMarks (some (labels.forward fresh)) //
        MarkedTowerFiniteNativeRecursiveNodeCompatible fuel target second (labels.forward header) otherMarks
          (some (labels.forward fresh)) node} :=
  markedSubtypeLabels
    (markedTowerFrameFiniteNativeRecursiveContentsLabels fuel vertices target first second labels coords
      marks otherMarks marked (some fresh)) _ _
    (fun node => (marked_tower_frame_finite_ENTIRE_recursive_compatibility_iff fuel vertices target first second
      labels coords marks otherMarks marked (some fresh) header (labels.forward header) rfl node).symm)

/-- BOTH whole parent maps transport the supported ancestor assignment on the
actual physical fresh column; no histogram or grammar assumption is supplied. -/
noncomputable def markedTowerFrameFiniteRefinedParentLabels :
    LabelIso (MarkedTowerFiniteRefinedNativeTaggedParents fuel vertices first header marks (some fresh) depth fresh)
      (MarkedTowerFiniteRefinedNativeTaggedParents fuel target second (labels.forward header) otherMarks
        (some (labels.forward fresh)) depth (labels.forward fresh)) := by
  let nodes := markedTowerFrameFiniteRefinedCompatibleParentLabels fuel vertices target first second labels coords
    marks otherMarks marked header fresh
  have graph := marked_tower_frame_finite_ENTIRE_recursive_contents_graph fuel vertices target first second labels coords
    marks otherMarks marked (some fresh)
  exact {
    forward := fun data => ⟨nodes.forward data.fst,⟨fun b => data.snd.val (labels.backward b),by
      intro b
      have law := graph data.fst.val (labels.backward b) fresh
      rw [labels.right_inverse] at law
      exact law.symm.trans (data.snd.property (labels.backward b))⟩⟩
    backward := fun data => ⟨nodes.backward data.fst,⟨fun a => data.snd.val (labels.forward a),by
      intro a
      have law := graph (nodes.backward data.fst).val a fresh
      change _ ↔ markedTowerPhysicalTreeRelation
        (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks (some (labels.forward fresh))
          (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel target second otherMarks (some (labels.forward fresh))
            (nodes.forward (nodes.backward data.fst)).val)) (labels.forward a) (labels.forward fresh) at law
      rw [nodes.right_inverse] at law
      exact law.trans (data.snd.property (labels.forward a))⟩⟩
    left_inverse := fun data => by
      apply sigma_subtype_components_ext
      · exact nodes.left_inverse data.fst
      · funext a
        exact congrArg data.snd.val (labels.left_inverse a)
    right_inverse := fun data => by
      apply sigma_subtype_components_ext
      · exact nodes.right_inverse data.fst
      · funext b
        exact congrArg data.snd.val (labels.right_inverse b) }

theorem marked_tower_frame_finite_refined_ENTIRE_parent_forward_graph
    (data : MarkedTowerFiniteRefinedNativeTaggedParents fuel vertices first header marks (some fresh) depth fresh) :
    ∀ a b,markedTowerPhysicalTreeRelation
      (markedTowerFiniteNativePhysicalContentsDecode fuel vertices first marks (some fresh)
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices first marks (some fresh) data.fst.val)) a b ↔
      markedTowerPhysicalTreeRelation
        (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks (some (labels.forward fresh))
          (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel target second otherMarks (some (labels.forward fresh))
            ((markedTowerFrameFiniteRefinedParentLabels fuel vertices target first second labels coords
              marks otherMarks marked header fresh depth).forward data).fst.val)) (labels.forward a) (labels.forward b) :=
  marked_tower_frame_finite_ENTIRE_recursive_contents_graph fuel vertices target first second labels coords
    marks otherMarks marked (some fresh) data.fst.val

theorem marked_tower_frame_finite_refined_ENTIRE_parent_forward_tag
    (data : MarkedTowerFiniteRefinedNativeTaggedParents fuel vertices first header marks (some fresh) depth fresh) (a : C) :
    ((markedTowerFrameFiniteRefinedParentLabels fuel vertices target first second labels coords
      marks otherMarks marked header fresh depth).forward data).snd.val (labels.forward a)=data.snd.val a :=
  congrArg data.snd.val (labels.left_inverse a)

/-- Every hard count and every open/settled degree survives the complete
physical parent maps, including arbitrary depth and empty output fibers. -/
theorem marked_tower_frame_finite_refined_ENTIRE_parent_signature
    (data : MarkedTowerFiniteRefinedNativeTaggedParents fuel vertices first header marks (some fresh) depth fresh) :
    markedTowerFiniteRefinedUnindexedNativeParentSignature fuel vertices first header marks (some fresh) depth fresh data=
      markedTowerFiniteRefinedUnindexedNativeParentSignature fuel target second (labels.forward header) otherMarks
        (some (labels.forward fresh)) depth (labels.forward fresh)
        ((markedTowerFrameFiniteRefinedParentLabels fuel vertices target first second labels coords
          marks otherMarks marked header fresh depth).forward data) := by
  let carried := (markedTowerFrameFiniteRefinedParentLabels fuel vertices target first second labels coords
    marks otherMarks marked header fresh depth).forward data
  let ordinary := markedSubtypeLabels labels (fun a => some fresh≠some a)
    (fun b => some (labels.forward fresh)≠some b) (fun a => by
      exact not_congr ⟨fun h => congrArg some (label_iso_injective labels (Option.some.inj h)),
        fun h => congrArg some (congrArg labels.forward (Option.some.inj h))⟩)
  let graph : GraphIso
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices first marks (some fresh)
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices first marks (some fresh) data.fst.val)))
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks (some (labels.forward fresh))
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel target second otherMarks (some (labels.forward fresh)) carried.fst.val))) :=
    ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,
      marked_tower_frame_finite_refined_ENTIRE_parent_forward_graph fuel vertices target first second labels coords
        marks otherMarks marked header fresh depth data⟩
  apply marked_tower_refined_physical_parent_ENTIRE_transport depth _ _ ordinary
  · intro a
    change (otherMarks (labels.forward a.val) ∨ labels.forward a.val=labels.forward header) ↔ (marks a.val ∨ a.val=header)
    exact or_congr (marked a.val).symm ⟨label_iso_injective labels,congrArg labels.forward⟩
  · intro a
    exact marked_tower_frame_finite_refined_ENTIRE_parent_forward_tag fuel vertices target first second labels coords
      marks otherMarks marked header fresh depth data a.val
  · intro a
    exact level_actual_nonreturn_degree_iso vertices target graph (some fresh) a.val

end RefinedPhysicalFrameTransport

/-- A signed observation of actual accepted physical parents. This retains
actual compatible children and is not a definition of the numeric W evaluator. -/
noncomputable def markedTowerFiniteRefinedFrameObservation
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (consume : MarkedTowerRefinedSourceSignature → Int) : Int :=
  ((markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame header marks (some fresh) depth fresh).elements.map
    (fun data => consume (markedTowerFiniteRefinedUnindexedNativeParentSignature
      fuel vertices frame header marks (some fresh) depth fresh data))).sum

section RefinedFrameObservationTransport
variable {C D : Type u} (fuel : Nat) (vertices : FiniteListing C) (target : FiniteListing D)
variable (first : MarkedTowerPhysicalLevelFrame C) (second : MarkedTowerPhysicalLevelFrame D)
variable (labels : LabelIso C D) (coords : MarkedTowerPhysicalFrameCoordinates labels first second)
variable (marks : C → Prop) (otherMarks : D → Prop)
variable (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
variable (header fresh : C) (depth : Nat) (consume : MarkedTowerRefinedSourceSignature → Int)

include coords marked in
theorem marked_tower_frame_finite_refined_ENTIRE_signed_census :
    markedTowerFiniteRefinedFrameObservation fuel vertices first header marks fresh depth consume=
      markedTowerFiniteRefinedFrameObservation fuel target second (labels.forward header) otherMarks
        (labels.forward fresh) depth consume :=
  weighted_sum_relabel_integer _ _
    (markedTowerFrameFiniteRefinedParentLabels fuel vertices target first second labels coords
      marks otherMarks marked header fresh depth) _ _
    (fun data => congrArg consume (marked_tower_frame_finite_refined_ENTIRE_parent_signature
      fuel vertices target first second labels coords marks otherMarks marked header fresh depth data))

end RefinedFrameObservationTransport

section RefinedFreshPhysicalProfileCensus
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (fresh : C) (depth : Nat)
variable (consume : MarkedTowerRefinedSourceSignature → Int)

/-- Independently allocated labels have the same full signed census when
both distinguished physical points are fixed. -/
theorem marked_tower_fresh_finite_refined_ENTIRE_allocated_signed_census
    (entry : frame.entry (frame.owner fresh)=fresh)
    (allocation : MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh) :
    markedTowerFiniteRefinedFrameObservation fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val)
      (frame.entry frame.root) marks fresh depth consume=
      markedTowerFiniteRefinedFrameObservation fuel vertices frame (frame.entry frame.root) marks fresh depth consume := by
  let labels := (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation.val).val
  let coords := markedTowerPhysicalAllocationFrameCoordinates vertices frame marks allocation.val
  have roots : labels.forward (frame.entry frame.root)=frame.entry frame.root :=
    (marked_tower_physical_ENTIRE_allocation_global_entry vertices frame marks allocation.val frame.root).trans
      allocation.val.headerEntry
  have returns : labels.forward fresh=fresh :=
    marked_tower_physical_fresh_pinned_ENTIRE_global_fresh_fixed vertices frame marks fresh entry allocation
  have counted := marked_tower_frame_finite_refined_ENTIRE_signed_census fuel vertices vertices frame
    (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val) labels coords marks marks
    (fun a => (marked_tower_physical_ENTIRE_allocation_global_marks vertices frame marks allocation.val a).symm)
    (frame.entry frame.root) fresh depth consume
  rw [roots,returns] at counted
  exact counted.symm

theorem marked_tower_fresh_finite_refined_ENTIRE_named_profile_signed_census
    (entry : frame.entry (frame.owner fresh)=fresh)
    (shape : MarkedTowerPhysicalFreshProfileNamedShape vertices frame marks fresh) :
    markedTowerFiniteRefinedFrameObservation fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.fst.val)
      (frame.entry frame.root) marks fresh depth consume=
      markedTowerFiniteRefinedFrameObservation fuel vertices frame (frame.entry frame.root) marks fresh depth consume := by
  let old := markedTowerPhysicalFreshProfileForget vertices frame marks fresh shape
  let allocation := markedTowerPhysicalFreshProfileShapeToAllocation vertices frame marks fresh shape
  have normalized := marked_tower_frame_finite_refined_ENTIRE_signed_census fuel vertices vertices
    (markedTowerPhysicalProfileNamedShapeFrame vertices frame marks old)
    (markedTowerFiniteEntryShapeFrame vertices shape.fst.val) (LabelIso.identity C)
    (markedTowerPhysicalProfileNamedShapeCoordinates vertices frame marks old) marks marks (fun _ => Iff.rfl)
    (frame.entry frame.root) fresh depth consume
  exact normalized.symm.trans (marked_tower_fresh_finite_refined_ENTIRE_allocated_signed_census
    fuel vertices frame marks fresh depth consume entry allocation)

theorem marked_tower_fresh_finite_refined_ENTIRE_profile_signed_census
    (entry : frame.entry (frame.owner fresh)=fresh)
    (shape : MarkedTowerPhysicalFreshProfileShape vertices frame marks fresh) :
    markedTowerFiniteRefinedFrameObservation fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
      (frame.entry frame.root) marks fresh depth consume=
      markedTowerFiniteRefinedFrameObservation fuel vertices frame (frame.entry frame.root) marks fresh depth consume :=
  marked_tower_fresh_finite_refined_ENTIRE_named_profile_signed_census fuel vertices frame marks fresh depth consume entry
    ⟨shape.val,Classical.choice shape.property⟩

/-- The complete refined census in one numeric physical profile has the
actual two-color/entry allocation factor with unmarked-pool and repeated-profile
naming divisions. Every signed output consumer is retained. -/
theorem marked_tower_fresh_finite_refined_ENTIRE_profile_multinomial_signed_census
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    ((markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh).elements.map (fun shape =>
      markedTowerFiniteRefinedFrameObservation fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
        (frame.entry frame.root) marks fresh depth consume)).sum=
      markedTowerFiniteRefinedFrameObservation fuel vertices frame (frame.entry frame.root) marks fresh depth consume *
      (((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) /
          markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh : Nat) : Int) := by
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh colors
  simp only [marked_tower_fresh_finite_refined_ENTIRE_profile_signed_census
    fuel vertices frame marks fresh depth consume pins.2.2.1]
  rw [finite_listing_constant_integer,cardinality_from_listing _ _,
    marked_tower_physical_fresh_ENTIRE_unframed_profile_shape_multinomial_count vertices frame marks fresh colors]

/-- ALL actual FULL keys and ALL child indexings in a physical profile,
with the proved J! division, have exactly the two-color label/entry numerator
and the repeated-profile/J! denominator, under every signed full-signature
consumer. This is a genuine varying-child source census. -/
theorem marked_tower_fresh_finite_refined_ENTIRE_profile_source_both_naming_divisions
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    ((markedTowerFiniteReturnedFreshNativeProfileShapeListing vertices frame marks fresh).elements.map (fun shape =>
      let actual := markedTowerFiniteEntryShapeFrame vertices shape.val.val
      weightedTableObservation
        (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices actual (frame.entry frame.root) marks (some fresh) depth) consume /
          (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int))).sum=
      (((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length : Nat) : Int) *
        weightedTableObservation
          (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices frame (frame.entry frame.root) marks (some fresh) depth) consume) /
        ((markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int) := by
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh colors
  have point (shape : MarkedTowerFiniteReturnedFreshNativeProfileShape vertices frame marks fresh) :
      let actual := markedTowerFiniteEntryShapeFrame vertices shape.val.val
      weightedTableObservation
        (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices actual (frame.entry frame.root) marks (some fresh) depth) consume /
          (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int)=
      markedTowerFiniteRefinedFrameObservation fuel vertices actual (frame.entry frame.root) marks fresh depth consume := by
    dsimp only
    rw [marked_tower_finite_refined_ENTIRE_varying_children_J_factorial_census
      fuel vertices _ (frame.entry frame.root) marks (some fresh) shape.val.property.1 depth fresh rfl]
    apply Int.mul_ediv_cancel_left
    exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _))
  refine (congrArg List.sum (List.map_congr_left (fun shape _ => point shape))).trans ?_
  let labels := markedTowerFiniteReturnedFreshNativeProfileShapeLabels vertices frame marks fresh colors
  refine (weighted_sum_relabel_integer (markedTowerFiniteReturnedFreshNativeProfileShapeListing vertices frame marks fresh)
    (markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh) labels
    (fun shape => markedTowerFiniteRefinedFrameObservation fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
      (frame.entry frame.root) marks fresh depth consume)
    (fun shape => markedTowerFiniteRefinedFrameObservation fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
      (frame.entry frame.root) marks fresh depth consume) (fun _ => rfl)).trans ?_
  rw [marked_tower_fresh_finite_refined_ENTIRE_profile_multinomial_signed_census
    fuel vertices frame marks fresh depth consume colors,
    ←marked_tower_physical_fresh_ENTIRE_unframed_profile_shape_multinomial_count vertices frame marks fresh colors,
    ←marked_tower_physical_fresh_pinned_ENTIRE_allocation_multinomial vertices frame marks fresh pins.1 pins.2.1 pins.2.2.1,
    ←marked_tower_physical_fresh_ENTIRE_profile_shape_naming_product vertices frame marks fresh,
    marked_tower_finite_refined_ENTIRE_varying_children_J_factorial_census
      fuel vertices frame (frame.entry frame.root) marks (some fresh) rfl depth fresh rfl]
  change _= ((↑(markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh).elements.length *
    ↑(markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh)) *
      (↑(Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) *
        markedTowerFiniteRefinedFrameObservation fuel vertices frame (frame.entry frame.root) marks fresh depth consume)) /
    (↑(markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh) *
      ↑(Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))))
  have rearrange : ∀ a b c d : Int,(a*b)*(c*d)=(b*c)*(d*a) := by
    intro a b c d
    ac_rfl
  rw [rearrange,Int.mul_ediv_cancel_left]
  exact Int.mul_ne_zero
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (marked_tower_physical_fresh_ENTIRE_profile_naming_factor_positive vertices frame marks fresh)))
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _)))

/-- A profile's physical shape population is exactly its numeric histogram
fiber, through both identity-on-shape maps. The distinguished fresh slot and
entry colors are part of the histogram. -/
noncomputable def markedTowerFiniteRefinedNumericHistogramProfileShapeLabels :
    LabelIso
      {shape : MarkedTowerFiniteNativeShape vertices (frame.entry frame.root) marks (some fresh) //
        markedTowerFiniteNativeShapeFreshProfileHistogram vertices (frame.entry frame.root) marks fresh shape=
          markedTowerPhysicalFreshProfileHistogram vertices frame marks fresh}
      (MarkedTowerFiniteReturnedFreshNativeProfileShape vertices frame marks fresh) :=
  markedSubtypeLabels (LabelIso.identity _) _ _ (fun shape => by
    have characterized := marked_tower_physical_fresh_ENTIRE_profile_shape_iff_numeric_histograms
      vertices frame marks fresh ⟨shape.val,shape.property.1⟩
    refine characterized.trans ?_
    constructor
    · intro same
      funext profile
      exact (same profile).symm
    · intro same profile
      exact (congrFun same profile).symm)

/-- The same source formula on an exact numeric histogram fiber, with an
explicit physical header. Both shape maps preserve the whole source summand. -/
theorem marked_tower_fresh_finite_refined_ENTIRE_numeric_histogram_source_census
    (header : C) (root : frame.entry frame.root=header)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    ((subtypeListing (markedTowerFiniteNativeShapeListing vertices header marks (some fresh))
      (fun shape => markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh shape=
        markedTowerPhysicalFreshProfileHistogram vertices frame marks fresh)).elements.map (fun shape =>
      let actual := markedTowerFiniteEntryShapeFrame vertices shape.val.val
      weightedTableObservation
        (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices actual header marks (some fresh) depth) consume /
          (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int))).sum=
      (((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length : Nat) : Int) *
        weightedTableObservation
          (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices frame header marks (some fresh) depth) consume) /
        ((markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int) := by
  subst header
  refine (weighted_sum_relabel_integer
    (subtypeListing (markedTowerFiniteNativeShapeListing vertices (frame.entry frame.root) marks (some fresh))
      (fun shape => markedTowerFiniteNativeShapeFreshProfileHistogram vertices (frame.entry frame.root) marks fresh shape=
        markedTowerPhysicalFreshProfileHistogram vertices frame marks fresh))
    (markedTowerFiniteReturnedFreshNativeProfileShapeListing vertices frame marks fresh)
    (markedTowerFiniteRefinedNumericHistogramProfileShapeLabels vertices frame marks fresh)
    (fun shape =>
      let actual := markedTowerFiniteEntryShapeFrame vertices shape.val.val
      weightedTableObservation
        (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices actual (frame.entry frame.root) marks (some fresh) depth) consume /
          (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int))
    (fun shape =>
      let actual := markedTowerFiniteEntryShapeFrame vertices shape.val.val
      weightedTableObservation
        (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices actual (frame.entry frame.root) marks (some fresh) depth) consume /
          (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int))
    (fun _ => rfl)).trans ?_
  exact marked_tower_fresh_finite_refined_ENTIRE_profile_source_both_naming_divisions
    fuel vertices frame marks fresh depth consume colors

end RefinedFreshPhysicalProfileCensus

section RefinedALLNumericProfiles
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)

/-- Numeric physical-profile grouping of the genuine refined source
contraction. The child graph populations inside the dictionary are still actual
compatible returned children; identifying these with numeric W remains separate. -/
noncomputable def markedTowerFiniteRefinedNumericProfileSourceObservation
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (consume : MarkedTowerRefinedSourceSignature → Int) : Int :=
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  (((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
    (markedTowerPhysicalLabelPool vertices frame marks false).elements.length : Nat) : Int) *
    weightedTableObservation
      (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices frame header marks (some fresh) depth) consume) /
    ((markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)

/-- The entire refined source census in each numeric physical profile is
independent of its chosen representative. All actual physical allocations,
entry choices and both naming divisions are included. -/
theorem marked_tower_finite_refined_ENTIRE_numeric_profile_source_census
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerFiniteFullSignatureNumericProfileShapeListing vertices header marks fresh profile).elements.map (fun shape =>
      let actual := markedTowerFiniteEntryShapeFrame vertices shape.val.val
      weightedTableObservation
        (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices actual header marks (some fresh) depth) consume /
          (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int))).sum=
      markedTowerFiniteRefinedNumericProfileSourceObservation fuel vertices header marks fresh depth profile consume := by
  have census := marked_tower_fresh_finite_refined_ENTIRE_numeric_histogram_source_census fuel vertices
    (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile) marks fresh depth consume header
    (marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_header vertices header marks fresh profile)
    (marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_slot_colors vertices header marks fresh profile)
  rw [marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_frame_histogram] at census
  exact census

/-- Every actual physical shape appears once in ALL distinct numeric
profiles, while its complete refined source weight remains unchanged. -/
theorem marked_tower_finite_refined_ENTIRE_ALL_numeric_profiles_source_partition
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerFiniteNativeShapeListing vertices header marks (some fresh)).elements.map (fun shape =>
      let actual := markedTowerFiniteEntryShapeFrame vertices shape.val
      weightedTableObservation
        (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices actual header marks (some fresh) depth) consume /
          (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int))).sum=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map (fun profile =>
        markedTowerFiniteRefinedNumericProfileSourceObservation fuel vertices header marks fresh depth profile consume)).sum := by
  let tag := markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh
  let shapes := markedTowerFiniteNativeShapeListing vertices header marks (some fresh)
  let profiles := markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh
  let fibers := fun profile => tagFiberListing shapes (finiteTagImageTag tag) profile
  let weight := fun shape : MarkedTowerFiniteNativeShape vertices header marks (some fresh) =>
    let actual := markedTowerFiniteEntryShapeFrame vertices shape.val
    weightedTableObservation
      (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices actual header marks (some fresh) depth) consume /
        (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int)
  refine (weighted_sum_relabel_integer shapes (sigmaListing profiles fibers)
    (finiteTagImageFiberLabels tag) weight (fun data => weight data.snd.val) (fun _ => rfl)).trans ?_
  refine (weighted_sigma_sum_integer profiles fibers (fun data => weight data.snd.val)).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  refine (weighted_sum_relabel_integer (fibers profile)
    (markedTowerFiniteFullSignatureNumericProfileShapeListing vertices header marks fresh profile)
    (finiteTagImageRawFiberLabels tag profile) (fun shape => weight shape.val) (fun shape => weight shape.val)
    (fun _ => rfl)).trans ?_
  exact marked_tower_finite_refined_ENTIRE_numeric_profile_source_census fuel vertices header marks fresh depth profile consume

/-- At every sufficient fuel, the numeric physical-profile sum with its
actual label/entry factors and both naming divisions is the ENTIRE original
returned-graph census under every signed full-signature consumer. No grammar
premise restricts the original graph domain. -/
theorem marked_tower_finite_refined_ENTIRE_original_graph_ALL_numeric_profiles_source_census
    (bound : 2*vertices.elements.length≤fuel+1) (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map (fun profile =>
      markedTowerFiniteRefinedNumericProfileSourceObservation fuel vertices header marks fresh depth profile consume)).sum=
      ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
        (fun data => consume (markedTowerRefinedOriginalReturnedGraphSignature vertices header marks fresh depth data))).sum :=
  (marked_tower_finite_refined_ENTIRE_ALL_numeric_profiles_source_partition fuel vertices header marks fresh depth consume).symm.trans
    (marked_tower_finite_refined_ENTIRE_original_returned_graph_source_census fuel vertices header marks fresh depth bound consume)

/-- The numeric profile formula counts each original full-signature fiber,
including absent keys. This does not yet identify the called child sums with
the production recursive W evaluator or its temporary-key division loops. -/
theorem marked_tower_finite_refined_ENTIRE_original_graph_ALL_numeric_profiles_source_fiber
    (bound : 2*vertices.elements.length≤fuel+1) (wanted : MarkedTowerRefinedSourceSignature) :
    ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map (fun profile =>
      let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
      (((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length : Nat) : Int) *
        weightedTableLookup
          (markedTowerFiniteRefinedALLChildNamingsDictionary fuel vertices frame header marks (some fresh) depth) wanted) /
        ((markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int))).sum=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
        (fun data => markedTowerRefinedOriginalReturnedGraphSignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_finite_refined_ENTIRE_original_graph_ALL_numeric_profiles_source_census fuel vertices header marks fresh depth bound
    (fun signature => if signature=wanted then 1 else 0)).trans (finite_listing_indicator_count_integer _ _)

end RefinedALLNumericProfiles
end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

/-! The production W ownfree convention: an unmarked header contributes
one physical label choice but remains hard in the full signature. -/

noncomputable def markedTowerRefinedOriginalReturnedTagRelabelLabels
    {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (fresh : C) (otherFresh : D) (depth : Nat)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : labels.forward fresh=otherFresh) :
    LabelIso (MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices header marks fresh depth)
      (MarkedTowerRefinedOriginalReturnedTaggedGraphs target otherHeader otherMarks otherFresh depth) := by
  let graphs := markedTowerFiniteOriginalReturnedRelabelLabels vertices target labels header otherHeader marks otherMarks
    (some fresh) (some otherFresh) roots marked (congrArg some returns)
  let targetFiber := fun graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs target otherHeader otherMarks (some otherFresh) =>
    {tag : D → Option (Fin depth) // ∀ a,graph.val.val.val a otherFresh ↔ tag a≠none}
  let tags : ∀ graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh),
      LabelIso {tag : C → Option (Fin depth) // ∀ a,graph.val.val.val a fresh ↔ tag a≠none}
        (targetFiber (graphs.forward graph)) := fun graph => {
    forward := fun tag => ⟨fun b => tag.val (labels.backward b),by
      intro b
      have edges := marked_tower_original_returned_relabel_ENTIRE_graph vertices target labels header otherHeader
        marks otherMarks (some fresh) (some otherFresh) roots marked (congrArg some returns) graph (labels.backward b) fresh
      change graph.val.val.val (labels.backward b) fresh ↔
        (graphs.forward graph).val.val.val (labels.forward (labels.backward b)) (labels.forward fresh) at edges
      rw [labels.right_inverse,returns] at edges
      exact edges.symm.trans (tag.property (labels.backward b))⟩
    backward := fun tag => ⟨fun a => tag.val (labels.forward a),by
      intro a
      have edges := marked_tower_original_returned_relabel_ENTIRE_graph vertices target labels header otherHeader
        marks otherMarks (some fresh) (some otherFresh) roots marked (congrArg some returns) graph a fresh
      change graph.val.val.val a fresh ↔
        (graphs.forward graph).val.val.val (labels.forward a) (labels.forward fresh) at edges
      rw [returns] at edges
      exact edges.trans (tag.property (labels.forward a))⟩
    left_inverse := fun tag => Subtype.ext (funext (fun a => congrArg tag.val (labels.left_inverse a)))
    right_inverse := fun tag => Subtype.ext (funext (fun b => congrArg tag.val (labels.right_inverse b))) }
  exact (sigmaFiberwiseLabels _ _ tags).trans (dependentSigmaReindexLabels graphs targetFiber)

theorem marked_tower_refined_original_returned_tag_relabel_ENTIRE_coordinates
    {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (fresh : C) (otherFresh : D) (depth : Nat)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : labels.forward fresh=otherFresh)
    (data : MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices header marks fresh depth) :
    let other := (markedTowerRefinedOriginalReturnedTagRelabelLabels vertices target labels header otherHeader marks otherMarks
      fresh otherFresh depth roots marked returns).forward data
    (∀ a b,data.fst.val.val.val a b ↔ other.fst.val.val.val (labels.forward a) (labels.forward b)) ∧
      (∀ a,other.snd.val (labels.forward a)=data.snd.val a) := by
  dsimp only
  constructor
  · exact marked_tower_original_returned_relabel_ENTIRE_graph vertices target labels header otherHeader marks otherMarks
      (some fresh) (some otherFresh) roots marked (congrArg some returns) data.fst
  · intro a
    change data.snd.val (labels.backward (labels.forward a))=data.snd.val a
    rw [labels.left_inverse]


theorem marked_tower_refined_original_returned_relabel_ENTIRE_signature
    {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (fresh : C) (otherFresh : D) (depth : Nat)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : labels.forward fresh=otherFresh)
    (data : MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices header marks fresh depth) :
    markedTowerRefinedOriginalReturnedGraphSignature vertices header marks fresh depth data=
      markedTowerRefinedOriginalReturnedGraphSignature target otherHeader otherMarks otherFresh depth
        ((markedTowerRefinedOriginalReturnedTagRelabelLabels vertices target labels header otherHeader marks otherMarks
          fresh otherFresh depth roots marked returns).forward data) := by
  let carried := (markedTowerRefinedOriginalReturnedTagRelabelLabels vertices target labels header otherHeader marks otherMarks
    fresh otherFresh depth roots marked returns).forward data
  have coordinates := marked_tower_refined_original_returned_tag_relabel_ENTIRE_coordinates vertices target labels
    header otherHeader marks otherMarks fresh otherFresh depth roots marked returns data
  let ordinary := markedSubtypeLabels labels (fun a => some fresh≠some a)
    (fun b => some otherFresh≠some b) (fun a => by
      rw [←returns]
      exact not_congr ⟨fun h => congrArg some (label_iso_injective labels (Option.some.inj h)),
        fun h => congrArg some (congrArg labels.forward (Option.some.inj h))⟩)
  let graph : GraphIso data.fst.val.val.val carried.fst.val.val.val :=
    ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,coordinates.1⟩
  apply marked_tower_refined_physical_parent_ENTIRE_transport depth _ _ ordinary
  · intro a
    change (otherMarks (labels.forward a.val) ∨ labels.forward a.val=otherHeader) ↔ (marks a.val ∨ a.val=header)
    rw [←roots]
    exact or_congr (marked a.val).symm ⟨label_iso_injective labels,congrArg labels.forward⟩
  · intro a
    exact coordinates.2 a.val
  · intro a
    have degree := level_actual_nonreturn_degree_iso vertices target graph (some fresh) a.val
    change levelActualNonReturnDegree target carried.fst.val.val.val (some (labels.forward fresh))
      (labels.forward a.val)=levelActualNonReturnDegree vertices data.fst.val.val.val (some fresh) a.val at degree
    rw [returns] at degree
    exact degree

section RefinedUnmarkedEntry
variable {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
variable (proper : header≠fresh) (unmarked : ¬marks header)

/-- The synthetic return is excluded from W's physical unmarked entry pool. -/
abbrev MarkedTowerRefinedUnmarkedEntryChoice := {a : C // a≠fresh ∧ ¬marks a}

noncomputable def markedTowerRefinedUnmarkedEntryChoiceListing :
    FiniteListing (MarkedTowerRefinedUnmarkedEntryChoice marks fresh) :=
  subtypeListing vertices (fun a => a≠fresh ∧ ¬marks a)

/-- The transposition fixes the actual fresh return and preserves BOTH colors. -/
noncomputable def markedTowerRefinedUnmarkedEntryLabels
    (entry : MarkedTowerRefinedUnmarkedEntryChoice marks fresh) :
    LabelIso (MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices header marks fresh depth)
      (MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices entry.val marks fresh depth) :=
  markedTowerRefinedOriginalReturnedTagRelabelLabels vertices vertices (swapLabelIso header entry.val)
    header entry.val marks marks fresh fresh depth (swap_labels_first _ _)
    (fun a => by
      have same : decide (marks header)=decide (marks entry.val) := by
        rw [decide_eq_false unmarked,decide_eq_false entry.property.2]
      have colors := marked_tower_colored_swap_ENTIRE_tag (fun a => decide (marks a)) header entry.val same a
      exact (decide_eq_decide.mp colors).symm)
    (by change swapLabels header entry.val fresh=fresh
        simp only [swapLabels,ite_eq_right (Ne.symm proper),ite_eq_right (Ne.symm entry.property.1)])

abbrev MarkedTowerRefinedVariableUnmarkedEntryStock :=
  Sigma (fun entry : MarkedTowerRefinedUnmarkedEntryChoice marks fresh =>
    MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices entry.val marks fresh depth)

noncomputable def markedTowerRefinedVariableUnmarkedEntryStockListing :
    FiniteListing (MarkedTowerRefinedVariableUnmarkedEntryStock vertices marks fresh depth) :=
  sigmaListing (markedTowerRefinedUnmarkedEntryChoiceListing vertices marks fresh)
    (fun entry => markedTowerRefinedOriginalReturnedTaggedGraphListing vertices entry.val marks fresh depth)

/-- BOTH independent entry/graph maps retain the whole original returned graph
and full degree signature. The variable entry is not defined from its graph. -/
noncomputable def markedTowerRefinedVariableUnmarkedEntryStockLabels :
    LabelIso (MarkedTowerRefinedUnmarkedEntryChoice marks fresh ×
      MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices header marks fresh depth)
      (MarkedTowerRefinedVariableUnmarkedEntryStock vertices marks fresh depth) :=
  (⟨(fun data => ⟨data.1,data.2⟩),(fun data => (data.fst,data.snd)),fun _ => rfl,fun _ => rfl⟩ :
    LabelIso _ (Sigma (fun _ : MarkedTowerRefinedUnmarkedEntryChoice marks fresh =>
      MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices header marks fresh depth))).trans
    (sigmaFiberwiseLabels _ _ (markedTowerRefinedUnmarkedEntryLabels vertices header marks fresh depth proper unmarked))

theorem marked_tower_refined_variable_unmarked_entry_ENTIRE_signature
    (data : MarkedTowerRefinedUnmarkedEntryChoice marks fresh ×
      MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices header marks fresh depth) :
    let carried := (markedTowerRefinedVariableUnmarkedEntryStockLabels vertices header marks fresh depth proper unmarked).forward data
    markedTowerRefinedOriginalReturnedGraphSignature vertices header marks fresh depth data.2=
      markedTowerRefinedOriginalReturnedGraphSignature vertices carried.fst.val marks fresh depth carried.snd :=
  marked_tower_refined_original_returned_relabel_ENTIRE_signature vertices vertices (swapLabelIso header data.1.val)
    header data.1.val marks marks fresh fresh depth (swap_labels_first _ _) (by
      intro a
      have same : decide (marks header)=decide (marks data.1.val) := by
        rw [decide_eq_false unmarked,decide_eq_false data.1.property.2]
      exact (decide_eq_decide.mp (marked_tower_colored_swap_ENTIRE_tag
        (fun a => decide (marks a)) header data.1.val same a)).symm)
    (by change swapLabels header data.1.val fresh=fresh
        simp only [swapLabels,ite_eq_right (Ne.symm proper),ite_eq_right (Ne.symm data.1.property.1)]) data.2

include proper unmarked in
theorem marked_tower_refined_variable_unmarked_entry_ENTIRE_signed_census
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedVariableUnmarkedEntryStockListing vertices marks fresh depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalReturnedGraphSignature vertices data.fst.val marks fresh depth data.snd))).sum=
      ((markedTowerRefinedUnmarkedEntryChoiceListing vertices marks fresh).elements.length : Int)*
        ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
          (fun data => consume (markedTowerRefinedOriginalReturnedGraphSignature vertices header marks fresh depth data))).sum := by
  let choices := markedTowerRefinedUnmarkedEntryChoiceListing vertices marks fresh
  let graphs := markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth
  refine (weighted_sum_relabel_integer (productListing choices graphs)
    (markedTowerRefinedVariableUnmarkedEntryStockListing vertices marks fresh depth)
    (markedTowerRefinedVariableUnmarkedEntryStockLabels vertices header marks fresh depth proper unmarked)
    (fun data => consume (markedTowerRefinedOriginalReturnedGraphSignature vertices header marks fresh depth data.2))
    (fun data => consume (markedTowerRefinedOriginalReturnedGraphSignature vertices data.fst.val marks fresh depth data.snd))
    (fun data => congrArg consume (marked_tower_refined_variable_unmarked_entry_ENTIRE_signature
      vertices header marks fresh depth proper unmarked data))).symm.trans ?_
  rw [weighted_product_sum_integer]
  change (choices.elements.map (fun _ =>
    (graphs.elements.map (fun data => consume (markedTowerRefinedOriginalReturnedGraphSignature
      vertices header marks fresh depth data))).sum)).sum=_
  generalize ((graphs.elements.map
    (fun data => consume (markedTowerRefinedOriginalReturnedGraphSignature vertices header marks fresh depth data))).sum)=mass
  change (choices.elements.map (fun _ => mass)).sum=(choices.elements.length : Int)*mass
  induction choices.elements with
  | nil => simp
  | cons entry rest ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]; exact Int.add_comm _ _

/-- Exact physical entry population, removing only the actual synthetic
return from the unmarked color class. -/
theorem marked_tower_refined_unmarked_entry_ENTIRE_pool_length
    (freshUnmarked : ¬marks fresh) :
    (markedTowerRefinedUnmarkedEntryChoiceListing vertices marks fresh).elements.length=
      vertices.elements.length-selectionSize vertices.elements marks-1 := by
  have split := selection_size_test_partition vertices.elements (fun a => ¬marks a) (fun a => a=fresh)
  have point := selection_size_at_point vertices fresh (fun a => ¬marks a)
  have complement := selection_size_complement vertices.elements marks
  have pred : (fun a => ¬(a=fresh) ∧ ¬marks a)=(fun a => a≠fresh ∧ ¬marks a) := rfl
  rw [pred] at split
  have one : selectionSize vertices.elements (fun a => a=fresh ∧ ¬marks a)=1 := by
    simpa [freshUnmarked,bitValue] using point
  rw [one] at split
  change (subtypeListing vertices (fun a => a≠fresh ∧ ¬marks a)).elements.length=_
  rw [selection_size_listing]
  omega

end RefinedUnmarkedEntry

section RefinedMixedEntryCensus
variable {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat) (entryMarked : Bool)

/-- Literal production convention: a marked entry is fixed; an unmarked
entry is independently selected among all physical unmarked labels. -/
abbrev MarkedTowerRefinedMixedEntryStock :=
  match entryMarked with
  | true => MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices header marks fresh depth
  | false => MarkedTowerRefinedVariableUnmarkedEntryStock vertices marks fresh depth

noncomputable def markedTowerRefinedMixedEntryStockListing :
    FiniteListing (MarkedTowerRefinedMixedEntryStock vertices header marks fresh depth entryMarked) :=
  match entryMarked with
  | true => markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth
  | false => markedTowerRefinedVariableUnmarkedEntryStockListing vertices marks fresh depth

noncomputable def markedTowerRefinedMixedEntryStockSignature :
    MarkedTowerRefinedMixedEntryStock vertices header marks fresh depth entryMarked → MarkedTowerRefinedSourceSignature :=
  match entryMarked with
  | true => markedTowerRefinedOriginalReturnedGraphSignature vertices header marks fresh depth
  | false => fun data => markedTowerRefinedOriginalReturnedGraphSignature vertices data.fst.val marks fresh depth data.snd

/-- Every actual returned graph's physical state satisfies the literal W
size/color guards; these are derived from the physical header and fresh slot. -/
theorem marked_tower_refined_original_ENTIRE_production_numeric_state
    (proper : header≠fresh) (freshUnmarked : ¬marks fresh)
    (entryColor : entryMarked=decide (marks header)) :
    bitValue entryMarked≤selectionSize vertices.elements marks ∧
      selectionSize vertices.elements marks+bitValue (!entryMarked)≤vertices.elements.length-1 := by
  have complement := selection_size_complement vertices.elements marks
  have nonempty := finite_listing_positive (subtypeListing vertices (fun a => ¬marks a)) ⟨fresh,freshUnmarked⟩
  rw [selection_size_listing] at nonempty
  cases entryMarked with
  | true =>
    have hit : marks header := of_decide_eq_true entryColor.symm
    have positive := finite_listing_positive (subtypeListing vertices marks) ⟨header,hit⟩
    rw [selection_size_listing] at positive
    simp only [Bool.not_true,bitValue]
    omega
  | false =>
    have hit : ¬marks header := of_decide_eq_false entryColor.symm
    have positive := finite_listing_positive (markedTowerRefinedUnmarkedEntryChoiceListing vertices marks fresh)
      ⟨header,proper,hit⟩
    rw [marked_tower_refined_unmarked_entry_ENTIRE_pool_length vertices marks fresh freshUnmarked] at positive
    simp only [Bool.not_false,bitValue]
    omega

/-- The production ownfree entry multiplier holds for EVERY signed complete
physical degree/tag observation, with both independent entry/graph inverses. -/
theorem marked_tower_refined_mixed_entry_ENTIRE_signed_census
    (proper : header≠fresh) (freshUnmarked : ¬marks fresh)
    (entryColor : entryMarked=decide (marks header))
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedMixedEntryStockListing vertices header marks fresh depth entryMarked).elements.map
      (fun data => consume (markedTowerRefinedMixedEntryStockSignature vertices header marks fresh depth entryMarked data))).sum=
      ((if entryMarked then 1 else (vertices.elements.length-1)-selectionSize vertices.elements marks : Nat) : Int)*
        ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
          (fun data => consume (markedTowerRefinedOriginalReturnedGraphSignature vertices header marks fresh depth data))).sum := by
  cases entryMarked with
  | true =>
    change _=(1 : Int)*_
    rw [Int.one_mul]
    rfl
  | false =>
    have hit : ¬marks header := of_decide_eq_false entryColor.symm
    change ((markedTowerRefinedVariableUnmarkedEntryStockListing vertices marks fresh depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalReturnedGraphSignature vertices data.fst.val marks fresh depth data.snd))).sum=_
    have census := marked_tower_refined_variable_unmarked_entry_ENTIRE_signed_census
      vertices header marks fresh depth proper hit consume
    rw [marked_tower_refined_unmarked_entry_ENTIRE_pool_length vertices marks fresh freshUnmarked] at census
    have size : vertices.elements.length-selectionSize vertices.elements marks-1=
        (vertices.elements.length-1)-selectionSize vertices.elements marks := by omega
    rw [size] at census
    exact census

/-- Join the mixed entry convention to the FULL numeric physical-profile
source formula over the ENTIRE original returned graph domain at every
sufficient fuel. Actual child graph sums are retained inside the dictionary. -/
theorem marked_tower_finite_refined_ENTIRE_mixed_entry_ALL_numeric_profiles_source_census
    (fuel : Nat) (bound : 2*vertices.elements.length≤fuel+1)
    (proper : header≠fresh) (freshUnmarked : ¬marks fresh)
    (entryColor : entryMarked=decide (marks header))
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((if entryMarked then 1 else (vertices.elements.length-1)-selectionSize vertices.elements marks : Nat) : Int)*
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map (fun profile =>
        markedTowerFiniteRefinedNumericProfileSourceObservation fuel vertices header marks fresh depth profile consume)).sum=
      ((markedTowerRefinedMixedEntryStockListing vertices header marks fresh depth entryMarked).elements.map
        (fun data => consume (markedTowerRefinedMixedEntryStockSignature vertices header marks fresh depth entryMarked data))).sum := by
  rw [marked_tower_finite_refined_ENTIRE_original_graph_ALL_numeric_profiles_source_census
    fuel vertices header marks fresh depth bound consume]
  exact (marked_tower_refined_mixed_entry_ENTIRE_signed_census vertices header marks fresh depth entryMarked
    proper freshUnmarked entryColor consume).symm

/-- Every full mixed-entry output key, including absent keys, has its exact
nonnegative original graph/independent-entry fiber cardinality. -/
theorem marked_tower_finite_refined_ENTIRE_mixed_entry_ALL_numeric_profiles_source_fiber
    (fuel : Nat) (bound : 2*vertices.elements.length≤fuel+1)
    (proper : header≠fresh) (freshUnmarked : ¬marks fresh)
    (entryColor : entryMarked=decide (marks header))
    (wanted : MarkedTowerRefinedSourceSignature) :
    ((if entryMarked then 1 else (vertices.elements.length-1)-selectionSize vertices.elements marks : Nat) : Int)*
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map (fun profile =>
        markedTowerFiniteRefinedNumericProfileSourceObservation fuel vertices header marks fresh depth profile
          (fun signature => if signature=wanted then 1 else 0))).sum=
      (finiteCardinality ⟨subtypeListing (markedTowerRefinedMixedEntryStockListing vertices header marks fresh depth entryMarked)
        (fun data => markedTowerRefinedMixedEntryStockSignature vertices header marks fresh depth entryMarked data=wanted)⟩ : Int) :=
  (marked_tower_finite_refined_ENTIRE_mixed_entry_ALL_numeric_profiles_source_census vertices header marks fresh depth entryMarked
    fuel bound proper freshUnmarked entryColor (fun signature => if signature=wanted then 1 else 0)).trans
    (finite_listing_indicator_count_integer _ _)

end RefinedMixedEntryCensus

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u v

/-- Actual singleton hierarchy positions; internal fat-cell entries are excluded. -/
def MarkedTowerHierarchyFreePosition {C : Type u} (E : C → C → Prop)
    (header : C) (marks : C → Prop) (a : C) : Prop :=
  a≠header ∧ ¬marks a ∧ HierarchyDescent E (fun _ => True) header (fun b => b=a) a

/-- The hard/free split retains recursive unmarked entries as hard shooters. -/
noncomputable def markedTowerRefinedHierarchySignature {C : Type u}
    (vertices : FiniteListing C) (E : C → C → Prop) (header : C) (marks : C → Prop)
    (fresh : C) (depth : Nat) (route : C → Option (Fin depth)) : MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedPhysicalParentSignature (subtypeListing vertices (fun a => some fresh≠some a))
    (fun a => ¬MarkedTowerHierarchyFreePosition E header marks a.val) (fun a => route a.val)
    (fun a => levelActualNonReturnDegree vertices E (some fresh) a.val)

theorem marked_tower_hierarchy_free_ENTIRE_relabel_forward
    {C : Type u} {D : Type v} (target : FiniteListing D)
    {E : C → C → Prop} {F : D → D → Prop} (iso : GraphIso E F)
    (header : C) (otherHeader : D) (roots : iso.forward header=otherHeader)
    (marks : C → Prop) (otherMarks : D → Prop)
    (marked : ∀ a,marks a ↔ otherMarks (iso.forward a)) (a : C)
    (free : MarkedTowerHierarchyFreePosition E header marks a) :
    MarkedTowerHierarchyFreePosition F otherHeader otherMarks (iso.forward a) := by
  have descent := marked_tower_region_ENTIRE_descent_relabel target iso (fun _ => True)
    (fun b => b=a) header a free.2.2
  have singleton : (fun b => iso.backward b=a)=(fun b => b=iso.forward a) := by
    funext b
    apply propext
    exact ⟨fun same => (iso.right_inverse b).symm.trans (congrArg iso.forward same),
      fun same => (congrArg iso.backward same).trans (iso.left_inverse a)⟩
  rw [roots,singleton] at descent
  exact ⟨fun same => free.1 (iso_injective iso (same.trans roots.symm)),
    fun mark => free.2.1 ((marked a).mpr mark),descent⟩

theorem marked_tower_hierarchy_free_ENTIRE_relabel_iff
    {C : Type u} {D : Type v} (vertices : FiniteListing C) (target : FiniteListing D)
    {E : C → C → Prop} {F : D → D → Prop} (iso : GraphIso E F)
    (header : C) (otherHeader : D) (roots : iso.forward header=otherHeader)
    (marks : C → Prop) (otherMarks : D → Prop)
    (marked : ∀ a,marks a ↔ otherMarks (iso.forward a)) (a : C) :
    MarkedTowerHierarchyFreePosition E header marks a ↔
      MarkedTowerHierarchyFreePosition F otherHeader otherMarks (iso.forward a) := by
  constructor
  · exact marked_tower_hierarchy_free_ENTIRE_relabel_forward target iso header otherHeader roots marks otherMarks marked a
  · intro free
    have back := marked_tower_hierarchy_free_ENTIRE_relabel_forward vertices iso.symm otherHeader header
      ((congrArg iso.backward roots).symm.trans (iso.left_inverse header)) otherMarks marks
      (fun b => by simpa only [GraphIso.symm,iso.right_inverse] using (marked (iso.backward b)).symm)
      (iso.forward a) free
    simpa only [GraphIso.symm,iso.left_inverse] using back

/-- The selected full key is invariant under BOTH physical graph maps. -/
theorem marked_tower_refined_hierarchy_ENTIRE_signature_transport
    {C : Type u} {D : Type v} (vertices : FiniteListing C) (target : FiniteListing D)
    {E : C → C → Prop} {F : D → D → Prop} (iso : GraphIso E F)
    (header : C) (otherHeader : D) (roots : iso.forward header=otherHeader)
    (marks : C → Prop) (otherMarks : D → Prop)
    (marked : ∀ a,marks a ↔ otherMarks (iso.forward a))
    (fresh : C) (otherFresh : D) (returns : iso.forward fresh=otherFresh)
    (depth : Nat) (route : C → Option (Fin depth)) (otherRoute : D → Option (Fin depth))
    (routes : ∀ a,otherRoute (iso.forward a)=route a) :
    markedTowerRefinedHierarchySignature vertices E header marks fresh depth route=
      markedTowerRefinedHierarchySignature target F otherHeader otherMarks otherFresh depth otherRoute := by
  let labels : LabelIso C D := ⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
  let ordinary := markedSubtypeLabels labels (fun a => some fresh≠some a)
    (fun b => some otherFresh≠some b) (fun a => by
      rw [←returns]
      exact not_congr ⟨fun h => congrArg some (iso_injective iso (Option.some.inj h)),
        fun h => congrArg some (congrArg iso.forward (Option.some.inj h))⟩)
  apply marked_tower_refined_physical_parent_ENTIRE_transport depth _ _ ordinary
  · intro a
    exact not_congr (marked_tower_hierarchy_free_ENTIRE_relabel_iff vertices target iso
      header otherHeader roots marks otherMarks marked a.val).symm
  · intro a; exact routes a.val
  · intro a
    have degree := level_actual_nonreturn_degree_iso vertices target iso (some fresh) a.val
    change levelActualNonReturnDegree target F (some (iso.forward fresh)) (iso.forward a.val)=_ at degree
    rw [returns] at degree
    exact degree

/-- The entire original hierarchy-selected key uses the independently proved
physical positions, rather than declaring every unmarked vertex inflatable. -/
theorem marked_tower_refined_hierarchy_ENTIRE_physical_positions
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (marks : C → Prop) (fresh : C) (depth : Nat) (route : C → Option (Fin depth)) :
    markedTowerRefinedHierarchySignature vertices (markedTowerPhysicalTreeRelation (.node frame sources children))
      (frame.entry frame.root) marks fresh depth route=
      markedTowerRefinedPhysicalParentSignature (subtypeListing vertices (fun a => some fresh≠some a))
        (fun a => ¬MarkedTowerPhysicalInflatablePosition frame children marks a.val) (fun a => route a.val)
        (fun a => levelActualNonReturnDegree vertices (markedTowerPhysicalTreeRelation (.node frame sources children))
          (some fresh) a.val) := by
  apply marked_tower_refined_physical_parent_ENTIRE_transport depth _ _ (LabelIso.identity _)
  · intro a
    apply not_congr
    have actual := marked_tower_physical_ENTIRE_original_inflatable_positions vertices frame sources children body marks a.val
    rw [←marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body]
    exact actual.symm
  · intro a; rfl
  · intro a; rfl

/-- At an actual thin cell the hierarchy condition is exactly singleton
membership, so the own-slot free population is the literal unmarked nonheader
population. Fat-cell entries do not enter this conclusion. -/
theorem marked_tower_hierarchy_ENTIRE_thin_free_position
    {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (marks : C → Prop) (a : C) (thin : ¬MarkedTowerPhysicalCellFat frame (frame.owner a)) :
    MarkedTowerPhysicalInflatablePosition frame children marks a ↔
      a≠frame.entry frame.root ∧ ¬marks a := by
  have point : frame.entry (frame.owner a)=a :=
    marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame (frame.owner a) thin ⟨a,rfl⟩
  have singleton : (fun b => frame.owner b=frame.owner a)=(fun b => b=a) := by
    funext b
    apply propext
    constructor
    · intro owned
      exact (marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame (frame.owner a) thin ⟨b,owned⟩).symm.trans point
    · intro same; rw [same]
  constructor
  · intro free
    exact ⟨fun same => free.1 ((congrArg frame.owner same).trans (frame.entryIn frame.root)),free.2.1⟩
  · rintro ⟨proper,unmarked⟩
    refine ⟨fun same => proper (point.symm.trans (congrArg frame.entry same)),unmarked,?_⟩
    rw [singleton,point]
    exact .self

/-- A genuine fat-cell entry is hard even when physically unmarked. -/
theorem marked_tower_hierarchy_ENTIRE_fat_entry_not_free
    {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (marks : C → Prop) (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    ¬MarkedTowerPhysicalInflatablePosition frame children marks (frame.entry q) := by
  intro free
  have descent := free.2.2
  simp only [frame.entryIn] at descent
  rcases descent_top_or_outside descent with ⟨same,_⟩ | outside
  · obtain ⟨a,b,ha,hb,different⟩ := fat
    have first : a=frame.entry q := (Iff.of_eq (congrFun same a)).mpr ha
    have second : b=frame.entry q := (Iff.of_eq (congrFun same b)).mpr hb
    exact different (first.trans second.symm)
  · exact outside rfl

/-- Whole original hierarchy keys survive the already protected arbitrary-depth
returned-graph maps, including all hard shooters and selected degrees. -/
theorem marked_tower_refined_original_hierarchy_ENTIRE_relabel_signature
    {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (fresh : C) (otherFresh : D) (depth : Nat)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : labels.forward fresh=otherFresh)
    (data : MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices header marks fresh depth) :
    markedTowerRefinedHierarchySignature vertices data.fst.val.val.val header marks fresh depth data.snd.val=
      let other := (markedTowerRefinedOriginalReturnedTagRelabelLabels vertices target labels header otherHeader marks otherMarks
        fresh otherFresh depth roots marked returns).forward data
      markedTowerRefinedHierarchySignature target other.fst.val.val.val otherHeader otherMarks otherFresh depth other.snd.val := by
  let other := (markedTowerRefinedOriginalReturnedTagRelabelLabels vertices target labels header otherHeader marks otherMarks
    fresh otherFresh depth roots marked returns).forward data
  have coordinates := marked_tower_refined_original_returned_tag_relabel_ENTIRE_coordinates vertices target labels
    header otherHeader marks otherMarks fresh otherFresh depth roots marked returns data
  let graph : GraphIso data.fst.val.val.val other.fst.val.val.val :=
    ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,coordinates.1⟩
  exact marked_tower_refined_hierarchy_ENTIRE_signature_transport vertices target graph header otherHeader roots
    marks otherMarks marked fresh otherFresh returns depth data.snd.val other.snd.val coordinates.2

section HierarchyWholeSources
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
variable (root : frame.entry frame.root=header)

noncomputable def markedTowerFiniteHierarchyUnindexedSignature
    (data : MarkedTowerFiniteRefinedNativeTaggedParents fuel vertices frame header marks (some fresh) depth fresh) :
    MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedHierarchySignature vertices
    (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks (some fresh)
      (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks (some fresh) data.fst.val)))
    header marks fresh depth data.snd.val

noncomputable def markedTowerFiniteHierarchyFULLKeyNativeSignature
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
    (data : MarkedTowerFiniteWholeNativeParentTags fuel vertices frame marks (some fresh) header indexing key depth fresh) :
    MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedHierarchySignature vertices
    (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks (some fresh)
      (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks (some fresh) data.snd.val.val.val)))
    header marks fresh depth data.fst

/-- The graph is reassembled from independently supplied outer arcs, returned
children and covered source columns before its hierarchy is inspected. -/
noncomputable def markedTowerFiniteHierarchyFULLKeySourceSignature
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
    (data : MarkedTowerFiniteWholeFULLKeySourceParentTags fuel vertices frame marks (some fresh) indexing key depth) :
    MarkedTowerRefinedSourceSignature :=
  let parent := (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks (some fresh) header root).backward
    ⟨data.fst.val,data.snd.fst,data.snd.snd.fst⟩
  markedTowerRefinedHierarchySignature vertices
    (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks (some fresh)
      (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks (some fresh) parent.val)))
    header marks fresh depth data.snd.snd.snd.val

theorem marked_tower_finite_hierarchy_ENTIRE_source_native_signature
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
    (data : MarkedTowerFiniteWholeNativeParentTags fuel vertices frame marks (some fresh) header indexing key depth fresh) :
    markedTowerFiniteHierarchyFULLKeySourceSignature fuel vertices frame header marks fresh depth root indexing key
      ((markedTowerFiniteWholeNativeSourceParentTagLabels fuel vertices frame marks (some fresh) header root
        indexing key depth fresh rfl).forward data)=
      markedTowerFiniteHierarchyFULLKeyNativeSignature fuel vertices frame header marks fresh depth indexing key data := by
  have recovered := marked_tower_finite_refined_ENTIRE_native_source_parent_recovery
    fuel vertices frame header marks (some fresh) root indexing key depth fresh rfl data
  change markedTowerRefinedHierarchySignature vertices
    (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks (some fresh)
      (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks (some fresh)
        ((markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks (some fresh) header root).backward _).val))) _ _ _ _ _=_
  dsimp only at recovered
  rw [recovered]
  rfl

/-- A raw independently allocated source census with the actual selected key.
This is not yet the production recursive numeric W contraction. -/
noncomputable def markedTowerFiniteHierarchyFULLKeySourceDictionary
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce ((markedTowerFiniteRefinedWholeFULLKeySourceParentTagsListing fuel vertices frame marks
    (some fresh) indexing key depth).elements.map (fun data =>
      (markedTowerFiniteHierarchyFULLKeySourceSignature fuel vertices frame header marks fresh depth root indexing key data,1)))

theorem marked_tower_finite_hierarchy_ENTIRE_FULL_key_source_census
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteHierarchyFULLKeySourceDictionary fuel vertices frame header marks fresh depth root indexing key) consume=
      ((markedTowerFiniteRefinedWholeNativeParentTagsListing fuel vertices frame header marks (some fresh)
        indexing key depth fresh).elements.map (fun data => consume
          (markedTowerFiniteHierarchyFULLKeyNativeSignature fuel vertices frame header marks fresh depth indexing key data))).sum := by
  rw [markedTowerFiniteHierarchyFULLKeySourceDictionary,weighted_table_coalesce_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]
  exact (weighted_sum_relabel_integer
    (markedTowerFiniteRefinedWholeNativeParentTagsListing fuel vertices frame header marks (some fresh) indexing key depth fresh)
    (markedTowerFiniteRefinedWholeFULLKeySourceParentTagsListing fuel vertices frame marks (some fresh) indexing key depth)
    (markedTowerFiniteWholeNativeSourceParentTagLabels fuel vertices frame marks (some fresh) header root indexing key depth fresh rfl)
    _ _ (fun data => congrArg consume (marked_tower_finite_hierarchy_ENTIRE_source_native_signature
      fuel vertices frame header marks fresh depth root indexing key data).symm)).symm

/-- The reverse source map retains the selected key as well; the source
population is independently supplied before reconstruction. -/
theorem marked_tower_finite_hierarchy_ENTIRE_source_native_signature_backward
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
    (data : MarkedTowerFiniteWholeFULLKeySourceParentTags fuel vertices frame marks (some fresh) indexing key depth) :
    markedTowerFiniteHierarchyFULLKeySourceSignature fuel vertices frame header marks fresh depth root indexing key data=
      markedTowerFiniteHierarchyFULLKeyNativeSignature fuel vertices frame header marks fresh depth indexing key
        ((markedTowerFiniteWholeNativeSourceParentTagLabels fuel vertices frame marks (some fresh) header root
          indexing key depth fresh rfl).backward data) := by
  have same := marked_tower_finite_hierarchy_ENTIRE_source_native_signature fuel vertices frame header marks fresh depth root
    indexing key ((markedTowerFiniteWholeNativeSourceParentTagLabels fuel vertices frame marks (some fresh) header root
      indexing key depth fresh rfl).backward data)
  rw [LabelIso.right_inverse] at same
  exact same

noncomputable def markedTowerFiniteHierarchyALLFULLKeysSourceDictionary
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.flatMap
      (fun key => markedTowerFiniteHierarchyFULLKeySourceDictionary fuel vertices frame header marks fresh depth root indexing key))

theorem marked_tower_finite_hierarchy_ENTIRE_ALL_keys_source_census
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteHierarchyALLFULLKeysSourceDictionary fuel vertices frame header marks fresh depth root indexing) consume=
      ((markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame header marks (some fresh) depth fresh).elements.map
        (fun data => consume (markedTowerFiniteHierarchyUnindexedSignature fuel vertices frame header marks fresh depth data))).sum := by
  rw [markedTowerFiniteHierarchyALLFULLKeysSourceDictionary,weighted_table_coalesce_observation]
  change (_ : List Int).sum=_
  rw [flat_map_weight_sum_integer]
  change ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
      weightedTableObservation (markedTowerFiniteHierarchyFULLKeySourceDictionary
        fuel vertices frame header marks fresh depth root indexing key) consume)).sum=_
  simp only [marked_tower_finite_hierarchy_ENTIRE_FULL_key_source_census]
  let keys := levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))
  let stocks := fun key => markedTowerFiniteRefinedWholeNativeParentTagsListing
    fuel vertices frame header marks (some fresh) indexing key depth fresh
  apply (weighted_sigma_sum_integer keys stocks (fun data => consume
    (markedTowerFiniteHierarchyFULLKeyNativeSignature fuel vertices frame header marks fresh depth indexing data.fst data.snd))).symm.trans
  exact weighted_sum_relabel_integer (sigmaListing keys stocks)
    (markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame header marks (some fresh) depth fresh)
    (markedTowerFiniteRefinedNativeFULLKeyPartitionLabels fuel vertices frame header marks (some fresh) depth fresh indexing)
    _ _ (fun _ => rfl)

/-- Every actual independent child naming and every original FULL-key bin;
only naming multiplicity is divided out. -/
noncomputable def markedTowerFiniteHierarchyALLChildNamingsSourceDictionary :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce ((markedTowerFiniteNativeChildIndexingListing frame).elements.flatMap
    (fun indexing => markedTowerFiniteHierarchyALLFULLKeysSourceDictionary
      fuel vertices frame header marks fresh depth root indexing))

theorem marked_tower_finite_hierarchy_ENTIRE_ALL_child_namings_source_census
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteHierarchyALLChildNamingsSourceDictionary fuel vertices frame header marks fresh depth root) consume=
      (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)*
        ((markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame header marks (some fresh) depth fresh).elements.map
          (fun data => consume (markedTowerFiniteHierarchyUnindexedSignature fuel vertices frame header marks fresh depth data))).sum := by
  rw [markedTowerFiniteHierarchyALLChildNamingsSourceDictionary,weighted_table_coalesce_observation]
  change (_ : List Int).sum=_
  rw [flat_map_weight_sum_integer]
  change ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
    weightedTableObservation (markedTowerFiniteHierarchyALLFULLKeysSourceDictionary
      fuel vertices frame header marks fresh depth root indexing) consume)).sum=_
  simp only [marked_tower_finite_hierarchy_ENTIRE_ALL_keys_source_census]
  rw [finite_listing_constant_integer,marked_tower_finite_native_ENTIRE_ALL_child_indexings_J_factorial,Int.mul_comm]

/-- Each selected full key has the exact independent source numerator and
zero remainder after ALL actual key bins and child namings are summed. -/
theorem marked_tower_finite_hierarchy_ENTIRE_ALL_child_namings_source_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    let count := (finiteCardinality ⟨subtypeListing
      (markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame header marks (some fresh) depth fresh)
      (fun data => markedTowerFiniteHierarchyUnindexedSignature fuel vertices frame header marks fresh depth data=wanted)⟩ : Int)
    let numerator := weightedTableLookup
      (markedTowerFiniteHierarchyALLChildNamingsSourceDictionary fuel vertices frame header marks fresh depth root) wanted
    let names := (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)
    numerator=names*count ∧ numerator/names=count ∧ numerator%names=0 := by
  dsimp only
  have census := (marked_tower_finite_hierarchy_ENTIRE_ALL_child_namings_source_census
    fuel vertices frame header marks fresh depth root (fun signature => if signature=wanted then 1 else 0)).trans
      (congrArg (fun total : Int =>
        (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)*total)
        (finite_listing_indicator_count_integer _ _))
  change weightedTableLookup
    (markedTowerFiniteHierarchyALLChildNamingsSourceDictionary fuel vertices frame header marks fresh depth root) wanted=_ at census
  refine ⟨census,?_⟩
  rw [census]
  have positive : (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)≠0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _))
  exact ⟨Int.mul_ediv_cancel_left _ positive,Int.mul_emod_right _ _⟩

end HierarchyWholeSources

section HierarchyOriginalSourceCensus
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)

noncomputable def markedTowerRefinedOriginalHierarchySignature
    (data : MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices header marks fresh depth) :
    MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedHierarchySignature vertices data.fst.val.val.val header marks fresh depth data.snd.val

theorem marked_tower_finite_hierarchy_ENTIRE_ALL_shape_original_signature
    (bound : 2*vertices.elements.length≤fuel+1)
    (data : MarkedTowerFiniteRefinedALLShapeTaggedParents fuel vertices header marks fresh depth) :
    markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth
      ((markedTowerFiniteRefinedALLShapeOriginalTaggedGraphLabels fuel vertices header marks fresh depth bound).forward data)=
      markedTowerFiniteHierarchyUnindexedSignature fuel vertices
        (markedTowerFiniteEntryShapeFrame vertices data.fst.val) header marks fresh depth data.snd := rfl

/-- ALL independently assembled source allocations, all actual returned children
and all physical shapes count the ENTIRE original hierarchy-selected graph/tag
domain at every sufficient fuel. No grammar hypothesis supplies the population. -/
theorem marked_tower_finite_hierarchy_ENTIRE_original_graph_source_census
    (bound : 2*vertices.elements.length≤fuel+1) (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerFiniteNativeShapeListing vertices header marks (some fresh)).elements.map (fun shape =>
      let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
      weightedTableObservation
        (markedTowerFiniteHierarchyALLChildNamingsSourceDictionary fuel vertices frame header marks fresh depth shape.property.1) consume /
          (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int))).sum=
      ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
        (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum := by
  have shapeCount : ∀ shape : MarkedTowerFiniteNativeShape vertices header marks (some fresh),
      let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
      weightedTableObservation
        (markedTowerFiniteHierarchyALLChildNamingsSourceDictionary fuel vertices frame header marks fresh depth shape.property.1) consume /
          (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)=
        ((markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame header marks (some fresh) depth fresh).elements.map
          (fun data => consume (markedTowerFiniteHierarchyUnindexedSignature fuel vertices frame header marks fresh depth data))).sum := by
    intro shape
    dsimp only
    rw [marked_tower_finite_hierarchy_ENTIRE_ALL_child_namings_source_census]
    apply Int.mul_ediv_cancel_left
    exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _))
  refine (congrArg List.sum (List.map_congr_left (fun shape _ => shapeCount shape))).trans ?_
  have grouped := weighted_sigma_sum_integer
    (markedTowerFiniteNativeShapeListing vertices header marks (some fresh))
    (fun shape => markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks (some fresh) depth fresh)
    (fun data => consume (markedTowerFiniteHierarchyUnindexedSignature fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices data.fst.val) header marks fresh depth data.snd))
  apply grouped.symm.trans
  exact weighted_sum_relabel_integer
    (markedTowerFiniteRefinedALLShapeTaggedParentsListing fuel vertices header marks fresh depth)
    (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
    (markedTowerFiniteRefinedALLShapeOriginalTaggedGraphLabels fuel vertices header marks fresh depth bound)
    _ _ (fun _ => rfl)

theorem marked_tower_finite_hierarchy_ENTIRE_original_graph_source_fiber
    (bound : 2*vertices.elements.length≤fuel+1) (wanted : MarkedTowerRefinedSourceSignature) :
    ((markedTowerFiniteNativeShapeListing vertices header marks (some fresh)).elements.map (fun shape =>
      let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
      weightedTableLookup
        (markedTowerFiniteHierarchyALLChildNamingsSourceDictionary fuel vertices frame header marks fresh depth shape.property.1) wanted /
          (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int))).sum=
      (finiteCardinality ⟨subtypeListing (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
        (fun data => markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_finite_hierarchy_ENTIRE_original_graph_source_census fuel vertices header marks fresh depth bound
    (fun signature => if signature=wanted then 1 else 0)).trans (finite_listing_indicator_count_integer _ _)

end HierarchyOriginalSourceCensus
end ReducibleFlow.Formal


/-! FR555: actual child hierarchies and complete selected-key source contraction. -/

set_option autoImplicit false
set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

theorem marked_tower_hierarchy_ENTIRE_return_body_free_iff
    {C : Type u} (vertices : FiniteListing C) (root : C)
    (returned : SelfcoreTowerReturnGraph C root) (marks : C → Prop) (a : C) :
    MarkedTowerHierarchyFreePosition (fun b c => returned.graph.val (some b) (some c)) root marks a ↔
      MarkedTowerHierarchyFreePosition returned.graph.val (some root)
        (fun v => match v with | none => False | some b => marks b ∧ b≠root) (some a) := by
  constructor
  · rintro ⟨different,unmarked,descent⟩
    have lifted := selfcore_return_body_ALL_proper_hierarchy_regions_lift root returned vertices
      (fun b => b=a) a descent (fun same => different same.symm)
    have region : selfcoreReturnBodyRegion (fun b => b=a)=(fun v => v=some a) := by
      funext v
      cases v <;> simp [selfcoreReturnBodyRegion]
    change HierarchyDescent returned.graph.val (fun _ => True) (some root)
      (selfcoreReturnBodyRegion (fun b => b=a)) (some a) at lifted
    rw [region] at lifted
    exact ⟨fun same => different (Option.some.inj same),fun mark => unmarked mark.1,lifted⟩
  · rintro ⟨different,unmarked,descent⟩
    have neq : a≠root := fun same => different (congrArg some same)
    refine ⟨neq,fun mark => unmarked ⟨mark,neq⟩,?_⟩
    rcases selfcore_return_body_ENTIRE_hierarchy_projection vertices root returned
      (fun v => v=some a) (some a) descent with ⟨whole,_⟩ | ⟨_,fresh⟩ | ⟨P,p,region,entry,body⟩
    · have impossible : (none : Option C)=some a := (Iff.of_eq (congrFun whole none)).mpr trivial
      cases impossible
    · cases fresh
    · have point : p=a := (Option.some.inj entry).symm
      have single : P=(fun b => b=a) := by
        funext b
        have coordinate := congrFun region (some b)
        exact propext (by simpa only [selfcoreReturnBodyRegion,Option.some.injEq] using (Iff.of_eq coordinate).symm)
      rw [point,single] at body
      exact body

theorem marked_tower_hierarchy_ENTIRE_fat_body_free_iff
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (marks : C → Prop) (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (a : SelfcoreTowerCell frame.owner q) :
    MarkedTowerPhysicalInflatablePosition frame children marks a.val ↔
      MarkedTowerHierarchyFreePosition
        (fun b c : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation (children q fat) (some b) (some c))
        ⟨frame.entry q,frame.entryIn q⟩ (fun b => marks b.val) a := by
  let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
  let point : SelfcoreTowerCell frame.owner q := ⟨frame.entry q,frame.entryIn q⟩
  have relation : inducedRelation data.internal (fun b => frame.owner b=q)=
      (fun b c : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation (children q fat) (some b) (some c)) := by
    funext b c
    exact propext (marked_tower_physical_tree_internal_ALL_cell_edges frame children q fat b c)
  constructor
  · intro free
    have different : a≠point := by
      intro same
      have value : a.val=frame.entry q := congrArg Subtype.val same
      rw [value] at free
      exact marked_tower_hierarchy_ENTIRE_fat_entry_not_free frame children marks q fat free
    have descent := free.2.2
    rw [a.property] at descent
    obtain ⟨member,native⟩ := selfcore_physical_cell_hierarchy_descents_native_subtype vertices point a.val descent
    change HierarchyDescent (inducedRelation data.internal (fun b => frame.owner b=q))
      (fun _ => True) point (fun b => b.val=a.val) ⟨a.val,member⟩ at native
    have single : (fun b : SelfcoreTowerCell frame.owner q => b.val=a.val)=(fun b => b=a) := by
      funext b
      exact propext Subtype.ext_iff.symm
    rw [relation,single] at native
    exact ⟨different,free.2.1,native⟩
  · rintro ⟨different,unmarked,descent⟩
    have proper : q≠frame.root := by
      intro same
      obtain ⟨b,c,hb,hc,ne⟩ := fat
      exact ne ((frame.singletonRoot b (hb.trans same)).trans (frame.singletonRoot c (hc.trans same)).symm)
    have flow : FlowOn data.internal (fun b => frame.owner b=q) point.val := by
      intro b member
      have path := data.internal_strong point.val b (point.property.trans member.symm)
      simpa only [point.property] using path
    have hierarchy : EntryHierarchy data.internal (fun b => frame.owner b=q) point.val := by
      apply hu_has_hierarchy_bounded vertices.elements vertices.complete vertices.elements.length vertices.elements
        (fun b => frame.owner b=q) point.val (Nat.le_refl _) (fun b _ => vertices.complete b) point.property
      · intro b c outside inside edge
        exact False.elim (outside ((data.internal_supported b c edge).trans inside))
      · exact flow
      · exact data.internal_hu q
    rw [←relation] at descent
    have lifted := original_native_subtype_hierarchy_descent_ambient_lift point hierarchy flow (fun b => b=a) a descent
    have single : nativeHierarchyRegionImage (fun b => frame.owner b=q) (fun b => b=a)=(fun b => b=a.val) := by
      funext b
      apply propext
      constructor
      · rintro ⟨member,same⟩; exact congrArg Subtype.val same
      · intro same
        subst b
        exact ⟨a.property,rfl⟩
    rw [single] at lifted
    refine ⟨fun same => proper (a.property.symm.trans same),unmarked,?_⟩
    rw [a.property]
    exact lifted

section HierarchyMaskedChildSource
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (depth : Nat)
variable (tag : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Fin (depth+1))
variable (hardMask : SelfcoreTowerCell frame.owner q → Prop)
variable (degree : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Nat)

noncomputable def markedTowerFiniteHardMaskChildSourceKey
    (source : {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q fat depth //
      source.val.2=tag}) : MarkedTowerRefinedLiftKey :=
  markedTowerRefinedShooterLiftKey (fun a => hardMask a.val) tag
    (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) degree
    (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
    ((markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q fat depth tag).forward source).val

/-- The full tracked source fiber, with the literal native return-bit guard.
The independent physical child/source stock is used, retaining every degree bin. -/
theorem marked_tower_finite_hierarchy_ENTIRE_masked_source_consumer
    (consume : MarkedTowerRefinedLiftKey → Int) :
    let pool := markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat
    let targets := markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q
    let hard := fun a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat => hardMask a.val
    (if ((∃ a,tag a≠Fin.last depth) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true) then
      weightedTableObservation (markedTowerRefinedLift targets.elements.length
        (markedTowerRefinedShooterPassWords hard tag pool degree)
        (subtypeListing pool (fun a => hard a ∧ tag a=Fin.last depth)).elements.length
        (subtypeListing pool (fun a => hard a ∧ tag a≠Fin.last depth)).elements.length
        (markedTowerRefinedShooterLastWord hard tag pool degree)) consume else 0)=
      ((markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children q fat depth tag).elements.map
        (fun source => consume (markedTowerFiniteHardMaskChildSourceKey fuel vertices frame marks ret outer children q fat depth tag hardMask degree source))).sum := by
  dsimp only
  let pool := markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat
  let targets := markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q
  let hard := fun a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat => hardMask a.val
  let allowed := (∃ a,tag a≠Fin.last depth) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true
  let labels := markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q fat depth tag
  have relabel := weighted_sum_relabel_integer
    (markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children q fat depth tag)
    (subtypeListing (exitLiftEdgesListing targets pool (fun a => tag a=Fin.last depth)) (fun _ => allowed)) labels
    (fun source => consume (markedTowerFiniteHardMaskChildSourceKey fuel vertices frame marks ret outer children q fat depth tag hardMask degree source))
    (fun edges => consume (markedTowerRefinedShooterLiftKey hard tag pool degree targets edges.val)) (fun _ => rfl)
  have masked := weighted_subtype_sum_integer
    (exitLiftEdgesListing targets pool (fun a => tag a=Fin.last depth)) (fun _ => allowed)
    (fun edges => consume (markedTowerRefinedShooterLiftKey hard tag pool degree targets edges))
  have relabel := relabel.trans masked
  have lift := marked_tower_refined_shooter_lift_ENTIRE_edges_consumer hard tag pool degree targets consume
  change (if allowed then weightedTableObservation (markedTowerRefinedLift targets.elements.length
    (markedTowerRefinedShooterPassWords hard tag pool degree)
    (subtypeListing pool (fun a => hard a ∧ tag a=Fin.last depth)).elements.length
    (subtypeListing pool (fun a => hard a ∧ tag a≠Fin.last depth)).elements.length
    (markedTowerRefinedShooterLastWord hard tag pool degree)) consume else 0)=_
  by_cases yes : allowed
  · simp only [yes,ite_true] at relabel ⊢
    exact lift.trans relabel.symm
  · simp only [yes,ite_false] at relabel ⊢
    exact (relabel.trans (sum_map_zero_integer _)).symm

/-- One exact physical W-signature contracts through the literal source
child_options branch to the ENTIRE independent native source-column stock.
This includes the actual return guard, hard prefix, sorted settled union,
zero-lift skip and all output collisions. -/
theorem marked_tower_finite_hierarchy_ENTIRE_masked_child_option_source
    (settled : List Nat) (consume : MarkedTowerRefinedSourceSignature → Int) :
    let pool := markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat
    let targets := markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q
    let hard := fun a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat => hardMask a.val
    let hp := markedTowerRefinedShooterHardPrefix hard tag pool
    weightedTableObservation (markedTowerRefinedChildOptionAt targets.elements.length depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q)
      (markedTowerRefinedShooterHardVector hard tag pool,markedTowerRefinedShooterFreeVector hard tag pool degree,settled)) consume=
      ((markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children q fat depth tag).elements.map
        (fun source =>
          let lifted := markedTowerFiniteHardMaskChildSourceKey fuel vertices frame marks ret outer children q fat depth tag hardMask degree source
          consume (hp,lifted.1,sortedMassList (settled++lifted.2)))).sum := by
  dsimp only
  let pool := markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat
  let targets := markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q
  let hard := fun a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat => hardMask a.val
  have slices := marked_tower_refined_shooter_ENTIRE_source_slices hard tag pool degree
  have counts := marked_tower_refined_shooter_ENTIRE_source_counts hard tag pool degree
  have nonempty := marked_tower_refined_shooter_ENTIRE_source_nonempty hard tag pool degree
  have guard : (decide (0<(markedTowerRefinedShooterHardPrefix hard tag pool).sum+
      (((markedTowerRefinedShooterPassWords hard tag pool degree).map sortedMassList).map List.length).sum)=
      levelActualReturnShot outer.val (ret.map frame.owner) q) ↔
      ((∃ a,tag a≠Fin.last depth) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true) := by
    rw [←nonempty]
    cases levelActualReturnShot outer.val (ret.map frame.owner) q <;> simp
  change weightedTableObservation (markedTowerRefinedChildOptionAt targets.elements.length depth
    (levelActualReturnShot outer.val (ret.map frame.owner) q)
    (markedTowerRefinedShooterHardVector hard tag pool,markedTowerRefinedShooterFreeVector hard tag pool degree,settled)) consume=_
  unfold markedTowerRefinedChildOptionAt
  dsimp only
  rw [slices.1,slices.2.1,slices.2.2.1,slices.2.2.2]
  simp only [guard]
  have source := marked_tower_finite_hierarchy_ENTIRE_masked_source_consumer fuel vertices frame marks ret outer children q fat depth tag hardMask degree
    (fun lifted => consume (markedTowerRefinedShooterHardPrefix hard tag pool,lifted.1,sortedMassList (settled++lifted.2)))
  dsimp only at source
  by_cases allowed : (∃ a,tag a≠Fin.last depth) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true
  · rw [ite_eq_left allowed,weighted_table_pushforward_observation,weighted_table_remove_zeros_observation,
      marked_tower_refined_lift_ENTIRE_sorted_inputs,counts.1]
    simpa only [allowed,ite_true] using source
  · simpa only [allowed,ite_false,weightedTableObservation,List.map_nil,List.sum_nil] using source

end HierarchyMaskedChildSource

/-- Every full free-vector coordinate is read on the actual shooter pool. -/
theorem marked_tower_hierarchy_ENTIRE_shooter_free_vector
    {X : Type u} {depth : Nat} (hard : X → Prop) (tag : X → Fin (depth+1))
    (pool : FiniteListing X) (degree : X → Nat) :
    markedTowerRefinedShooterFreeVector hard tag pool degree=
      (finListing (depth+1)).elements.map (fun i => sortedMassList
        ((subtypeListing pool (fun a => ¬hard a ∧ tag a=i)).elements.map (fun a => degree a.val))) := by
  change _=(List.finRange (depth+1)).map _
  rw [List.finRange_succ_last,List.map_append,List.map_map]
  apply congrArg (fun earlier : List (List Nat) => earlier++[_])
  change ((finListing depth).elements.map _).map sortedMassList=_
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  apply sorted_mass_permutation_equal
  let labels : LabelIso
      {a : MarkedTowerRefinedPassFree hard tag // markedTowerRefinedPassIndex hard tag a=i}
      {a : X // ¬hard a ∧ tag a=i.castSucc} := {
    forward := fun a => ⟨a.val.val,a.val.property.1,Fin.ext (congrArg (fun j : Fin depth => j.val) a.property)⟩
    backward := fun a => ⟨⟨a.val,a.property.1,by
      intro last
      have bound := i.isLt
      have impossible : i.val=depth := congrArg Fin.val (a.property.2.symm.trans last)
      omega⟩,Fin.ext (congrArg (fun j : Fin (depth+1) => j.val) a.property.2)⟩
    left_inverse := by intro a; rfl
    right_inverse := by intro a; rfl }
  have word := (label_iso_listing_permutation
    (tagFiberListing (subtypeListing pool (fun a => ¬hard a ∧ tag a≠Fin.last depth)) (markedTowerRefinedPassIndex hard tag) i)
    (subtypeListing pool (fun a => ¬hard a ∧ tag a=i.castSucc)) labels).map (fun a => degree a.val)
  rw [List.map_map] at word
  exact word

noncomputable def markedTowerHierarchyShooterRoute {X : Type u} {depth : Nat}
    (shoot : X → Prop) (tag : {a : X // shoot a} → Fin depth) (a : X) : Option (Fin depth) :=
  if hit : shoot a then some (tag ⟨a,hit⟩) else none

theorem marked_tower_hierarchy_shooter_route_ENTIRE_some
    {X : Type u} {depth : Nat} (shoot : X → Prop)
    (tag : {a : X // shoot a} → Fin depth) (a : X) (i : Fin depth) :
    markedTowerHierarchyShooterRoute shoot tag a=some i ↔ ∃ hit : shoot a,tag ⟨a,hit⟩=i := by
  unfold markedTowerHierarchyShooterRoute
  by_cases hit : shoot a
  · rw [dite_eq_left hit,Option.some.injEq]
    exact ⟨fun same => ⟨hit,same⟩,fun ⟨_,same⟩ => same⟩
  · rw [dite_eq_right hit]
    constructor
    · intro impossible; cases impossible
    · rintro ⟨yes,_⟩; exact False.elim (hit yes)

theorem marked_tower_hierarchy_shooter_route_ENTIRE_none
    {X : Type u} {depth : Nat} (shoot : X → Prop)
    (tag : {a : X // shoot a} → Fin depth) (a : X) :
    markedTowerHierarchyShooterRoute shoot tag a=none ↔ ¬shoot a := by
  unfold markedTowerHierarchyShooterRoute
  by_cases hit : shoot a <;> simp [hit]

/-- The complete child input is the direct full-pool signature, including all
nonshooters and the mandatory last ancestor bin. -/
theorem marked_tower_hierarchy_ENTIRE_shooter_input_signature
    {X : Type u} {depth : Nat} (vertices : FiniteListing X) (hard shoot : X → Prop)
    (tag : {a : X // shoot a} → Fin (depth+1)) (degree : X → Nat) :
    (markedTowerRefinedShooterHardVector (fun a : {a : X // shoot a} => hard a.val) tag (subtypeListing vertices shoot),
      markedTowerRefinedShooterFreeVector (fun a : {a : X // shoot a} => hard a.val) tag
        (subtypeListing vertices shoot) (fun a => degree a.val),
      markedTowerRefinedPhysicalPriorSettledWord hard shoot vertices degree)=
      markedTowerRefinedPhysicalParentSignature vertices hard (markedTowerHierarchyShooterRoute shoot tag) degree := by
  rw [marked_tower_refined_shooter_ENTIRE_hard_vector_coordinates,marked_tower_hierarchy_ENTIRE_shooter_free_vector]
  let labels (color : X → Prop) (i : Fin (depth+1)) :
      LabelIso {a : {a : X // shoot a} // color a.val ∧ tag a=i}
        {a : X // color a ∧ markedTowerHierarchyShooterRoute shoot tag a=some i} := {
    forward := fun a => ⟨a.val.val,a.property.1,
      (marked_tower_hierarchy_shooter_route_ENTIRE_some shoot tag a.val.val i).mpr ⟨a.val.property,a.property.2⟩⟩
    backward := fun a => ⟨⟨a.val,((marked_tower_hierarchy_shooter_route_ENTIRE_some shoot tag a.val i).mp a.property.2).choose⟩,
      a.property.1,((marked_tower_hierarchy_shooter_route_ENTIRE_some shoot tag a.val i).mp a.property.2).choose_spec⟩
    left_inverse := by intro a; rfl
    right_inverse := by intro a; rfl }
  apply Prod.ext
  · apply List.map_congr_left
    intro i _
    exact bijection_listing_length _ _ (labels hard i).forward (labels hard i).backward
      (labels hard i).left_inverse (labels hard i).right_inverse
  · apply Prod.ext
    · apply List.map_congr_left
      intro i _
      have word := (label_iso_listing_permutation
        (subtypeListing (subtypeListing vertices shoot) (fun a => ¬hard a.val ∧ tag a=i))
        (subtypeListing vertices (fun a => ¬hard a ∧ markedTowerHierarchyShooterRoute shoot tag a=some i))
        (labels (fun a => ¬hard a) i)).map (fun a => degree a.val)
      apply sorted_mass_permutation_equal
      simpa only [labels,List.map_map,Function.comp_def] using word
    · unfold markedTowerRefinedPhysicalPriorSettledWord
      change sortedMassList _=sortedMassList _
      have predicate : (fun a => ¬hard a ∧ ¬shoot a)=
          (fun a => ¬hard a ∧ markedTowerHierarchyShooterRoute shoot tag a=none) := by
        funext a
        exact propext (and_congr_right (fun _ => (marked_tower_hierarchy_shooter_route_ENTIRE_none shoot tag a).symm))
      rw [predicate]


/-- Both maps identify the genuine child body with the entire ordinary pool;
the separately named fresh return is omitted exactly once. -/
def markedTowerHierarchyReturnOrdinaryLabels (X : Type u) :
    LabelIso X {v : Option X // some none≠some v} where
  forward a := ⟨some a,by intro same; cases Option.some.inj same⟩
  backward a := match a with
    | ⟨none,impossible⟩ => False.elim (impossible rfl)
    | ⟨some a,_⟩ => a
  left_inverse := by intro a; rfl
  right_inverse := by
    rintro ⟨a,ordinary⟩
    cases a with
    | none => exact False.elim (ordinary rfl)
    | some a => rfl

section HierarchyCompleteChild
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (depth : Nat)
variable (tag : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Fin (depth+1))

noncomputable def markedTowerFiniteHierarchyChildHardMask
    (a : SelfcoreTowerCell frame.owner q) : Prop :=
  ¬MarkedTowerHierarchyFreePosition
    (markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat))
    (some ⟨frame.entry q,frame.entryIn q⟩) (markedTowerFiniteNativeChildMarks frame marks q) (some a)

noncomputable def markedTowerFiniteHierarchyChildAncestorRoute
    (a : Option (SelfcoreTowerCell frame.owner q)) : Option (Fin (depth+1)) :=
  match a with
  | none => none
  | some a => markedTowerHierarchyShooterRoute
      (fun b => markedTowerPhysicalTreeRelation
        (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some b) none) tag a

/-- The incoming key uses the actual returned graph and all its hierarchy
positions, including hard unmarked entries and settled nonshooters. -/
noncomputable def markedTowerFiniteHierarchyChildInputSignature : MarkedTowerRefinedSourceSignature :=
  let pool := markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat
  let hard := markedTowerFiniteHierarchyChildHardMask fuel vertices frame marks children q fat
  let shoot := fun a : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation
    (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none
  let degree := markedTowerFiniteReturnedBodyPartialDegree fuel vertices frame marks children q fat
  (markedTowerRefinedShooterHardVector (fun a => hard a.val) tag pool,
    markedTowerRefinedShooterFreeVector (fun a => hard a.val) tag pool (fun a => degree a.val),
    markedTowerRefinedPhysicalPriorSettledWord hard shoot
      (subtypeListing vertices (fun a => frame.owner a=q)) degree)

/-- The literal child_options input equals the complete selected key of the
actual child graph at the next ancestor depth. No W correctness is assumed. -/
theorem marked_tower_finite_hierarchy_ENTIRE_child_actual_input :
    markedTowerFiniteHierarchyChildInputSignature fuel vertices frame marks children q fat depth tag=
      markedTowerRefinedHierarchySignature (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
        (markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat))
        (some ⟨frame.entry q,frame.entryIn q⟩) (markedTowerFiniteNativeChildMarks frame marks q) none (depth+1)
        (markedTowerFiniteHierarchyChildAncestorRoute fuel vertices frame marks children q fat depth tag) := by
  dsimp only [markedTowerFiniteHierarchyChildInputSignature,markedTowerFiniteRootCellShootersListing]
  rw [marked_tower_hierarchy_ENTIRE_shooter_input_signature]
  apply marked_tower_refined_physical_parent_ENTIRE_transport (depth+1) _ _
    (markedTowerHierarchyReturnOrdinaryLabels (SelfcoreTowerCell frame.owner q))
  · intro a; rfl
  · intro a; rfl
  · intro a; rfl

variable (ret : Option C) (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))

noncomputable def markedTowerFiniteHierarchyChildCompleteSourceSignature
    (source : {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q fat depth //
      source.val.2=tag}) : MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedPhysicalChildSignature
    (markedTowerFiniteHierarchyChildHardMask fuel vertices frame marks children q fat)
    (fun a => markedTowerPhysicalTreeRelation
      (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none)
    tag (subtypeListing vertices (fun a => frame.owner a=q))
    (markedTowerFiniteReturnedBodyPartialDegree fuel vertices frame marks children q fat)
    (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
    ((markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q fat depth tag).forward source).val

/-- The actual child hierarchy key contracts through the literal degree-lift
and child_options branch to every independent complete physical source key. -/
theorem marked_tower_finite_hierarchy_ENTIRE_complete_child_source_consumer
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildOptionAt
      (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q).elements.length depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q)
      (markedTowerFiniteHierarchyChildInputSignature fuel vertices frame marks children q fat depth tag)) consume=
      ((markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children q fat depth tag).elements.map
        (fun source => consume (markedTowerFiniteHierarchyChildCompleteSourceSignature
          fuel vertices frame marks children q fat depth tag ret outer source))).sum := by
  let shoot := fun a : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation
    (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none
  let degree := markedTowerFiniteReturnedBodyPartialDegree fuel vertices frame marks children q fat
  let hard := markedTowerFiniteHierarchyChildHardMask fuel vertices frame marks children q fat
  let settled := markedTowerRefinedPhysicalPriorSettledWord hard shoot
    (subtypeListing vertices (fun a => frame.owner a=q)) degree
  refine (marked_tower_finite_hierarchy_ENTIRE_masked_child_option_source fuel vertices frame marks ret outer children q fat depth tag
    hard (fun a => degree a.val) settled consume).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro source _
  apply congrArg consume
  exact marked_tower_refined_ENTIRE_complete_child_signature hard shoot tag
    (subtypeListing vertices (fun a => frame.owner a=q)) degree
    (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
    ((markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q fat depth tag).forward source).val

end HierarchyCompleteChild


/-- Every fat-cell hard position is exactly the hard position of its actual
returned child; child headers remain hard independently of their mark color. -/
theorem marked_tower_finite_hierarchy_ENTIRE_fat_child_hard_iff
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
    (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (body : MarkedTowerPhysicalTreeBodyAdmissible
      (.node frame sources (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children)))
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (a : SelfcoreTowerCell frame.owner q) :
    (¬MarkedTowerPhysicalInflatablePosition frame
      (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children) marks a.val) ↔
      markedTowerFiniteHierarchyChildHardMask fuel vertices frame marks children q fat a := by
  have physical := marked_tower_hierarchy_ENTIRE_fat_body_free_iff vertices frame sources
    (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children) body marks q fat a
  have returned := marked_tower_hierarchy_ENTIRE_return_body_free_iff
    (subtypeListing vertices (fun a => frame.owner a=q)) ⟨frame.entry q,frame.entryIn q⟩
    (markedTowerFiniteActualNativeChildReturnGraph fuel vertices frame marks children q fat)
    (fun a => marks a.val) a
  change MarkedTowerHierarchyFreePosition
    (fun b c => markedTowerPhysicalTreeRelation
      (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some b) (some c))
    ⟨frame.entry q,frame.entryIn q⟩ (fun a => marks a.val) a ↔
    MarkedTowerHierarchyFreePosition
      (markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat))
      (some ⟨frame.entry q,frame.entryIn q⟩) (markedTowerFiniteNativeChildMarks frame marks q) (some a) at returned
  exact not_congr (physical.trans returned)

/-- The original whole-parent hierarchy restricts to the independently
assembled physical positions, with no source-placement condition. -/
theorem marked_tower_hierarchy_ENTIRE_parent_free_iff_physical
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (marks : C → Prop) (a : C) :
    MarkedTowerHierarchyFreePosition (markedTowerPhysicalTreeRelation (.node frame sources children))
      (frame.entry frame.root) marks a ↔ MarkedTowerPhysicalInflatablePosition frame children marks a := by
  rw [←marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body]
  exact marked_tower_physical_ENTIRE_original_inflatable_positions vertices frame sources children body marks a

section HierarchyActualParentChild
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node})
variable (root : frame.entry frame.root=header)
variable (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (depth : Nat)
variable (tag : MarkedTowerFiniteReturnedShooters fuel vertices frame marks node.val.snd.2 q fat → Fin (depth+1))
variable (source : {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret node.val.fst node.val.snd.2 q fat depth //
  source.val.2=tag})
variable (same : source.val.val.1=
  ((markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).forward node).snd.snd q)

include same in
/-- Every contracted output coordinate is the original hierarchy-selected
parent key on this whole cell, using the ACTUAL parent's nonreturn degrees. -/
theorem marked_tower_finite_hierarchy_ENTIRE_child_actual_parent_signature :
    let E := markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
      (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val))
    let shoot := fun a : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation
      (markedTowerFiniteRootDecodedChildren fuel vertices frame marks node.val.snd.2 q fat) (some a) none
    markedTowerFiniteHierarchyChildCompleteSourceSignature fuel vertices frame marks node.val.snd.2 q fat depth tag ret node.val.fst source=
      markedTowerRefinedPhysicalParentSignature (subtypeListing vertices (fun a => frame.owner a=q))
        (fun a => ¬MarkedTowerHierarchyFreePosition E header marks a.val)
        (markedTowerRefinedChildParentRoute depth shoot tag)
        (fun a => levelActualNonReturnDegree vertices E ret a.val) := by
  dsimp only
  let actual := markedTowerPhysicalNativeContentsFrame frame marks (ret.map frame.owner) node.val.fst
  let children := markedTowerFiniteRootDecodedChildren fuel vertices frame marks node.val.snd.2
  let E := markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val))
  let shoot := fun a : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation (children q fat) (some a) none
  have accepted := marked_tower_finite_native_ENTIRE_recursive_node_accepted fuel vertices frame header marks ret node.val node.property
  change markedTowerRefinedPhysicalStratumSignature
    (markedTowerFiniteHierarchyChildHardMask fuel vertices frame marks node.val.snd.2 q fat) shoot tag
    (subtypeListing vertices (fun a => frame.owner a=q))
    (markedTowerRefinedPhysicalExtendedDegree shoot tag
      (markedTowerFiniteReturnedBodyPartialDegree fuel vertices frame marks node.val.snd.2 q fat)
      (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret node.val.fst q)
      ((markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret node.val.fst node.val.snd.2 q fat depth tag).forward source).val)=_
  rw [marked_tower_refined_physical_stratum_ENTIRE_parent_route]
  apply marked_tower_refined_physical_parent_ENTIRE_transport depth _ _ (LabelIso.identity _)
  · intro a
    have physical := marked_tower_hierarchy_ENTIRE_fat_body_free_iff vertices actual node.val.snd.1 children
      accepted.2.1 marks q fat a
    have returned := marked_tower_hierarchy_ENTIRE_return_body_free_iff
      (subtypeListing vertices (fun a => frame.owner a=q)) ⟨frame.entry q,frame.entryIn q⟩
      (markedTowerFiniteActualNativeChildReturnGraph fuel vertices frame marks node.val.snd.2 q fat)
      (fun a => marks a.val) a
    change _ ↔ MarkedTowerHierarchyFreePosition (markedTowerPhysicalTreeRelation (children q fat))
      (some ⟨frame.entry q,frame.entryIn q⟩) (markedTowerFiniteNativeChildMarks frame marks q) (some a) at returned
    have whole := marked_tower_hierarchy_ENTIRE_parent_free_iff_physical vertices actual node.val.snd.1 children accepted.2.1 marks a.val
    change MarkedTowerHierarchyFreePosition E (frame.entry frame.root) marks a.val ↔ _ at whole
    rw [root] at whole
    exact not_congr (whole.trans (physical.trans returned))
  · intro a; rfl
  · intro a
    exact (marked_tower_finite_refined_ENTIRE_complete_child_actual_parent_degree fuel vertices frame header marks ret node root
      q fat depth tag source same a
      (marked_tower_finite_native_ENTIRE_return_outside_ALL_fat_cells frame marks ret node.val.fst q fat)).symm

end HierarchyActualParentChild

section HierarchyCompletePhysicalSiblings
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (depth : Nat)
variable (tag : ∀ q (fat : MarkedTowerPhysicalCellFat frame q),
  MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Fin (depth+1))

/-- All actual fat child slots occur once, in the existing quotient roster.
Each slot reads its complete recovered-child graph signature. -/
noncomputable def markedTowerFiniteHierarchyALLChildSourceDictionary :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let slots := listingLabelIso roster
  markedTowerRefinedChildrenSiblingFold depth roster.elements.length (fun i =>
    let q := slots.backward i
    markedTowerRefinedChildOptionAt
      (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q.val).elements.length depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q.val)
      (markedTowerFiniteHierarchyChildInputSignature fuel vertices frame marks children q.val q.property
        depth (tag q.val q.property))) (markedTowerRefinedChildrenZero depth)

noncomputable def markedTowerFiniteHierarchyALLChildSourceSignature
    (sources : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q.val q.property depth //
        source.val.2=tag q.val q.property}) : MarkedTowerRefinedSourceSignature :=
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let slots := listingLabelIso roster
  markedTowerRefinedChildrenSiblingSignature depth roster.elements.length (fun i =>
    let q := slots.backward i
    markedTowerFiniteHierarchyChildCompleteSourceSignature fuel vertices frame marks children
      q.val q.property depth (tag q.val q.property) ret outer (sources q)) (markedTowerRefinedChildrenZero depth)

/-- The literal simultaneous complete-signature contraction counts the
ENTIRE independent source-column stock across EVERY actual sibling slot.
All hierarchy-selected hard strata, ordered open bins and settled words are merged. -/
theorem marked_tower_finite_hierarchy_ALL_siblings_ENTIRE_complete_source_stock
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteHierarchyALLChildSourceDictionary fuel vertices frame marks ret outer children depth tag) consume=
      ((markedTowerFiniteALLChildFixedTagSourcesListing fuel vertices frame marks ret outer children depth
        (fun q => tag q.val q.property)).elements.map
        (fun sources => consume (markedTowerFiniteHierarchyALLChildSourceSignature
          fuel vertices frame marks ret outer children depth tag sources))).sum := by
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let slots := listingLabelIso roster
  let S := fun q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} =>
    {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q.val q.property depth //
      source.val.2=tag q.val q.property}
  let stocks := fun q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} => markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children
    q.val q.property depth (tag q.val q.property)
  let key := fun q (source : S q) => markedTowerFiniteHierarchyChildCompleteSourceSignature fuel vertices frame marks children
    q.val q.property depth (tag q.val q.property) ret outer source
  have counted := marked_tower_refined_children_siblings_ENTIRE_independent_product depth roster.elements.length
    (fun i => S (slots.backward i)) (fun i => stocks (slots.backward i))
    (fun i => key (slots.backward i)) _
    (fun i => marked_tower_finite_hierarchy_ENTIRE_complete_child_source_consumer
      fuel vertices frame marks children (slots.backward i).val (slots.backward i).property
        depth (tag (slots.backward i).val (slots.backward i).property) ret outer)
    (markedTowerRefinedChildrenZero depth) consume
  let labels := dependentPiReindexLabels slots.symm S
  have reindex := weighted_sum_relabel_integer
    (generalPiListing roster stocks)
    (generalPiListing (finListing roster.elements.length) (fun i => stocks (slots.backward i))) labels
    (fun sources => consume (markedTowerFiniteHierarchyALLChildSourceSignature
      fuel vertices frame marks ret outer children depth tag sources))
    (fun sources => consume (markedTowerRefinedChildrenSiblingSignature depth roster.elements.length
      (fun i => key (slots.backward i) (sources i)) (markedTowerRefinedChildrenZero depth))) (fun _ => rfl)
  exact counted.trans reindex.symm

theorem marked_tower_finite_hierarchy_ALL_siblings_ENTIRE_complete_source_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup
      (markedTowerFiniteHierarchyALLChildSourceDictionary fuel vertices frame marks ret outer children depth tag) wanted=
      (finiteCardinality ⟨subtypeListing
        (markedTowerFiniteALLChildFixedTagSourcesListing fuel vertices frame marks ret outer children depth
        (fun q => tag q.val q.property))
        (fun sources => markedTowerFiniteHierarchyALLChildSourceSignature
          fuel vertices frame marks ret outer children depth tag sources=wanted)⟩ : Int) := by
  exact (marked_tower_finite_hierarchy_ALL_siblings_ENTIRE_complete_source_stock
    fuel vertices frame marks ret outer children depth tag (fun key => if key=wanted then 1 else 0)).trans
      (finite_listing_indicator_count_integer _ _)

end HierarchyCompletePhysicalSiblings

section HierarchyCompleteALLTagRoutes
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (depth : Nat)

/-- All complete sibling source signatures over every independent minimum
exit tag choice. No supplied histogram or recursive grammar restricts it. -/
noncomputable def markedTowerFiniteHierarchyALLRoutedChildrenDictionary :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce
    ((markedTowerFiniteALLChildShooterTagsListing fuel vertices frame marks children depth).elements.flatMap
      (fun tags => markedTowerFiniteHierarchyALLChildSourceDictionary fuel vertices frame marks ret outer children depth
        (fun q fat => tags ⟨q,fat⟩)))

noncomputable def markedTowerFiniteHierarchyRoutedChildrenSignature
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    MarkedTowerRefinedSourceSignature :=
  let tags := markedTowerFiniteRoutedCellsShooterTags fuel vertices frame marks ret outer children depth cells
  let sources := (markedTowerFiniteFixedALLChildTagCellsLabels
    fuel vertices frame marks ret outer children depth tags).forward ⟨cells,rfl⟩
  markedTowerFiniteHierarchyALLChildSourceSignature fuel vertices frame marks ret outer children depth
    (fun q fat => tags ⟨q,fat⟩) sources

/-- The whole tagged sibling contraction is the COMPLETE genuine routed
source stock, including its singleton columns. Fixed-tag fibers are joined
through BOTH existing cell/source inverse maps, rather than assumed. -/
theorem marked_tower_finite_hierarchy_ALL_routed_children_ENTIRE_source_stock
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteHierarchyALLRoutedChildrenDictionary fuel vertices frame marks ret outer children depth) consume=
      ((markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children).elements.map
        (fun cells => consume (markedTowerFiniteHierarchyRoutedChildrenSignature
          fuel vertices frame marks ret outer children depth cells))).sum := by
  let tags := markedTowerFiniteALLChildShooterTagsListing fuel vertices frame marks children depth
  let fibers := markedTowerFiniteFixedALLChildTagCellsListing fuel vertices frame marks ret outer children depth
  have grouped := weighted_sum_relabel_integer
    (markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children)
    (sigmaListing tags fibers)
    (markedTowerFiniteRoutedCellsTagPartitionLabels fuel vertices frame marks ret outer children depth)
    (fun cells => consume (markedTowerFiniteHierarchyRoutedChildrenSignature fuel vertices frame marks ret outer children depth cells))
    (fun data => consume (markedTowerFiniteHierarchyALLChildSourceSignature fuel vertices frame marks ret outer children depth
      (fun q fat => data.fst ⟨q,fat⟩)
      ((markedTowerFiniteFixedALLChildTagCellsLabels fuel vertices frame marks ret outer children depth data.fst).forward data.snd)))
    (fun _ => rfl)
  rw [weighted_sigma_sum_integer] at grouped
  rw [markedTowerFiniteHierarchyALLRoutedChildrenDictionary,weighted_table_coalesce_observation]
  change (_ : List Int).sum=_
  rw [flat_map_weight_sum_integer]
  refine (congrArg List.sum (List.map_congr_left (fun tag _ => ?_))).trans grouped.symm
  change weightedTableObservation
    (markedTowerFiniteHierarchyALLChildSourceDictionary fuel vertices frame marks ret outer children depth
      (fun q fat => tag ⟨q,fat⟩)) consume=_
  rw [marked_tower_finite_hierarchy_ALL_siblings_ENTIRE_complete_source_stock]
  let labels := markedTowerFiniteFixedALLChildTagCellsLabels fuel vertices frame marks ret outer children depth tag
  exact (weighted_sum_relabel_integer (fibers tag)
    (markedTowerFiniteALLChildFixedTagSourcesListing fuel vertices frame marks ret outer children depth tag) labels
    (fun cells => consume (markedTowerFiniteHierarchyALLChildSourceSignature fuel vertices frame marks ret outer children depth
      (fun q fat => tag ⟨q,fat⟩) (labels.forward cells)))
    (fun sources => consume (markedTowerFiniteHierarchyALLChildSourceSignature fuel vertices frame marks ret outer children depth
      (fun q fat => tag ⟨q,fat⟩) sources)) (fun _ => rfl)).symm

theorem marked_tower_finite_hierarchy_ALL_routed_children_ENTIRE_source_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup
      (markedTowerFiniteHierarchyALLRoutedChildrenDictionary fuel vertices frame marks ret outer children depth) wanted=
      (finiteCardinality ⟨subtypeListing
        (markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children)
        (fun cells => markedTowerFiniteHierarchyRoutedChildrenSignature
          fuel vertices frame marks ret outer children depth cells=wanted)⟩ : Int) := by
  exact (marked_tower_finite_hierarchy_ALL_routed_children_ENTIRE_source_stock
    fuel vertices frame marks ret outer children depth (fun key => if key=wanted then 1 else 0)).trans
      (finite_listing_indicator_count_integer _ _)

end HierarchyCompleteALLTagRoutes


section HierarchyALLActualParent
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node})
variable (depth : Nat) (tag : ∀ q (fat : MarkedTowerPhysicalCellFat frame q),
  MarkedTowerFiniteReturnedShooters fuel vertices frame marks node.val.snd.2 q fat → Fin (depth+1))

/-- Direct selected-key census on ALL actual fat cells in the whole parent.
Each vertex is tested in the whole original parent hierarchy. -/
noncomputable def markedTowerFiniteHierarchyActualParentChildrenSignature : MarkedTowerRefinedSourceSignature :=
  let E := markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val))
  markedTowerRefinedChildrenDirectCensus depth
    ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
      markedTowerRefinedPhysicalParentSignature (subtypeListing vertices (fun a => frame.owner a=q.val))
        (fun a => ¬MarkedTowerHierarchyFreePosition E header marks a.val)
        (markedTowerRefinedChildParentRoute depth
          (fun a => markedTowerPhysicalTreeRelation
            (markedTowerFiniteRootDecodedChildren fuel vertices frame marks node.val.snd.2 q.val q.property) (some a) none)
          (tag q.val q.property))
        (fun a => levelActualNonReturnDegree vertices E ret a.val)))

/-- The merged source key is the whole-parent hierarchy-selected census on
ALL actual child cells simultaneously. No source or degree premise is supplied
beyond retaining the actual covered rows through the protected inverse. -/
theorem marked_tower_finite_hierarchy_ALL_siblings_ENTIRE_actual_parent_census
    (root : frame.entry frame.root=header)
    (sources : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret node.val.fst node.val.snd.2 q.val q.property depth //
        source.val.2=tag q.val q.property})
    (same : ∀ q,(sources q).val.val.1=
      ((markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).forward node).snd.snd q.val) :
    markedTowerFiniteHierarchyALLChildSourceSignature fuel vertices frame marks ret node.val.fst node.val.snd.2 depth tag sources=
      markedTowerFiniteHierarchyActualParentChildrenSignature fuel vertices frame header marks ret node depth tag := by
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let slots := listingLabelIso roster
  let key := fun q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} =>
    markedTowerFiniteHierarchyChildCompleteSourceSignature fuel vertices frame marks node.val.snd.2
      q.val q.property depth (tag q.val q.property) ret node.val.fst (sources q)
  have merged := marked_tower_refined_children_siblings_ENTIRE_direct_census depth roster.elements.length
    (fun i => key (slots.backward i)) []
  rw [marked_tower_refined_children_direct_ENTIRE_empty,List.nil_append] at merged
  have reindex := marked_tower_refined_children_direct_ENTIRE_permutation depth
    ((label_iso_listing_permutation (finListing roster.elements.length) roster slots.symm).map key)
  simp only [List.map_map,Function.comp_def] at reindex
  refine merged.trans (reindex.trans ?_)
  apply congrArg (markedTowerRefinedChildrenDirectCensus depth)
  apply List.map_congr_left
  intro q _
  exact marked_tower_finite_hierarchy_ENTIRE_child_actual_parent_signature fuel vertices frame header marks ret node root
    q.val q.property depth (tag q.val q.property) (sources q) (same q)

end HierarchyALLActualParent

section HierarchyRoutedActualParent
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
variable (root : frame.entry frame.root=header)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (bodies : MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children) (depth : Nat)

noncomputable def markedTowerFiniteHierarchyRoutedParentChildrenSignature
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    MarkedTowerRefinedSourceSignature :=
  markedTowerFiniteHierarchyActualParentChildrenSignature fuel vertices frame header marks ret
    (markedTowerFiniteRefinedRoutedChildrenParent fuel vertices frame header marks ret root outer children bodies depth cells)
    depth (fun q fat => markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth q fat (cells q))

/-- ALL independent source choices read the actual hierarchy-selected
parent key. Parent acceptance, child coordinates and source rows are derived
from the same protected inverse, not postulated as a grammar. -/
theorem marked_tower_finite_hierarchy_ALL_routed_children_ENTIRE_actual_parent_signature
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    markedTowerFiniteHierarchyRoutedChildrenSignature fuel vertices frame marks ret outer children depth cells=
      markedTowerFiniteHierarchyRoutedParentChildrenSignature fuel vertices frame header marks ret root outer children bodies depth cells := by
  let tags := markedTowerFiniteRoutedCellsShooterTags fuel vertices frame marks ret outer children depth cells
  let sources := (markedTowerFiniteFixedALLChildTagCellsLabels fuel vertices frame marks ret outer children depth tags).forward ⟨cells,rfl⟩
  let node := markedTowerFiniteRefinedRoutedChildrenParent fuel vertices frame header marks ret root outer children bodies depth cells
  have same : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      (sources q).val.val.1=
        ((markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).forward node).snd.snd q.val := by
    intro q
    have recovered := (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).right_inverse
      (⟨outer,⟨children,bodies⟩,markedTowerFiniteRoutedCellsErase fuel vertices frame marks ret outer children depth cells⟩ :
        MarkedTowerFiniteReturnedLiftContents fuel vertices frame marks ret)
    have payload := eq_of_heq (Sigma.mk.inj recovered).2
    have rows := eq_of_heq (Sigma.mk.inj payload).2
    apply Eq.trans ?_ (congrFun rows q.val).symm
    simp only [sources,markedTowerFiniteFixedALLChildTagCellsLabels,markedTowerFiniteRoutedCellsErase,
      markedTowerFiniteRoutedCellErase,dite_eq_left q.property]
    rfl
  exact marked_tower_finite_hierarchy_ALL_siblings_ENTIRE_actual_parent_census fuel vertices frame header marks ret node depth
    (fun q fat => tags ⟨q,fat⟩) root sources same

/-- The literal all-sibling source contraction counts every independently
assembled parent under EVERY hierarchy-selected signed output consumer. -/
theorem marked_tower_finite_hierarchy_ALL_routed_children_ENTIRE_actual_parent_census
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteHierarchyALLRoutedChildrenDictionary fuel vertices frame marks ret outer children depth) consume=
      ((markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children).elements.map
        (fun cells => consume (markedTowerFiniteHierarchyRoutedParentChildrenSignature
          fuel vertices frame header marks ret root outer children bodies depth cells))).sum := by
  rw [marked_tower_finite_hierarchy_ALL_routed_children_ENTIRE_source_stock]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cells _
  exact congrArg consume (marked_tower_finite_hierarchy_ALL_routed_children_ENTIRE_actual_parent_signature
    fuel vertices frame header marks ret root outer children bodies depth cells)

/-- Exact nonnegative full-key fibers, including keys absent from the source
contraction, on the actual whole-parent hierarchy-selected child population. -/
theorem marked_tower_finite_hierarchy_ALL_routed_children_ENTIRE_actual_parent_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup
      (markedTowerFiniteHierarchyALLRoutedChildrenDictionary fuel vertices frame marks ret outer children depth) wanted=
      (finiteCardinality ⟨subtypeListing
        (markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children)
        (fun cells => markedTowerFiniteHierarchyRoutedParentChildrenSignature
          fuel vertices frame header marks ret root outer children bodies depth cells=wanted)⟩ : Int) := by
  exact (marked_tower_finite_hierarchy_ALL_routed_children_ENTIRE_actual_parent_census
    fuel vertices frame header marks ret root outer children bodies depth (fun key => if key=wanted then 1 else 0)).trans
      (finite_listing_indicator_count_integer _ _)

end HierarchyRoutedActualParent


/-- Direct selected signatures factor over an entire disjoint family, with
all optional ancestor coordinates and every ordinary degree retained. -/
theorem marked_tower_hierarchy_parent_ENTIRE_family
    {Q : Type u} {V : Q → Type u} (depth : Nat)
    (quotients : FiniteListing Q) (vertices : ∀ q,FiniteListing (V q))
    (hard : ∀ q,V q → Prop) (route : ∀ q,V q → Option (Fin depth))
    (degree : ∀ q,V q → Nat) :
    markedTowerRefinedChildrenDirectCensus depth (quotients.elements.map (fun q =>
      markedTowerRefinedPhysicalParentSignature (vertices q) (hard q) (route q) (degree q)))=
      markedTowerRefinedPhysicalParentSignature (sigmaListing quotients vertices)
        (fun a => hard a.fst a.snd) (fun a => route a.fst a.snd) (fun a => degree a.fst a.snd) := by
  have family := marked_tower_refined_physical_stratum_ENTIRE_family depth quotients vertices hard
    (fun _ _ => True) (fun q a => markedTowerParentTagExtend depth (route q a.val)) degree
  have routes {X : Type u} (r : X → Option (Fin depth)) :
      markedTowerRefinedChildParentRoute depth (fun _ => True)
        (fun a => markedTowerParentTagExtend depth (r a.val))=r := by
    funext a
    simp only [markedTowerRefinedChildParentRoute,dite_true]
    exact marked_tower_ENTIRE_parent_tag_prefix_extend_option depth (r a)
  simp only [marked_tower_refined_physical_stratum_ENTIRE_parent_route,routes] at family
  rw [routes (fun a : Sigma V => route a.fst a.snd)] at family
  exact family

section HierarchyWholeSource
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
variable (root : frame.entry frame.root=header)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (bodies : MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children) (depth : Nat)

/-- The full key of the independently assembled parent, with the actual
whole-graph hierarchy deciding every hard/free position. -/
noncomputable def markedTowerFiniteHierarchyRoutedWholeParentSignature
    (hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth)
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    MarkedTowerRefinedSourceSignature :=
  let E := markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret
      (markedTowerFiniteRefinedRoutedChildrenParent fuel vertices frame header marks ret root outer children bodies depth cells).val))
  markedTowerRefinedPhysicalParentSignature (subtypeListing vertices (fun a => ret≠some a))
    (fun a => ¬MarkedTowerHierarchyFreePosition E header marks a.val)
    (fun a => markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells a.val)
    (fun a => levelActualNonReturnDegree vertices E ret a.val)

/-- Thin slots and ALL returned children give the complete actual parent
hierarchy key. Actual fresh exclusion and both disjoint physical maps retain
every vertex exactly once. -/
theorem marked_tower_finite_hierarchy_ENTIRE_routed_whole_parent_signature
    (hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth)
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    markedTowerRefinedChildrenMerge depth
      (markedTowerFiniteRefinedThinParentSignature vertices frame header marks ret outer depth hard)
      (markedTowerFiniteHierarchyRoutedChildrenSignature fuel vertices frame marks ret outer children depth cells)=
      markedTowerFiniteHierarchyRoutedWholeParentSignature fuel vertices frame header marks ret root outer children bodies depth hard cells := by
  let node := markedTowerFiniteRefinedRoutedChildrenParent fuel vertices frame header marks ret root outer children bodies depth cells
  let E := markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val))
  let selected := fun a => ¬MarkedTowerHierarchyFreePosition E header marks a
  let route := markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells
  let degree := fun a => levelActualNonReturnDegree vertices E ret a
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let thin := markedTowerRefinedThinOrdinaryPoolListing vertices frame ret
  let pool := markedTowerRefinedALLPhysicalChildPoolListing vertices frame
  have child := marked_tower_finite_hierarchy_ALL_routed_children_ENTIRE_actual_parent_signature
    fuel vertices frame header marks ret root outer children bodies depth cells
  have family := marked_tower_hierarchy_parent_ENTIRE_family depth roster
    (fun q => subtypeListing vertices (fun a => frame.owner a=q.val))
    (fun _ a => selected a.val)
    (fun q => markedTowerRefinedChildParentRoute depth
      (fun a => markedTowerPhysicalTreeRelation
        (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q.val q.property) (some a) none)
      (markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth q.val q.property (cells q.val)))
    (fun _ a => degree a.val)
  have childKey : markedTowerFiniteHierarchyRoutedChildrenSignature fuel vertices frame marks ret outer children depth cells=
      markedTowerRefinedPhysicalParentSignature pool (fun a => selected a.snd.val) (fun a => route a.snd.val) (fun a => degree a.snd.val) := by
    refine child.trans (family.trans ?_)
    apply marked_tower_refined_physical_parent_ENTIRE_transport depth _ _ (LabelIso.identity _)
    · intro a; rfl
    · intro a
      exact marked_tower_finite_refined_ENTIRE_child_pool_parent_route fuel vertices frame marks ret outer children depth hard cells a
    · intro a; rfl
  have thinKey : markedTowerRefinedPhysicalParentSignature thin (fun a => selected a.val)
      (fun a => route a.val) (fun a => degree a.val)=
      markedTowerFiniteRefinedThinParentSignature vertices frame header marks ret outer depth hard := by
    apply Eq.trans ?_ (marked_tower_finite_refined_ENTIRE_thin_parent_signature fuel vertices frame header marks ret outer depth hard root children bodies cells)
    apply marked_tower_refined_physical_parent_ENTIRE_transport depth _ _ (LabelIso.identity _)
    · intro a
      let actual := markedTowerPhysicalNativeContentsFrame frame marks (ret.map frame.owner) outer
      let decoded := markedTowerFiniteRootDecodedChildren fuel vertices frame marks children
      have accepted := marked_tower_finite_native_ENTIRE_recursive_node_accepted fuel vertices frame header marks ret node.val node.property
      have physical := marked_tower_hierarchy_ENTIRE_parent_free_iff_physical vertices actual node.val.snd.1 decoded accepted.2.1 marks a.val
      have own := marked_tower_hierarchy_ENTIRE_thin_free_position actual decoded marks a.val a.property.1
      change MarkedTowerHierarchyFreePosition E (frame.entry frame.root) marks a.val ↔ _ at physical
      change _ ↔ a.val≠frame.entry frame.root ∧ ¬marks a.val at own
      rw [root] at physical own
      have free := physical.trans own
      change (marks a.val ∨ a.val=header) ↔ ¬MarkedTowerHierarchyFreePosition E header marks a.val
      constructor
      · rintro (marked|same) yes
        · exact ((free.mp yes).2) marked
        · exact ((free.mp yes).1) same
      · intro no
        by_cases marked : marks a.val
        · exact Or.inl marked
        · refine Or.inr ?_
          apply Classical.byContradiction
          intro different
          exact no (free.mpr ⟨different,marked⟩)
    · intro a; rfl
    · intro a; rfl
  rw [childKey,←thinKey]
  refine (marked_tower_refined_physical_parent_ENTIRE_sum depth thin pool
    (fun a => selected a.val) (fun a => selected a.snd.val)
    (fun a => route a.val) (fun a => route a.snd.val) (fun a => degree a.val) (fun a => degree a.snd.val)).trans ?_
  change _=markedTowerRefinedPhysicalParentSignature (subtypeListing vertices (fun a => ret≠some a))
    (fun a => selected a.val) (fun a => route a.val) (fun a => degree a.val)
  apply marked_tower_refined_physical_parent_ENTIRE_transport depth (sumListing thin pool)
    (subtypeListing vertices (fun a => ret≠some a))
    (markedTowerRefinedOrdinaryPoolLabels frame marks ret outer).symm
  · intro a; cases a <;> rfl
  · intro a; cases a <;> rfl
  · intro a; cases a <;> rfl

/-- Full parent source contraction for prescribed singleton tags. The existing
all-sibling dictionary supplies all child choices and actual source-edge lifts. -/
noncomputable def markedTowerFiniteHierarchyWholeParentDictionaryAt
    (hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTablePushforward (markedTowerRefinedChildrenMerge depth
    (markedTowerFiniteRefinedThinParentSignature vertices frame header marks ret outer depth hard))
    (markedTowerFiniteHierarchyALLRoutedChildrenDictionary fuel vertices frame marks ret outer children depth)

theorem marked_tower_finite_hierarchy_ENTIRE_whole_parent_dictionary_at
    (hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerFiniteHierarchyWholeParentDictionaryAt fuel vertices frame header marks ret outer children depth hard) consume=
      ((markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children).elements.map
        (fun cells => consume (markedTowerFiniteHierarchyRoutedWholeParentSignature
          fuel vertices frame header marks ret root outer children bodies depth hard cells))).sum := by
  rw [markedTowerFiniteHierarchyWholeParentDictionaryAt,weighted_table_pushforward_observation,
    marked_tower_finite_hierarchy_ALL_routed_children_ENTIRE_source_stock]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cells _
  exact congrArg consume (marked_tower_finite_hierarchy_ENTIRE_routed_whole_parent_signature
    fuel vertices frame header marks ret root outer children bodies depth hard cells)

/-- Full selected key measured on the original independent source/tag stock. -/
noncomputable def markedTowerFiniteHierarchyWholeSourceParentSignature
    (data : MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer children depth) :
    MarkedTowerRefinedSourceSignature :=
  let parent := (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).backward
    ⟨outer,⟨children,bodies⟩,data.fst⟩
  let E := markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret parent.val))
  markedTowerRefinedPhysicalParentSignature (subtypeListing vertices (fun a => ret≠some a))
    (fun a => ¬MarkedTowerHierarchyFreePosition E header marks a.val) (fun a => data.snd.val a.val)
    (fun a => levelActualNonReturnDegree vertices E ret a.val)

/-- Sum ALL singleton tags before any output-key grouping; this keeps the
zero-depth/empty-source boundary and all signed coefficients literal. -/
noncomputable def markedTowerFiniteHierarchyWholeParentDictionary :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce ((markedTowerFiniteRefinedALLThinTagsListing frame marks ret outer depth).elements.flatMap
    (markedTowerFiniteHierarchyWholeParentDictionaryAt fuel vertices frame header marks ret outer children depth))

/-- The full source contraction counts the ENTIRE independent physical source
population under every signed consumer, through BOTH protected source maps.
This includes singleton/root bins and every ordinary child vertex and degree. -/
theorem marked_tower_finite_hierarchy_ENTIRE_whole_source_parent_census
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteHierarchyWholeParentDictionary fuel vertices frame header marks ret outer children depth) consume=
      ((markedTowerFiniteRefinedWholeSourceParentTagsListing fuel vertices frame marks ret outer children depth).elements.map
        (fun data => consume (markedTowerFiniteHierarchyWholeSourceParentSignature
          fuel vertices frame header marks ret root outer children bodies depth data))).sum := by
  rw [markedTowerFiniteHierarchyWholeParentDictionary,weighted_table_coalesce_observation]
  simp only [weightedTableObservation,flat_map_weight_sum_integer]
  change ((markedTowerFiniteRefinedALLThinTagsListing frame marks ret outer depth).elements.map (fun hard =>
    weightedTableObservation (markedTowerFiniteHierarchyWholeParentDictionaryAt fuel vertices frame header marks ret outer children depth hard) consume)).sum=_
  simp only [marked_tower_finite_hierarchy_ENTIRE_whole_parent_dictionary_at fuel vertices frame header marks ret root outer children bodies depth]
  have product := weighted_product_sum_integer
    (markedTowerFiniteRefinedALLThinTagsListing frame marks ret outer depth)
    (markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children)
    (fun pair => consume (markedTowerFiniteHierarchyRoutedWholeParentSignature
      fuel vertices frame header marks ret root outer children bodies depth pair.1 pair.2))
  apply product.symm.trans
  exact weighted_sum_relabel_integer _ _
    (markedTowerFiniteWholeSourceHardRoutedLabels fuel vertices frame marks ret outer children depth).symm _ _ (fun _ => rfl)

/-- Every full output fiber is exactly the cardinality of its independent
source population; absent dictionary keys have the same zero count. -/
theorem marked_tower_finite_hierarchy_ENTIRE_whole_source_parent_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup
      (markedTowerFiniteHierarchyWholeParentDictionary fuel vertices frame header marks ret outer children depth) wanted=
      (finiteCardinality ⟨subtypeListing
        (markedTowerFiniteRefinedWholeSourceParentTagsListing fuel vertices frame marks ret outer children depth)
        (fun data => markedTowerFiniteHierarchyWholeSourceParentSignature
          fuel vertices frame header marks ret root outer children bodies depth data=wanted)⟩ : Int) := by
  exact (marked_tower_finite_hierarchy_ENTIRE_whole_source_parent_census
    fuel vertices frame header marks ret root outer children bodies depth (fun key => if key=wanted then 1 else 0)).trans
    (finite_listing_indicator_count_integer _ _)

end HierarchyWholeSource

end ReducibleFlow.Formal


/-! FR556: contracted hierarchy census, numeric profiles and mixed entry. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

section HierarchyContractedALLKeys
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
variable (depth : Nat)

/-- The genuine child-options/degree-lift contraction, summed over all
independently accepted physical children and all actual outer graphs in a FULL key. -/
noncomputable def markedTowerFiniteHierarchyContractedFULLKeyDictionary
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce
    ((markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key).elements.flatMap
      (fun outer => (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.flatMap
        (fun children => markedTowerFiniteHierarchyWholeParentDictionary
          fuel vertices frame header marks ret outer.val children.val depth)))

noncomputable def markedTowerFiniteHierarchyContractedALLFULLKeysDictionary
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.flatMap
      (fun key => markedTowerFiniteHierarchyContractedFULLKeyDictionary
        fuel vertices frame header marks ret depth indexing key))

noncomputable def markedTowerFiniteHierarchyContractedALLChildNamingsDictionary :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce ((markedTowerFiniteNativeChildIndexingListing frame).elements.flatMap
    (markedTowerFiniteHierarchyContractedALLFULLKeysDictionary fuel vertices frame header marks ret depth))

variable (fresh : C) (root : frame.entry frame.root=header)

/-- The full actual hierarchy source population is exactly the contracted
FULL-key dictionary, even while outer graphs and all child graphs vary. -/
theorem marked_tower_finite_hierarchy_contracted_ENTIRE_FULL_key_source_census
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteHierarchyContractedFULLKeyDictionary fuel vertices frame header marks (some fresh) depth indexing key) consume=
      ((markedTowerFiniteRefinedWholeFULLKeySourceParentTagsListing fuel vertices frame marks (some fresh) indexing key depth).elements.map
        (fun data => consume (markedTowerFiniteHierarchyFULLKeySourceSignature
          fuel vertices frame header marks fresh depth root indexing key data))).sum := by
  rw [markedTowerFiniteHierarchyContractedFULLKeyDictionary,weighted_table_coalesce_observation]
  change (_ : List Int).sum=_
  rw [flat_map_weight_sum_integer]
  have grouped := weighted_sigma_sum_integer
    (markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks (some fresh) indexing key)
    (fun outer => sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks)
      (fun children => markedTowerFiniteRefinedWholeSourceParentTagsListing fuel vertices frame marks (some fresh) outer.val children.val depth))
    (fun data => consume (markedTowerFiniteHierarchyFULLKeySourceSignature
      fuel vertices frame header marks fresh depth root indexing key data))
  refine (congrArg List.sum (List.map_congr_left (fun outer _ => ?_))).trans grouped.symm
  rw [flat_map_weight_sum_integer]
  have childGroup := weighted_sigma_sum_integer
    (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks)
    (fun children => markedTowerFiniteRefinedWholeSourceParentTagsListing fuel vertices frame marks (some fresh) outer.val children.val depth)
    (fun data => consume (markedTowerFiniteHierarchyFULLKeySourceSignature
      fuel vertices frame header marks fresh depth root indexing key ⟨outer,data⟩))
  refine (congrArg List.sum (List.map_congr_left (fun children _ => ?_))).trans childGroup.symm
  exact marked_tower_finite_hierarchy_ENTIRE_whole_source_parent_census
    fuel vertices frame header marks (some fresh) root outer.val children.val children.property depth consume

/-- An equality of all signed observations joins the actual contraction to
the protected independent raw-source census; no desired grammar is assumed. -/
theorem marked_tower_finite_hierarchy_contracted_ENTIRE_FULL_key_observation
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteHierarchyContractedFULLKeyDictionary fuel vertices frame header marks (some fresh) depth indexing key) consume=
      weightedTableObservation
        (markedTowerFiniteHierarchyFULLKeySourceDictionary fuel vertices frame header marks fresh depth root indexing key) consume := by
  rw [marked_tower_finite_hierarchy_contracted_ENTIRE_FULL_key_source_census
    fuel vertices frame header marks depth fresh root]
  rw [markedTowerFiniteHierarchyFULLKeySourceDictionary,weighted_table_coalesce_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]

/-- All literal FULL-key bins retain the actual contracted source value. -/
theorem marked_tower_finite_hierarchy_contracted_ENTIRE_ALL_keys_observation
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteHierarchyContractedALLFULLKeysDictionary fuel vertices frame header marks (some fresh) depth indexing) consume=
      weightedTableObservation
        (markedTowerFiniteHierarchyALLFULLKeysSourceDictionary fuel vertices frame header marks fresh depth root indexing) consume := by
  rw [markedTowerFiniteHierarchyContractedALLFULLKeysDictionary,markedTowerFiniteHierarchyALLFULLKeysSourceDictionary,
    weighted_table_coalesce_observation,weighted_table_coalesce_observation]
  change (_ : List Int).sum=(_ : List Int).sum
  rw [flat_map_weight_sum_integer,flat_map_weight_sum_integer]
  change ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
      weightedTableObservation
        (markedTowerFiniteHierarchyContractedFULLKeyDictionary fuel vertices frame header marks (some fresh) depth indexing key) consume)).sum=_
  simp only [marked_tower_finite_hierarchy_contracted_ENTIRE_FULL_key_observation
    fuel vertices frame header marks depth fresh root]
  rfl

/-- ALL child namings preserve the complete contracted dictionary separately
for every output consumer, including zero and negative consumers. -/
theorem marked_tower_finite_hierarchy_contracted_ENTIRE_ALL_child_namings_observation
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices frame header marks (some fresh) depth) consume=
      weightedTableObservation
        (markedTowerFiniteHierarchyALLChildNamingsSourceDictionary fuel vertices frame header marks fresh depth root) consume := by
  rw [markedTowerFiniteHierarchyContractedALLChildNamingsDictionary,markedTowerFiniteHierarchyALLChildNamingsSourceDictionary,
    weighted_table_coalesce_observation,weighted_table_coalesce_observation]
  change (_ : List Int).sum=(_ : List Int).sum
  rw [flat_map_weight_sum_integer,flat_map_weight_sum_integer]
  change ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
    weightedTableObservation
      (markedTowerFiniteHierarchyContractedALLFULLKeysDictionary fuel vertices frame header marks (some fresh) depth indexing) consume)).sum=_
  simp only [marked_tower_finite_hierarchy_contracted_ENTIRE_ALL_keys_observation
    fuel vertices frame header marks depth fresh root]
  rfl

include root in
/-- Naming multiplicity is the actual independent J! stock, after complete
source contraction, and separately under every selected output consumer. -/
theorem marked_tower_finite_hierarchy_contracted_ENTIRE_varying_children_J_factorial_census
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices frame header marks (some fresh) depth) consume=
      (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)*
        ((markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame header marks (some fresh) depth fresh).elements.map
          (fun data => consume (markedTowerFiniteHierarchyUnindexedSignature fuel vertices frame header marks fresh depth data))).sum :=
  (marked_tower_finite_hierarchy_contracted_ENTIRE_ALL_child_namings_observation
    fuel vertices frame header marks depth fresh root consume).trans
      (marked_tower_finite_hierarchy_ENTIRE_ALL_child_namings_source_census
        fuel vertices frame header marks fresh depth root consume)


include root in
/-- Exact contracted numerator, quotient and zero remainder for EVERY selected
output key after ALL FULL-key bins and actual independent child namings. This
is not divisibility of a production temporary key before its other loops. -/
theorem marked_tower_finite_hierarchy_contracted_ENTIRE_ALL_child_namings_source_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    let count := (finiteCardinality ⟨subtypeListing
      (markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame header marks (some fresh) depth fresh)
      (fun data => markedTowerFiniteHierarchyUnindexedSignature fuel vertices frame header marks fresh depth data=wanted)⟩ : Int)
    let numerator := weightedTableLookup
      (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices frame header marks (some fresh) depth) wanted
    let names := (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)
    numerator=names*count ∧ numerator/names=count ∧ numerator%names=0 := by
  have contracted := marked_tower_finite_hierarchy_contracted_ENTIRE_ALL_child_namings_observation
    fuel vertices frame header marks depth fresh root (fun signature => if signature=wanted then 1 else 0)
  change weightedTableLookup
    (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices frame header marks (some fresh) depth) wanted=
      weightedTableLookup
        (markedTowerFiniteHierarchyALLChildNamingsSourceDictionary fuel vertices frame header marks fresh depth root) wanted at contracted
  dsimp only
  rw [contracted]
  exact marked_tower_finite_hierarchy_ENTIRE_ALL_child_namings_source_fiber
    fuel vertices frame header marks fresh depth root wanted

end HierarchyContractedALLKeys

section HierarchyContractedOriginalSource
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)

theorem marked_tower_finite_hierarchy_contracted_ENTIRE_original_returned_graph_source_census
    (bound : 2*vertices.elements.length≤fuel+1) (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerFiniteNativeShapeListing vertices header marks (some fresh)).elements.map (fun shape =>
      let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
      weightedTableObservation
        (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices frame header marks (some fresh) depth) consume /
          (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int))).sum=
      ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
        (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum := by
  refine (congrArg List.sum (List.map_congr_left (fun shape _ => ?_))).trans
    (marked_tower_finite_hierarchy_ENTIRE_original_graph_source_census fuel vertices header marks fresh depth bound consume)
  exact congrArg (fun total : Int => total / (Factorial (selectionSize
    (markedTowerFiniteEntryShapeFrame vertices shape.val).vertices.elements
    (markedTowerPhysicalChildSlots (markedTowerFiniteEntryShapeFrame vertices shape.val))) : Int))
    (marked_tower_finite_hierarchy_contracted_ENTIRE_ALL_child_namings_observation
      fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks depth fresh shape.property.1 consume)

end HierarchyContractedOriginalSource

/-- Signed census of actual native parents with the genuine hierarchy-selected
hard/free key. It retains actual accepted children; it is not numeric W. -/
noncomputable def markedTowerFiniteHierarchyFrameObservation
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (consume : MarkedTowerRefinedSourceSignature → Int) : Int :=
  ((markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame header marks (some fresh) depth fresh).elements.map
    (fun data => consume (markedTowerFiniteHierarchyUnindexedSignature
      fuel vertices frame header marks fresh depth data))).sum

section HierarchyFrameObservationTransport
variable {C D : Type u} (fuel : Nat) (vertices : FiniteListing C) (target : FiniteListing D)
variable (first : MarkedTowerPhysicalLevelFrame C) (second : MarkedTowerPhysicalLevelFrame D)
variable (labels : LabelIso C D) (coords : MarkedTowerPhysicalFrameCoordinates labels first second)
variable (marks : C → Prop) (otherMarks : D → Prop)
variable (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
variable (header fresh : C) (depth : Nat)

/-- Both complete physical parent maps preserve actual hierarchy-selected
positions, full degrees, and all ordinary physical labels. -/
theorem marked_tower_frame_finite_hierarchy_ENTIRE_parent_signature
    (data : MarkedTowerFiniteRefinedNativeTaggedParents fuel vertices first header marks (some fresh) depth fresh) :
    markedTowerFiniteHierarchyUnindexedSignature fuel vertices first header marks fresh depth data=
      markedTowerFiniteHierarchyUnindexedSignature fuel target second (labels.forward header) otherMarks
        (labels.forward fresh) depth
        ((markedTowerFrameFiniteRefinedParentLabels fuel vertices target first second labels coords
          marks otherMarks marked header fresh depth).forward data) := by
  let carried := (markedTowerFrameFiniteRefinedParentLabels fuel vertices target first second labels coords
    marks otherMarks marked header fresh depth).forward data
  let graph : GraphIso
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices first marks (some fresh)
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices first marks (some fresh) data.fst.val)))
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks (some (labels.forward fresh))
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel target second otherMarks (some (labels.forward fresh)) carried.fst.val))) :=
    ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,
      marked_tower_frame_finite_refined_ENTIRE_parent_forward_graph fuel vertices target first second labels coords
        marks otherMarks marked header fresh depth data⟩
  exact marked_tower_refined_hierarchy_ENTIRE_signature_transport vertices target graph
    header (labels.forward header) rfl marks otherMarks marked fresh (labels.forward fresh) rfl
    depth data.snd.val carried.snd.val
    (marked_tower_frame_finite_refined_ENTIRE_parent_forward_tag fuel vertices target first second labels coords
      marks otherMarks marked header fresh depth data)

include coords marked in
theorem marked_tower_frame_finite_hierarchy_ENTIRE_signed_census
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    markedTowerFiniteHierarchyFrameObservation fuel vertices first header marks fresh depth consume=
      markedTowerFiniteHierarchyFrameObservation fuel target second (labels.forward header) otherMarks
        (labels.forward fresh) depth consume :=
  weighted_sum_relabel_integer _ _
    (markedTowerFrameFiniteRefinedParentLabels fuel vertices target first second labels coords
      marks otherMarks marked header fresh depth) _ _
    (fun data => congrArg consume (marked_tower_frame_finite_hierarchy_ENTIRE_parent_signature
      fuel vertices target first second labels coords marks otherMarks marked header fresh depth data))

end HierarchyFrameObservationTransport

section HierarchyContractedFreshPhysicalProfileCensus
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (fresh : C) (depth : Nat)
variable (consume : MarkedTowerRefinedSourceSignature → Int)

/-- Independently allocated labels have the same full signed census when
both distinguished physical points are fixed. -/
theorem marked_tower_fresh_finite_hierarchy_contracted_ENTIRE_allocated_signed_census
    (entry : frame.entry (frame.owner fresh)=fresh)
    (allocation : MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh) :
    markedTowerFiniteHierarchyFrameObservation fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val)
      (frame.entry frame.root) marks fresh depth consume=
      markedTowerFiniteHierarchyFrameObservation fuel vertices frame (frame.entry frame.root) marks fresh depth consume := by
  let labels := (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation.val).val
  let coords := markedTowerPhysicalAllocationFrameCoordinates vertices frame marks allocation.val
  have roots : labels.forward (frame.entry frame.root)=frame.entry frame.root :=
    (marked_tower_physical_ENTIRE_allocation_global_entry vertices frame marks allocation.val frame.root).trans
      allocation.val.headerEntry
  have returns : labels.forward fresh=fresh :=
    marked_tower_physical_fresh_pinned_ENTIRE_global_fresh_fixed vertices frame marks fresh entry allocation
  have counted := marked_tower_frame_finite_hierarchy_ENTIRE_signed_census fuel vertices vertices frame
    (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val) labels coords marks marks
    (fun a => (marked_tower_physical_ENTIRE_allocation_global_marks vertices frame marks allocation.val a).symm)
    (frame.entry frame.root) fresh depth consume
  rw [roots,returns] at counted
  exact counted.symm

theorem marked_tower_fresh_finite_hierarchy_contracted_ENTIRE_named_profile_signed_census
    (entry : frame.entry (frame.owner fresh)=fresh)
    (shape : MarkedTowerPhysicalFreshProfileNamedShape vertices frame marks fresh) :
    markedTowerFiniteHierarchyFrameObservation fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.fst.val)
      (frame.entry frame.root) marks fresh depth consume=
      markedTowerFiniteHierarchyFrameObservation fuel vertices frame (frame.entry frame.root) marks fresh depth consume := by
  let old := markedTowerPhysicalFreshProfileForget vertices frame marks fresh shape
  let allocation := markedTowerPhysicalFreshProfileShapeToAllocation vertices frame marks fresh shape
  have normalized := marked_tower_frame_finite_hierarchy_ENTIRE_signed_census fuel vertices vertices
    (markedTowerPhysicalProfileNamedShapeFrame vertices frame marks old)
    (markedTowerFiniteEntryShapeFrame vertices shape.fst.val) (LabelIso.identity C)
    (markedTowerPhysicalProfileNamedShapeCoordinates vertices frame marks old) marks marks (fun _ => Iff.rfl)
    (frame.entry frame.root) fresh depth consume
  exact normalized.symm.trans (marked_tower_fresh_finite_hierarchy_contracted_ENTIRE_allocated_signed_census
    fuel vertices frame marks fresh depth consume entry allocation)

theorem marked_tower_fresh_finite_hierarchy_contracted_ENTIRE_profile_signed_census
    (entry : frame.entry (frame.owner fresh)=fresh)
    (shape : MarkedTowerPhysicalFreshProfileShape vertices frame marks fresh) :
    markedTowerFiniteHierarchyFrameObservation fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
      (frame.entry frame.root) marks fresh depth consume=
      markedTowerFiniteHierarchyFrameObservation fuel vertices frame (frame.entry frame.root) marks fresh depth consume :=
  marked_tower_fresh_finite_hierarchy_contracted_ENTIRE_named_profile_signed_census fuel vertices frame marks fresh depth consume entry
    ⟨shape.val,Classical.choice shape.property⟩

/-- The complete hierarchy-selected census in one numeric physical profile has the
actual two-color/entry allocation factor with unmarked-pool and repeated-profile
naming divisions. Every signed output consumer is retained. -/
theorem marked_tower_fresh_finite_hierarchy_contracted_ENTIRE_profile_multinomial_signed_census
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    ((markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh).elements.map (fun shape =>
      markedTowerFiniteHierarchyFrameObservation fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
        (frame.entry frame.root) marks fresh depth consume)).sum=
      markedTowerFiniteHierarchyFrameObservation fuel vertices frame (frame.entry frame.root) marks fresh depth consume *
      (((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) /
          markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh : Nat) : Int) := by
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh colors
  simp only [marked_tower_fresh_finite_hierarchy_contracted_ENTIRE_profile_signed_census
    fuel vertices frame marks fresh depth consume pins.2.2.1]
  rw [finite_listing_constant_integer,cardinality_from_listing _ _,
    marked_tower_physical_fresh_ENTIRE_unframed_profile_shape_multinomial_count vertices frame marks fresh colors]

/-- ALL actual FULL keys and ALL child indexings in a physical profile,
with the proved J! division, have exactly the two-color label/entry numerator
and the repeated-profile/J! denominator, under every signed hierarchy-signature
consumer. This is a genuine varying-child source census. -/
theorem marked_tower_fresh_finite_hierarchy_contracted_ENTIRE_profile_source_both_naming_divisions
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    ((markedTowerFiniteReturnedFreshNativeProfileShapeListing vertices frame marks fresh).elements.map (fun shape =>
      let actual := markedTowerFiniteEntryShapeFrame vertices shape.val.val
      weightedTableObservation
        (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices actual (frame.entry frame.root) marks (some fresh) depth) consume /
          (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int))).sum=
      (((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length : Nat) : Int) *
        weightedTableObservation
          (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices frame (frame.entry frame.root) marks (some fresh) depth) consume) /
        ((markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int) := by
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh colors
  have point (shape : MarkedTowerFiniteReturnedFreshNativeProfileShape vertices frame marks fresh) :
      let actual := markedTowerFiniteEntryShapeFrame vertices shape.val.val
      weightedTableObservation
        (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices actual (frame.entry frame.root) marks (some fresh) depth) consume /
          (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int)=
      markedTowerFiniteHierarchyFrameObservation fuel vertices actual (frame.entry frame.root) marks fresh depth consume := by
    dsimp only
    rw [marked_tower_finite_hierarchy_contracted_ENTIRE_varying_children_J_factorial_census
      fuel vertices _ (frame.entry frame.root) marks depth fresh shape.val.property.1]
    apply Int.mul_ediv_cancel_left
    exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _))
  refine (congrArg List.sum (List.map_congr_left (fun shape _ => point shape))).trans ?_
  let labels := markedTowerFiniteReturnedFreshNativeProfileShapeLabels vertices frame marks fresh colors
  refine (weighted_sum_relabel_integer (markedTowerFiniteReturnedFreshNativeProfileShapeListing vertices frame marks fresh)
    (markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh) labels
    (fun shape => markedTowerFiniteHierarchyFrameObservation fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
      (frame.entry frame.root) marks fresh depth consume)
    (fun shape => markedTowerFiniteHierarchyFrameObservation fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
      (frame.entry frame.root) marks fresh depth consume) (fun _ => rfl)).trans ?_
  rw [marked_tower_fresh_finite_hierarchy_contracted_ENTIRE_profile_multinomial_signed_census
    fuel vertices frame marks fresh depth consume colors,
    ←marked_tower_physical_fresh_ENTIRE_unframed_profile_shape_multinomial_count vertices frame marks fresh colors,
    ←marked_tower_physical_fresh_pinned_ENTIRE_allocation_multinomial vertices frame marks fresh pins.1 pins.2.1 pins.2.2.1,
    ←marked_tower_physical_fresh_ENTIRE_profile_shape_naming_product vertices frame marks fresh,
    marked_tower_finite_hierarchy_contracted_ENTIRE_varying_children_J_factorial_census
      fuel vertices frame (frame.entry frame.root) marks depth fresh rfl]
  change _= ((↑(markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh).elements.length *
    ↑(markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh)) *
      (↑(Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) *
        markedTowerFiniteHierarchyFrameObservation fuel vertices frame (frame.entry frame.root) marks fresh depth consume)) /
    (↑(markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh) *
      ↑(Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))))
  have rearrange : ∀ a b c d : Int,(a*b)*(c*d)=(b*c)*(d*a) := by
    intro a b c d
    ac_rfl
  rw [rearrange,Int.mul_ediv_cancel_left]
  exact Int.mul_ne_zero
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (marked_tower_physical_fresh_ENTIRE_profile_naming_factor_positive vertices frame marks fresh)))
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _)))

/-- The same source formula on an exact numeric histogram fiber, with an
explicit physical header. Both shape maps preserve the whole source summand. -/
theorem marked_tower_fresh_finite_hierarchy_contracted_ENTIRE_numeric_histogram_source_census
    (header : C) (root : frame.entry frame.root=header)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    ((subtypeListing (markedTowerFiniteNativeShapeListing vertices header marks (some fresh))
      (fun shape => markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh shape=
        markedTowerPhysicalFreshProfileHistogram vertices frame marks fresh)).elements.map (fun shape =>
      let actual := markedTowerFiniteEntryShapeFrame vertices shape.val.val
      weightedTableObservation
        (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices actual header marks (some fresh) depth) consume /
          (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int))).sum=
      (((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length : Nat) : Int) *
        weightedTableObservation
          (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices frame header marks (some fresh) depth) consume) /
        ((markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int) := by
  subst header
  refine (weighted_sum_relabel_integer
    (subtypeListing (markedTowerFiniteNativeShapeListing vertices (frame.entry frame.root) marks (some fresh))
      (fun shape => markedTowerFiniteNativeShapeFreshProfileHistogram vertices (frame.entry frame.root) marks fresh shape=
        markedTowerPhysicalFreshProfileHistogram vertices frame marks fresh))
    (markedTowerFiniteReturnedFreshNativeProfileShapeListing vertices frame marks fresh)
    (markedTowerFiniteRefinedNumericHistogramProfileShapeLabels vertices frame marks fresh)
    (fun shape =>
      let actual := markedTowerFiniteEntryShapeFrame vertices shape.val.val
      weightedTableObservation
        (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices actual (frame.entry frame.root) marks (some fresh) depth) consume /
          (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int))
    (fun shape =>
      let actual := markedTowerFiniteEntryShapeFrame vertices shape.val.val
      weightedTableObservation
        (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices actual (frame.entry frame.root) marks (some fresh) depth) consume /
          (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int))
    (fun _ => rfl)).trans ?_
  exact marked_tower_fresh_finite_hierarchy_contracted_ENTIRE_profile_source_both_naming_divisions
    fuel vertices frame marks fresh depth consume colors

end HierarchyContractedFreshPhysicalProfileCensus

section HierarchyContractedALLNumericProfiles
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)

/-- Numeric physical-profile grouping of the genuine hierarchy-selected source
contraction. The child graph populations inside the dictionary are still actual
compatible returned children; identifying these with numeric W remains separate. -/
noncomputable def markedTowerFiniteHierarchyContractedNumericProfileSourceObservation
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (consume : MarkedTowerRefinedSourceSignature → Int) : Int :=
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  (((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
    (markedTowerPhysicalLabelPool vertices frame marks false).elements.length : Nat) : Int) *
    weightedTableObservation
      (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices frame header marks (some fresh) depth) consume) /
    ((markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)

/-- The entire refined source census in each numeric physical profile is
independent of its chosen representative. All actual physical allocations,
entry choices and both naming divisions are included. -/
theorem marked_tower_finite_hierarchy_contracted_ENTIRE_numeric_profile_source_census
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerFiniteFullSignatureNumericProfileShapeListing vertices header marks fresh profile).elements.map (fun shape =>
      let actual := markedTowerFiniteEntryShapeFrame vertices shape.val.val
      weightedTableObservation
        (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices actual header marks (some fresh) depth) consume /
          (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int))).sum=
      markedTowerFiniteHierarchyContractedNumericProfileSourceObservation fuel vertices header marks fresh depth profile consume := by
  have census := marked_tower_fresh_finite_hierarchy_contracted_ENTIRE_numeric_histogram_source_census fuel vertices
    (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile) marks fresh depth consume header
    (marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_header vertices header marks fresh profile)
    (marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_slot_colors vertices header marks fresh profile)
  rw [marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_frame_histogram] at census
  exact census

/-- Every actual physical shape appears once in ALL distinct numeric
profiles, while its complete refined source weight remains unchanged. -/
theorem marked_tower_finite_hierarchy_contracted_ENTIRE_ALL_numeric_profiles_source_partition
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerFiniteNativeShapeListing vertices header marks (some fresh)).elements.map (fun shape =>
      let actual := markedTowerFiniteEntryShapeFrame vertices shape.val
      weightedTableObservation
        (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices actual header marks (some fresh) depth) consume /
          (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int))).sum=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map (fun profile =>
        markedTowerFiniteHierarchyContractedNumericProfileSourceObservation fuel vertices header marks fresh depth profile consume)).sum := by
  let tag := markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh
  let shapes := markedTowerFiniteNativeShapeListing vertices header marks (some fresh)
  let profiles := markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh
  let fibers := fun profile => tagFiberListing shapes (finiteTagImageTag tag) profile
  let weight := fun shape : MarkedTowerFiniteNativeShape vertices header marks (some fresh) =>
    let actual := markedTowerFiniteEntryShapeFrame vertices shape.val
    weightedTableObservation
      (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices actual header marks (some fresh) depth) consume /
        (Factorial (selectionSize actual.vertices.elements (markedTowerPhysicalChildSlots actual)) : Int)
  refine (weighted_sum_relabel_integer shapes (sigmaListing profiles fibers)
    (finiteTagImageFiberLabels tag) weight (fun data => weight data.snd.val) (fun _ => rfl)).trans ?_
  refine (weighted_sigma_sum_integer profiles fibers (fun data => weight data.snd.val)).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  refine (weighted_sum_relabel_integer (fibers profile)
    (markedTowerFiniteFullSignatureNumericProfileShapeListing vertices header marks fresh profile)
    (finiteTagImageRawFiberLabels tag profile) (fun shape => weight shape.val) (fun shape => weight shape.val)
    (fun _ => rfl)).trans ?_
  exact marked_tower_finite_hierarchy_contracted_ENTIRE_numeric_profile_source_census fuel vertices header marks fresh depth profile consume

/-- At every sufficient fuel, the numeric physical-profile sum with its
actual label/entry factors and both naming divisions is the ENTIRE original
returned-graph census under every signed hierarchy-signature consumer. No grammar
premise restricts the original graph domain. -/
theorem marked_tower_finite_hierarchy_contracted_ENTIRE_original_graph_ALL_numeric_profiles_source_census
    (bound : 2*vertices.elements.length≤fuel+1) (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map (fun profile =>
      markedTowerFiniteHierarchyContractedNumericProfileSourceObservation fuel vertices header marks fresh depth profile consume)).sum=
      ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
        (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum :=
  (marked_tower_finite_hierarchy_contracted_ENTIRE_ALL_numeric_profiles_source_partition fuel vertices header marks fresh depth consume).symm.trans
    (marked_tower_finite_hierarchy_contracted_ENTIRE_original_returned_graph_source_census fuel vertices header marks fresh depth bound consume)

/-- The numeric profile formula counts each original full-signature fiber,
including absent keys. This does not yet identify the called child sums with
the production recursive W evaluator or its temporary-key division loops. -/
theorem marked_tower_finite_hierarchy_contracted_ENTIRE_original_graph_ALL_numeric_profiles_source_fiber
    (bound : 2*vertices.elements.length≤fuel+1) (wanted : MarkedTowerRefinedSourceSignature) :
    ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map (fun profile =>
      let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
      (((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length : Nat) : Int) *
        weightedTableLookup
          (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices frame header marks (some fresh) depth) wanted) /
        ((markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int))).sum=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
        (fun data => markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_finite_hierarchy_contracted_ENTIRE_original_graph_ALL_numeric_profiles_source_census fuel vertices header marks fresh depth bound
    (fun signature => if signature=wanted then 1 else 0)).trans (finite_listing_indicator_count_integer _ _)

end HierarchyContractedALLNumericProfiles
section HierarchyContractedUnmarkedEntry
variable {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
variable (proper : header≠fresh) (unmarked : ¬marks header)

theorem marked_tower_hierarchy_variable_unmarked_entry_ENTIRE_signature
    (data : MarkedTowerRefinedUnmarkedEntryChoice marks fresh ×
      MarkedTowerRefinedOriginalReturnedTaggedGraphs vertices header marks fresh depth) :
    let carried := (markedTowerRefinedVariableUnmarkedEntryStockLabels vertices header marks fresh depth proper unmarked).forward data
    markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data.2=
      markedTowerRefinedOriginalHierarchySignature vertices carried.fst.val marks fresh depth carried.snd :=
  marked_tower_refined_original_hierarchy_ENTIRE_relabel_signature vertices vertices (swapLabelIso header data.1.val)
    header data.1.val marks marks fresh fresh depth (swap_labels_first _ _) (by
      intro a
      have same : decide (marks header)=decide (marks data.1.val) := by
        rw [decide_eq_false unmarked,decide_eq_false data.1.property.2]
      exact (decide_eq_decide.mp (marked_tower_colored_swap_ENTIRE_tag
        (fun a => decide (marks a)) header data.1.val same a)).symm)
    (by change swapLabels header data.1.val fresh=fresh
        simp only [swapLabels,ite_eq_right (Ne.symm proper),ite_eq_right (Ne.symm data.1.property.1)]) data.2

include proper unmarked in
theorem marked_tower_hierarchy_variable_unmarked_entry_ENTIRE_signed_census
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedVariableUnmarkedEntryStockListing vertices marks fresh depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices data.fst.val marks fresh depth data.snd))).sum=
      ((markedTowerRefinedUnmarkedEntryChoiceListing vertices marks fresh).elements.length : Int)*
        ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
          (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum := by
  let choices := markedTowerRefinedUnmarkedEntryChoiceListing vertices marks fresh
  let graphs := markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth
  refine (weighted_sum_relabel_integer (productListing choices graphs)
    (markedTowerRefinedVariableUnmarkedEntryStockListing vertices marks fresh depth)
    (markedTowerRefinedVariableUnmarkedEntryStockLabels vertices header marks fresh depth proper unmarked)
    (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data.2))
    (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices data.fst.val marks fresh depth data.snd))
    (fun data => congrArg consume (marked_tower_hierarchy_variable_unmarked_entry_ENTIRE_signature
      vertices header marks fresh depth proper unmarked data))).symm.trans ?_
  rw [weighted_product_sum_integer]
  change (choices.elements.map (fun _ =>
    (graphs.elements.map (fun data => consume (markedTowerRefinedOriginalHierarchySignature
      vertices header marks fresh depth data))).sum)).sum=_
  generalize ((graphs.elements.map
    (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum)=mass
  change (choices.elements.map (fun _ => mass)).sum=(choices.elements.length : Int)*mass
  induction choices.elements with
  | nil => simp
  | cons entry rest ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]; exact Int.add_comm _ _


end HierarchyContractedUnmarkedEntry

section HierarchyContractedMixedEntryCensus
variable {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat) (entryMarked : Bool)

noncomputable def markedTowerHierarchyMixedEntryStockSignature :
    MarkedTowerRefinedMixedEntryStock vertices header marks fresh depth entryMarked → MarkedTowerRefinedSourceSignature :=
  match entryMarked with
  | true => markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth
  | false => fun data => markedTowerRefinedOriginalHierarchySignature vertices data.fst.val marks fresh depth data.snd

/-- The production ownfree entry multiplier holds for EVERY signed complete
actual hierarchy-selected degree/tag observation, with both independent entry/graph inverses. -/
theorem marked_tower_hierarchy_mixed_entry_ENTIRE_signed_census
    (proper : header≠fresh) (freshUnmarked : ¬marks fresh)
    (entryColor : entryMarked=decide (marks header))
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedMixedEntryStockListing vertices header marks fresh depth entryMarked).elements.map
      (fun data => consume (markedTowerHierarchyMixedEntryStockSignature vertices header marks fresh depth entryMarked data))).sum=
      ((if entryMarked then 1 else (vertices.elements.length-1)-selectionSize vertices.elements marks : Nat) : Int)*
        ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
          (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum := by
  cases entryMarked with
  | true =>
    change _=(1 : Int)*_
    rw [Int.one_mul]
    rfl
  | false =>
    have hit : ¬marks header := of_decide_eq_false entryColor.symm
    change ((markedTowerRefinedVariableUnmarkedEntryStockListing vertices marks fresh depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices data.fst.val marks fresh depth data.snd))).sum=_
    have census := marked_tower_hierarchy_variable_unmarked_entry_ENTIRE_signed_census
      vertices header marks fresh depth proper hit consume
    rw [marked_tower_refined_unmarked_entry_ENTIRE_pool_length vertices marks fresh freshUnmarked] at census
    have size : vertices.elements.length-selectionSize vertices.elements marks-1=
        (vertices.elements.length-1)-selectionSize vertices.elements marks := by omega
    rw [size] at census
    exact census

/-- Join the mixed entry convention to the FULL numeric physical-profile
source formula over the ENTIRE original returned graph domain at every
sufficient fuel. Actual child graph sums are retained inside the dictionary. -/
theorem marked_tower_finite_hierarchy_contracted_ENTIRE_mixed_entry_ALL_numeric_profiles_source_census
    (fuel : Nat) (bound : 2*vertices.elements.length≤fuel+1)
    (proper : header≠fresh) (freshUnmarked : ¬marks fresh)
    (entryColor : entryMarked=decide (marks header))
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((if entryMarked then 1 else (vertices.elements.length-1)-selectionSize vertices.elements marks : Nat) : Int)*
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map (fun profile =>
        markedTowerFiniteHierarchyContractedNumericProfileSourceObservation fuel vertices header marks fresh depth profile consume)).sum=
      ((markedTowerRefinedMixedEntryStockListing vertices header marks fresh depth entryMarked).elements.map
        (fun data => consume (markedTowerHierarchyMixedEntryStockSignature vertices header marks fresh depth entryMarked data))).sum := by
  rw [marked_tower_finite_hierarchy_contracted_ENTIRE_original_graph_ALL_numeric_profiles_source_census
    fuel vertices header marks fresh depth bound consume]
  exact (marked_tower_hierarchy_mixed_entry_ENTIRE_signed_census vertices header marks fresh depth entryMarked
    proper freshUnmarked entryColor consume).symm

/-- Every full mixed-entry output key, including absent keys, has its exact
nonnegative original graph/independent-entry fiber cardinality. -/
theorem marked_tower_finite_hierarchy_contracted_ENTIRE_mixed_entry_ALL_numeric_profiles_source_fiber
    (fuel : Nat) (bound : 2*vertices.elements.length≤fuel+1)
    (proper : header≠fresh) (freshUnmarked : ¬marks fresh)
    (entryColor : entryMarked=decide (marks header))
    (wanted : MarkedTowerRefinedSourceSignature) :
    ((if entryMarked then 1 else (vertices.elements.length-1)-selectionSize vertices.elements marks : Nat) : Int)*
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map (fun profile =>
        markedTowerFiniteHierarchyContractedNumericProfileSourceObservation fuel vertices header marks fresh depth profile
          (fun signature => if signature=wanted then 1 else 0))).sum=
      (finiteCardinality ⟨subtypeListing (markedTowerRefinedMixedEntryStockListing vertices header marks fresh depth entryMarked)
        (fun data => markedTowerHierarchyMixedEntryStockSignature vertices header marks fresh depth entryMarked data=wanted)⟩ : Int) :=
  (marked_tower_finite_hierarchy_contracted_ENTIRE_mixed_entry_ALL_numeric_profiles_source_census vertices header marks fresh depth entryMarked
    fuel bound proper freshUnmarked entryColor (fun signature => if signature=wanted then 1 else 0)).trans
    (finite_listing_indicator_count_integer _ _)


end HierarchyContractedMixedEntryCensus

end ReducibleFlow.Formal


/-! FR557: independent child W factorization, numeric physical normalization and whole parent census. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u v

section HierarchyIndependentChildW
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (depth : Nat)
variable (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})

/-- The complete next-depth selected key of an independently supplied native child. -/
noncomputable def markedTowerFiniteIndependentChildHierarchySignature
    (data : MarkedTowerFiniteIndependentChildNativeFullTag fuel vertices frame marks depth q) :
    MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedHierarchySignature
    (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
    (markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))) data.fst.val))
    (some ⟨frame.entry q.val,frame.entryIn q.val⟩)
    (markedTowerFiniteNativeChildMarks frame marks q.val) none (depth+1) data.snd.val

noncomputable def markedTowerOriginalChildHierarchySignature
    (data : MarkedTowerFiniteOriginalChildFullTag vertices frame marks depth q) :
    MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedOriginalHierarchySignature
    (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
    (some ⟨frame.entry q.val,frame.entryIn q.val⟩)
    (markedTowerFiniteNativeChildMarks frame marks q.val) none (depth+1) data

variable (bound : 2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel)

theorem marked_tower_child_hierarchy_ENTIRE_native_original_forward_key
    (data : MarkedTowerFiniteIndependentChildNativeFullTag fuel vertices frame marks depth q) :
    markedTowerOriginalChildHierarchySignature vertices frame marks depth q
      ((markedTowerFiniteChildNativeOriginalFullTagLabels vertices frame marks depth fuel q bound).forward data)=
      markedTowerFiniteIndependentChildHierarchySignature fuel vertices frame marks depth q data := rfl

theorem marked_tower_child_hierarchy_ENTIRE_native_original_backward_key
    (data : MarkedTowerFiniteOriginalChildFullTag vertices frame marks depth q) :
    markedTowerFiniteIndependentChildHierarchySignature fuel vertices frame marks depth q
      ((markedTowerFiniteChildNativeOriginalFullTagLabels vertices frame marks depth fuel q bound).backward data)=
      markedTowerOriginalChildHierarchySignature vertices frame marks depth q data :=
  (marked_tower_child_hierarchy_ENTIRE_native_original_forward_key fuel vertices frame marks depth q bound
    ((markedTowerFiniteChildNativeOriginalFullTagLabels vertices frame marks depth fuel q bound).backward data)).symm.trans
    (congrArg (markedTowerOriginalChildHierarchySignature vertices frame marks depth q)
      ((markedTowerFiniteChildNativeOriginalFullTagLabels vertices frame marks depth fuel q bound).right_inverse data))

/-- These dictionaries count whole physical returned graphs and their actual
fresh-column tags. They are not an assumed recursive W evaluator. -/
noncomputable def markedTowerFiniteIndependentChildHierarchyW :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce
    ((markedTowerFiniteIndependentChildNativeFullTagListing fuel vertices frame marks depth q).elements.map
      (fun data => (markedTowerFiniteIndependentChildHierarchySignature fuel vertices frame marks depth q data,1)))

noncomputable def markedTowerOriginalChildHierarchyW :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce
    ((markedTowerFiniteOriginalChildFullTagListing vertices frame marks depth q).elements.map
      (fun data => (markedTowerOriginalChildHierarchySignature vertices frame marks depth q data,1)))

theorem marked_tower_child_hierarchy_ENTIRE_native_W_observation
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerFiniteIndependentChildHierarchyW fuel vertices frame marks depth q) consume=
      ((markedTowerFiniteIndependentChildNativeFullTagListing fuel vertices frame marks depth q).elements.map
        (fun data => consume (markedTowerFiniteIndependentChildHierarchySignature fuel vertices frame marks depth q data))).sum := by
  rw [markedTowerFiniteIndependentChildHierarchyW,weighted_table_coalesce_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]

theorem marked_tower_child_hierarchy_ENTIRE_original_W_observation
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerOriginalChildHierarchyW vertices frame marks depth q) consume=
      ((markedTowerFiniteOriginalChildFullTagListing vertices frame marks depth q).elements.map
        (fun data => consume (markedTowerOriginalChildHierarchySignature vertices frame marks depth q data))).sum := by
  rw [markedTowerOriginalChildHierarchyW,weighted_table_coalesce_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]

include bound in
theorem marked_tower_child_hierarchy_ENTIRE_native_original_W
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerFiniteIndependentChildHierarchyW fuel vertices frame marks depth q) consume=
      weightedTableObservation (markedTowerOriginalChildHierarchyW vertices frame marks depth q) consume := by
  rw [marked_tower_child_hierarchy_ENTIRE_native_W_observation,
    marked_tower_child_hierarchy_ENTIRE_original_W_observation]
  exact weighted_sum_relabel_integer _ _
    (markedTowerFiniteChildNativeOriginalFullTagLabels vertices frame marks depth fuel q bound) _ _ (fun _ => rfl)

/-- The called child dictionary has the genuine ALL-numeric-profile source
census at depth+1, with its physical entry/color factors and naming divisions. -/
theorem marked_tower_child_hierarchy_ENTIRE_original_W_numeric_profiles
    (sourceFuel : Nat)
    (enough : 2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤sourceFuel+1)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerOriginalChildHierarchyW vertices frame marks depth q) consume=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing
        (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
        (some ⟨frame.entry q.val,frame.entryIn q.val⟩)
        (markedTowerFiniteNativeChildMarks frame marks q.val) none).elements.map
        (fun profile => markedTowerFiniteHierarchyContractedNumericProfileSourceObservation sourceFuel
          (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
          (some ⟨frame.entry q.val,frame.entryIn q.val⟩)
          (markedTowerFiniteNativeChildMarks frame marks q.val) none (depth+1) profile consume)).sum := by
  rw [marked_tower_child_hierarchy_ENTIRE_original_W_observation]
  exact (marked_tower_finite_hierarchy_contracted_ENTIRE_original_graph_ALL_numeric_profiles_source_census sourceFuel
    (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
    (some ⟨frame.entry q.val,frame.entryIn q.val⟩)
    (markedTowerFiniteNativeChildMarks frame marks q.val) none (depth+1) enough consume).symm

theorem marked_tower_child_hierarchy_ENTIRE_child_options_numeric_profiles
    (sourceFuel targets : Nat) (flag : Bool)
    (enough : 2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤sourceFuel+1)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildOptionsFromTable targets depth flag
      (markedTowerOriginalChildHierarchyW vertices frame marks depth q)) consume=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing
        (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
        (some ⟨frame.entry q.val,frame.entryIn q.val⟩)
        (markedTowerFiniteNativeChildMarks frame marks q.val) none).elements.map
        (fun profile => markedTowerFiniteHierarchyContractedNumericProfileSourceObservation sourceFuel
          (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
          (some ⟨frame.entry q.val,frame.entryIn q.val⟩)
          (markedTowerFiniteNativeChildMarks frame marks q.val) none (depth+1) profile
          (fun signature => weightedTableObservation
            (markedTowerRefinedChildOptionAt targets depth flag signature) consume))).sum := by
  rw [marked_tower_refined_child_options_ENTIRE_consumer]
  exact marked_tower_child_hierarchy_ENTIRE_original_W_numeric_profiles vertices frame marks depth q sourceFuel enough _

end HierarchyIndependentChildW

theorem marked_tower_child_W_ENTIRE_observation_sum {K : Type u} {X : Type v}
    (table : FiniteWeightedTable K) (xs : List X) (observe : X → K → Int) :
    weightedTableObservation table (fun key => (xs.map (fun x => observe x key)).sum)=
      (xs.map (fun x => weightedTableObservation table (observe x))).sum := by
  unfold weightedTableObservation
  simp only [←sum_map_mul_left_integer]
  exact sum_map_exchange_integer _ _ _

/-- Distribute independent whole child populations through the simultaneous
literal sibling contraction, including all signed branch coefficients. -/
theorem marked_tower_refined_children_siblings_ENTIRE_varying_populations
    (depth n : Nat) (S : Fin n → Type u) (stocks : ∀ i,FiniteListing (S i))
    (branch : ∀ i,S i → FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (options : Fin n → FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (exactSlot : ∀ i consume,weightedTableObservation (options i) consume=
      ((stocks i).elements.map (fun source => weightedTableObservation (branch i source) consume)).sum)
    (acc : MarkedTowerRefinedSourceSignature) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth n options acc) consume=
      ((generalPiListing (finListing n) stocks).elements.map (fun sources =>
        weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth n
          (fun i => branch i (sources i)) acc) consume)).sum := by
  induction n generalizing acc with
  | zero =>
    have one : finiteCardinality ⟨generalPiListing (finListing 0) stocks⟩=1 := by
      rw [cardinality_pi_general (finListing 0) (fun i => ⟨stocks i⟩)]
      rfl
    change _=(_ : List Int).sum
    simp only [markedTowerRefinedChildrenSiblingFold,weightedTableObservation,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.one_mul,Int.add_zero]
    rw [finite_listing_constant_integer,one,Int.natCast_one,Int.mul_one]
  | succ n ih =>
    rw [markedTowerRefinedChildrenSiblingFold,weighted_table_coalesce_observation,
      weighted_table_bind_observation,exactSlot]
    have tail : ∀ first : S 0,
        weightedTableObservation (branch 0 first) (fun added =>
          weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth n
            (fun i => options i.succ) (markedTowerRefinedChildrenMerge depth acc added)) consume)=
        ((generalPiListing (finListing n) (fun i => stocks i.succ)).elements.map (fun rest =>
          weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth (n+1)
            (Fin.cases (branch 0 first) (fun i => branch i.succ (rest i))) acc) consume)).sum := by
      intro first
      refine (weighted_table_observation_congr (branch 0 first) _ _ (fun added =>
        ih (fun i => S i.succ) (fun i => stocks i.succ) (fun i => branch i.succ)
          (fun i => options i.succ) (fun i => exactSlot i.succ)
          (markedTowerRefinedChildrenMerge depth acc added))).trans ?_
      refine (marked_tower_child_W_ENTIRE_observation_sum (branch 0 first)
        (generalPiListing (finListing n) (fun i => stocks i.succ)).elements
        (fun rest added => weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth n
          (fun i => branch i.succ (rest i)) (markedTowerRefinedChildrenMerge depth acc added)) consume)).trans ?_
      apply congrArg List.sum
      apply List.map_congr_left
      intro rest _
      rw [markedTowerRefinedChildrenSiblingFold,weighted_table_coalesce_observation,
        weighted_table_bind_observation]
      rfl
    rw [congrArg List.sum (List.map_congr_left (fun first _ => tail first))]
    let labels : LabelIso (S 0 × (∀ i : Fin n,S i.succ)) (∀ i : Fin (n+1),S i) := {
      forward := fun pair => Fin.cases pair.1 pair.2
      backward := fun f => (f 0,fun i => f i.succ)
      left_inverse := by intro pair; rfl
      right_inverse := by
        intro f
        funext i
        exact Fin.cases rfl (fun _ => rfl) i }
    let weight := fun pair : S 0 × (∀ i : Fin n,S i.succ) =>
      weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth (n+1)
        (Fin.cases (branch 0 pair.1) (fun i => branch i.succ (pair.2 i))) acc) consume
    refine (weighted_product_sum_integer (stocks 0)
      (generalPiListing (finListing n) (fun i => stocks i.succ)) weight).symm.trans ?_
    apply weighted_sum_relabel_integer _ _ labels weight _
    intro pair
    have same : Fin.cases (branch 0 pair.1) (fun i => branch i.succ (pair.2 i))=
        (fun i => branch i (labels.forward pair i)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    change weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth (n+1) _ acc) consume=_
    rw [same]

section HierarchyWholeChildChoices
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (depth : Nat)

abbrev MarkedTowerFiniteHierarchyCompatibleChildChoices :=
  Sigma (fun children : {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
      MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children} =>
    MarkedTowerFiniteALLChildShooterTags fuel vertices frame marks children.val depth)

noncomputable def markedTowerFiniteHierarchyCompatibleChildChoicesListing :
    FiniteListing (MarkedTowerFiniteHierarchyCompatibleChildChoices fuel vertices frame marks depth) :=
  sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks) (fun children =>
    markedTowerFiniteALLChildShooterTagsListing fuel vertices frame marks children.val depth)

abbrev MarkedTowerOriginalHierarchyALLChildChoices :=
  ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
    MarkedTowerFiniteOriginalChildFullTag vertices frame marks depth q

noncomputable def markedTowerOriginalHierarchyALLChildChoicesListing :
    FiniteListing (MarkedTowerOriginalHierarchyALLChildChoices vertices frame marks depth) :=
  generalPiListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame))
    (markedTowerFiniteOriginalChildFullTagListing vertices frame marks depth)

variable (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q)
variable (bounds : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
  2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel)

/-- BOTH whole child/tag maps retain the actual accepted child graphs;
compatibility is discharged by the derived physical fat-cell mark condition. -/
noncomputable def markedTowerHierarchyCompatibleOriginalALLChildLabels :
    LabelIso (MarkedTowerFiniteHierarchyCompatibleChildChoices fuel vertices frame marks depth)
      (MarkedTowerOriginalHierarchyALLChildChoices vertices frame marks depth) :=
  (markedTowerFiniteCompatibleALLChildNativeFullTagLabels fuel vertices frame marks depth).trans
    ((markedTowerFiniteCompatibleIndependentChildFullTagLabels fuel vertices frame marks depth populated).trans
      (dependentPiFiberwiseLabels _ _ (fun q =>
        markedTowerFiniteChildNativeOriginalFullTagLabels vertices frame marks depth fuel q (bounds q))))

theorem marked_tower_hierarchy_ENTIRE_ALL_child_original_input_coordinates
    (data : MarkedTowerFiniteHierarchyCompatibleChildChoices fuel vertices frame marks depth)
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) :
    markedTowerOriginalChildHierarchySignature vertices frame marks depth q
      ((markedTowerHierarchyCompatibleOriginalALLChildLabels fuel vertices frame marks depth populated bounds).forward data q)=
      markedTowerFiniteHierarchyChildInputSignature fuel vertices frame marks data.fst.val q.val q.property depth (data.snd q) := by
  rw [marked_tower_finite_hierarchy_ENTIRE_child_actual_input]
  change markedTowerRefinedHierarchySignature _ _ _ _ _ _
    (((markedTowerFiniteALLChildNativeFullTagLabels fuel vertices frame marks data.fst.val depth).forward data.snd q).val)=_
  apply congrArg (markedTowerRefinedHierarchySignature
    (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
    (markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks data.fst.val q.val q.property))
    (some ⟨frame.entry q.val,frame.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks frame marks q.val) none (depth+1))
  funext a
  cases a <;> rfl

theorem marked_tower_hierarchy_ENTIRE_ALL_child_original_inverse_and_keys :
    let labels := markedTowerHierarchyCompatibleOriginalALLChildLabels fuel vertices frame marks depth populated bounds
    (∀ data,labels.backward (labels.forward data)=data) ∧
    (∀ data,labels.forward (labels.backward data)=data) ∧
    (∀ data q,markedTowerFiniteHierarchyChildInputSignature fuel vertices frame marks
      (labels.backward data).fst.val q.val q.property depth ((labels.backward data).snd q)=
      markedTowerOriginalChildHierarchySignature vertices frame marks depth q (data q)) := by
  refine ⟨LabelIso.left_inverse _,LabelIso.right_inverse _,?_⟩
  intro data q
  exact (marked_tower_hierarchy_ENTIRE_ALL_child_original_input_coordinates fuel vertices frame marks depth populated bounds
    ((markedTowerHierarchyCompatibleOriginalALLChildLabels fuel vertices frame marks depth populated bounds).backward data) q).symm.trans
    (congrArg (fun family => markedTowerOriginalChildHierarchySignature vertices frame marks depth q (family q))
      ((markedTowerHierarchyCompatibleOriginalALLChildLabels fuel vertices frame marks depth populated bounds).right_inverse data))

end HierarchyWholeChildChoices

section HierarchyOriginalChildContraction
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner)) (depth : Nat)

/-- Independent whole child W dictionaries are called once per actual fat
slot, before the simultaneous source-signature contraction. -/
noncomputable def markedTowerOriginalHierarchyALLChildrenDictionary :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let slots := listingLabelIso roster
  markedTowerRefinedChildrenSiblingFold depth roster.elements.length (fun i =>
    let q := slots.backward i
    markedTowerRefinedChildOptionsFromTable
      (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q.val).elements.length depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q.val)
      (markedTowerOriginalChildHierarchyW vertices frame marks depth q)) (markedTowerRefinedChildrenZero depth)

noncomputable def markedTowerOriginalHierarchyALLChildBranchDictionary
    (data : MarkedTowerOriginalHierarchyALLChildChoices vertices frame marks depth) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let slots := listingLabelIso roster
  markedTowerRefinedChildrenSiblingFold depth roster.elements.length (fun i =>
    let q := slots.backward i
    markedTowerRefinedChildOptionAt
      (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q.val).elements.length depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q.val)
      (markedTowerOriginalChildHierarchySignature vertices frame marks depth q (data q))) (markedTowerRefinedChildrenZero depth)

theorem marked_tower_hierarchy_ENTIRE_ALL_original_child_W_contraction
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerOriginalHierarchyALLChildrenDictionary vertices frame marks ret outer depth) consume=
      ((markedTowerOriginalHierarchyALLChildChoicesListing vertices frame marks depth).elements.map (fun data =>
        weightedTableObservation (markedTowerOriginalHierarchyALLChildBranchDictionary vertices frame marks ret outer depth data) consume)).sum := by
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let slots := listingLabelIso roster
  let S := MarkedTowerFiniteOriginalChildFullTag vertices frame marks depth
  let stocks := markedTowerFiniteOriginalChildFullTagListing vertices frame marks depth
  let branch := fun q data => markedTowerRefinedChildOptionAt
    (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q.val).elements.length depth
    (levelActualReturnShot outer.val (ret.map frame.owner) q.val)
    (markedTowerOriginalChildHierarchySignature vertices frame marks depth q data)
  have counted := marked_tower_refined_children_siblings_ENTIRE_varying_populations depth roster.elements.length
    (fun i => S (slots.backward i)) (fun i => stocks (slots.backward i))
    (fun i => branch (slots.backward i)) _
    (fun i consume => (marked_tower_refined_child_options_ENTIRE_consumer _ depth _ _ consume).trans
      (marked_tower_child_hierarchy_ENTIRE_original_W_observation vertices frame marks depth (slots.backward i) _))
    (markedTowerRefinedChildrenZero depth) consume
  let labels := dependentPiReindexLabels slots.symm S
  have reindex := weighted_sum_relabel_integer
    (generalPiListing roster stocks)
    (generalPiListing (finListing roster.elements.length) (fun i => stocks (slots.backward i))) labels
    (fun data => weightedTableObservation (markedTowerOriginalHierarchyALLChildBranchDictionary vertices frame marks ret outer depth data) consume)
    (fun data => weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth roster.elements.length
      (fun i => branch (slots.backward i) (data i)) (markedTowerRefinedChildrenZero depth)) consume) (fun _ => rfl)
  exact counted.trans reindex.symm

variable (fuel : Nat)
variable (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q)
variable (bounds : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
  2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel)

theorem marked_tower_hierarchy_ENTIRE_ALL_child_W_actual_branch
    (data : MarkedTowerFiniteHierarchyCompatibleChildChoices fuel vertices frame marks depth) :
    markedTowerOriginalHierarchyALLChildBranchDictionary vertices frame marks ret outer depth
      ((markedTowerHierarchyCompatibleOriginalALLChildLabels fuel vertices frame marks depth populated bounds).forward data)=
      markedTowerFiniteHierarchyALLChildSourceDictionary fuel vertices frame marks ret outer data.fst.val depth
        (fun q fat => data.snd ⟨q,fat⟩) := by
  unfold markedTowerOriginalHierarchyALLChildBranchDictionary markedTowerFiniteHierarchyALLChildSourceDictionary
  dsimp only
  apply congrArg (fun options => markedTowerRefinedChildrenSiblingFold depth _ options (markedTowerRefinedChildrenZero depth))
  funext i
  rw [marked_tower_hierarchy_ENTIRE_ALL_child_original_input_coordinates]

include populated bounds in
/-- The entire compatible physical child population factors into independent
next-depth W dictionaries. Actual source lifts, return flags and degree bins
are retained, and no supplied grammar restricts the child graph population. -/
theorem marked_tower_hierarchy_ENTIRE_ALL_child_W_actual_source_population
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerOriginalHierarchyALLChildrenDictionary vertices frame marks ret outer depth) consume=
      ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
        weightedTableObservation (markedTowerFiniteHierarchyALLRoutedChildrenDictionary
          fuel vertices frame marks ret outer children.val depth) consume)).sum := by
  rw [marked_tower_hierarchy_ENTIRE_ALL_original_child_W_contraction]
  let labels := markedTowerHierarchyCompatibleOriginalALLChildLabels fuel vertices frame marks depth populated bounds
  have relabel := weighted_sum_relabel_integer
    (markedTowerFiniteHierarchyCompatibleChildChoicesListing fuel vertices frame marks depth)
    (markedTowerOriginalHierarchyALLChildChoicesListing vertices frame marks depth) labels
    (fun data => weightedTableObservation (markedTowerFiniteHierarchyALLChildSourceDictionary
      fuel vertices frame marks ret outer data.fst.val depth (fun q fat => data.snd ⟨q,fat⟩)) consume)
    (fun data => weightedTableObservation (markedTowerOriginalHierarchyALLChildBranchDictionary vertices frame marks ret outer depth data) consume)
    (fun data => congrArg (fun table => weightedTableObservation table consume)
      (marked_tower_hierarchy_ENTIRE_ALL_child_W_actual_branch vertices frame marks ret outer depth fuel populated bounds data).symm)
  refine relabel.symm.trans ?_
  rw [markedTowerFiniteHierarchyCompatibleChildChoicesListing,weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro children _
  rw [markedTowerFiniteHierarchyALLRoutedChildrenDictionary,weighted_table_coalesce_observation]
  change _=(_ : List Int).sum
  rw [flat_map_weight_sum_integer]
  rfl

end HierarchyOriginalChildContraction

section HierarchyIndependentParentW
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (ret : Option C) (depth : Nat)

/-- The original fat-cell mark guard is retained; within it the parent uses
independent original child W dictionaries rather than a compatible-family sum. -/
noncomputable def markedTowerOriginalHierarchyIndependentParentDictionary
    (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  if ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q then
    weightedTableCoalesce ((markedTowerFiniteRefinedALLThinTagsListing frame marks ret outer depth).elements.flatMap
      (fun hard => weightedTablePushforward (markedTowerRefinedChildrenMerge depth
        (markedTowerFiniteRefinedThinParentSignature vertices frame header marks ret outer depth hard))
        (markedTowerOriginalHierarchyALLChildrenDictionary vertices frame marks ret outer depth)))
  else []

variable (fuel : Nat)
variable (bounds : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
  2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel)

include bounds in
/-- Replacing the ENTIRE compatible child family by independent next-depth
W calls preserves the actual whole parent, including all singleton/root tags. -/
theorem marked_tower_hierarchy_ENTIRE_independent_parent_W_actual_population
    (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerOriginalHierarchyIndependentParentDictionary vertices frame header marks ret depth outer) consume=
      ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
        weightedTableObservation (markedTowerFiniteHierarchyWholeParentDictionary
          fuel vertices frame header marks ret outer children.val depth) consume)).sum := by
  by_cases populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q
  · rw [markedTowerOriginalHierarchyIndependentParentDictionary,ite_eq_left populated,weighted_table_coalesce_observation]
    change (_ : List Int).sum=_
    rw [flat_map_weight_sum_integer]
    change ((markedTowerFiniteRefinedALLThinTagsListing frame marks ret outer depth).elements.map (fun hard =>
      weightedTableObservation (weightedTablePushforward (markedTowerRefinedChildrenMerge depth
        (markedTowerFiniteRefinedThinParentSignature vertices frame header marks ret outer depth hard))
        (markedTowerOriginalHierarchyALLChildrenDictionary vertices frame marks ret outer depth)) consume)).sum=_
    simp only [weighted_table_pushforward_observation,
      marked_tower_hierarchy_ENTIRE_ALL_child_W_actual_source_population
        vertices frame marks ret outer depth fuel populated bounds]
    rw [sum_map_exchange_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro children _
    rw [markedTowerFiniteHierarchyWholeParentDictionary,weighted_table_coalesce_observation]
    change _=(_ : List Int).sum
    rw [flat_map_weight_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro hard _
    exact (weighted_table_pushforward_observation _ _ consume).symm
  · rw [markedTowerOriginalHierarchyIndependentParentDictionary,ite_eq_right populated]
    change 0=(_ : List Int).sum
    have impossible : ∀ children : {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children},False := by
      intro children
      exact populated ((marked_tower_finite_ENTIRE_child_compatibility_iff_fat_mark_population
        fuel vertices frame marks children.val).mp children.property)
    have zero := congrArg List.sum (List.map_congr_left
      (l := (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements)
      (fun children _ => (show weightedTableObservation (markedTowerFiniteHierarchyWholeParentDictionary
          fuel vertices frame header marks ret outer children.val depth) consume=0 from (impossible children).elim)))
    exact (zero.trans (sum_map_zero_integer _)).symm

noncomputable def markedTowerOriginalHierarchyIndependentFULLKeyDictionary
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce
    ((markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key).elements.flatMap
      (fun outer => markedTowerOriginalHierarchyIndependentParentDictionary vertices frame header marks ret depth outer.val))

include bounds in
theorem marked_tower_hierarchy_ENTIRE_independent_child_W_FULL_key_contraction
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerOriginalHierarchyIndependentFULLKeyDictionary vertices frame header marks ret depth indexing key) consume=
      weightedTableObservation (markedTowerFiniteHierarchyContractedFULLKeyDictionary fuel vertices frame header marks ret depth indexing key) consume := by
  rw [markedTowerOriginalHierarchyIndependentFULLKeyDictionary,markedTowerFiniteHierarchyContractedFULLKeyDictionary,
    weighted_table_coalesce_observation,weighted_table_coalesce_observation]
  change (_ : List Int).sum=(_ : List Int).sum
  rw [flat_map_weight_sum_integer,flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro outer _
  refine (marked_tower_hierarchy_ENTIRE_independent_parent_W_actual_population
    vertices frame header marks ret depth fuel bounds outer.val consume).trans ?_
  rw [flat_map_weight_sum_integer]
  rfl

noncomputable def markedTowerOriginalHierarchyIndependentALLFULLKeysDictionary
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.flatMap
      (markedTowerOriginalHierarchyIndependentFULLKeyDictionary vertices frame header marks ret depth indexing))

noncomputable def markedTowerOriginalHierarchyIndependentALLChildNamingsDictionary :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce ((markedTowerFiniteNativeChildIndexingListing frame).elements.flatMap
    (markedTowerOriginalHierarchyIndependentALLFULLKeysDictionary vertices frame header marks ret depth))

include bounds in
theorem marked_tower_hierarchy_ENTIRE_independent_child_W_ALL_keys_contraction
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerOriginalHierarchyIndependentALLFULLKeysDictionary vertices frame header marks ret depth indexing) consume=
      weightedTableObservation (markedTowerFiniteHierarchyContractedALLFULLKeysDictionary fuel vertices frame header marks ret depth indexing) consume := by
  rw [markedTowerOriginalHierarchyIndependentALLFULLKeysDictionary,markedTowerFiniteHierarchyContractedALLFULLKeysDictionary,
    weighted_table_coalesce_observation,weighted_table_coalesce_observation]
  change (_ : List Int).sum=(_ : List Int).sum
  rw [flat_map_weight_sum_integer,flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  exact marked_tower_hierarchy_ENTIRE_independent_child_W_FULL_key_contraction vertices frame header marks ret depth fuel bounds indexing key consume

include bounds in
theorem marked_tower_hierarchy_ENTIRE_independent_child_W_ALL_child_namings_contraction
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerOriginalHierarchyIndependentALLChildNamingsDictionary vertices frame header marks ret depth) consume=
      weightedTableObservation (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices frame header marks ret depth) consume := by
  rw [markedTowerOriginalHierarchyIndependentALLChildNamingsDictionary,markedTowerFiniteHierarchyContractedALLChildNamingsDictionary,
    weighted_table_coalesce_observation,weighted_table_coalesce_observation]
  change (_ : List Int).sum=(_ : List Int).sum
  rw [flat_map_weight_sum_integer,flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro indexing _
  exact marked_tower_hierarchy_ENTIRE_independent_child_W_ALL_keys_contraction vertices frame header marks ret depth fuel bounds indexing consume

include bounds in
/-- The naming division remains exact separately for EVERY selected output
after the compatible child sum has been replaced by independent child W calls. -/
theorem marked_tower_hierarchy_ENTIRE_independent_child_W_ALL_namings_exact_fiber
    (fresh : C) (returned : ret=some fresh) (root : frame.entry frame.root=header)
    (wanted : MarkedTowerRefinedSourceSignature) :
    let numerator := weightedTableLookup
      (markedTowerOriginalHierarchyIndependentALLChildNamingsDictionary vertices frame header marks ret depth) wanted
    let count := (finiteCardinality ⟨subtypeListing
      (markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame header marks (some fresh) depth fresh)
      (fun data => markedTowerFiniteHierarchyUnindexedSignature fuel vertices frame header marks fresh depth data=wanted)⟩ : Int)
    let names := (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)
    numerator=names*count ∧ numerator/names=count ∧ numerator%names=0 := by
  subst ret
  dsimp only
  change weightedTableObservation _ _=_ ∧ _
  rw [marked_tower_hierarchy_ENTIRE_independent_child_W_ALL_child_namings_contraction
    vertices frame header marks (some fresh) depth fuel bounds]
  have same : weightedTableLookup
      (markedTowerOriginalHierarchyIndependentALLChildNamingsDictionary vertices frame header marks (some fresh) depth) wanted=
      weightedTableLookup
      (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary fuel vertices frame header marks (some fresh) depth) wanted :=
    marked_tower_hierarchy_ENTIRE_independent_child_W_ALL_child_namings_contraction
      vertices frame header marks (some fresh) depth fuel bounds _
  rw [same]
  exact marked_tower_finite_hierarchy_contracted_ENTIRE_ALL_child_namings_source_fiber
    fuel vertices frame header marks depth fresh root wanted

end HierarchyIndependentParentW

/-- A uniform finite representation bound for every independently chosen
physical child; no graph or grammar assumption supplies this bound. -/
theorem marked_tower_child_hierarchy_ENTIRE_uniform_fuel_bound
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) :
    2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤
      2*(vertices.elements.length+1) := by
  let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
  have optionSize := (listing_length_independent (optionListing cell) (optionVertexListing cell)).trans
    (option_vertex_listing_length cell)
  have cellSize := subtypeListing_length vertices (fun a => frame.owner a=q.val)
  have bound := List.length_filter_le (fun a => decide (frame.owner a=q.val)) vertices.elements
  change (optionListing cell).elements.length=1+cell.elements.length at optionSize
  change cell.elements.length=_ at cellSize
  change 2*(optionListing cell).elements.length≤2*(vertices.elements.length+1)
  omega

section HierarchyIndependentWNumericProfiles
variable {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)

/-- The actual physical color/entry factors and both naming divisions now
multiply a parent assembled from independent whole child W dictionaries. -/
noncomputable def markedTowerOriginalHierarchyIndependentNumericProfileObservation
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (consume : MarkedTowerRefinedSourceSignature → Int) : Int :=
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  (((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
    (markedTowerPhysicalLabelPool vertices frame marks false).elements.length : Nat) : Int) *
    weightedTableObservation
      (markedTowerOriginalHierarchyIndependentALLChildNamingsDictionary vertices frame header marks (some fresh) depth) consume) /
    ((markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)

theorem marked_tower_hierarchy_ENTIRE_independent_child_W_numeric_profile_observation
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    markedTowerOriginalHierarchyIndependentNumericProfileObservation vertices header marks fresh depth profile consume=
      markedTowerFiniteHierarchyContractedNumericProfileSourceObservation (2*(vertices.elements.length+1))
        vertices header marks fresh depth profile consume := by
  unfold markedTowerOriginalHierarchyIndependentNumericProfileObservation
    markedTowerFiniteHierarchyContractedNumericProfileSourceObservation
  dsimp only
  rw [marked_tower_hierarchy_ENTIRE_independent_child_W_ALL_child_namings_contraction
    vertices _ header marks (some fresh) depth (2*(vertices.elements.length+1))
    (marked_tower_child_hierarchy_ENTIRE_uniform_fuel_bound vertices _)]

/-- The entire original graph/tag domain has the ALL-profile census after
substitution of independent whole child W calls, retaining the actual next-depth
hierarchy keys and every physical color/entry factor. This is not yet the
production numeric recursive-W or cache theorem. -/
theorem marked_tower_hierarchy_ENTIRE_original_graph_independent_child_W_census
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
      (fun profile => markedTowerOriginalHierarchyIndependentNumericProfileObservation
        vertices header marks fresh depth profile consume)).sum=
      ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
        (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum := by
  simp only [marked_tower_hierarchy_ENTIRE_independent_child_W_numeric_profile_observation]
  exact marked_tower_finite_hierarchy_contracted_ENTIRE_original_graph_ALL_numeric_profiles_source_census
    (2*(vertices.elements.length+1)) vertices header marks fresh depth (by omega) consume

theorem marked_tower_hierarchy_ENTIRE_original_graph_independent_child_W_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
      (fun profile => markedTowerOriginalHierarchyIndependentNumericProfileObservation
        vertices header marks fresh depth profile (fun signature => if signature=wanted then 1 else 0))).sum=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
        (fun data => markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_hierarchy_ENTIRE_original_graph_independent_child_W_census vertices header marks fresh depth
    (fun signature => if signature=wanted then 1 else 0)).trans (finite_listing_indicator_count_integer _ _)

theorem marked_tower_hierarchy_ENTIRE_mixed_entry_independent_child_W_census
    (entryMarked : Bool) (proper : header≠fresh) (freshUnmarked : ¬marks fresh)
    (entryColor : entryMarked=decide (marks header))
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((if entryMarked then 1 else (vertices.elements.length-1)-selectionSize vertices.elements marks : Nat) : Int)*
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (fun profile => markedTowerOriginalHierarchyIndependentNumericProfileObservation
          vertices header marks fresh depth profile consume)).sum=
      ((markedTowerRefinedMixedEntryStockListing vertices header marks fresh depth entryMarked).elements.map
        (fun data => consume (markedTowerHierarchyMixedEntryStockSignature vertices header marks fresh depth entryMarked data))).sum := by
  rw [marked_tower_hierarchy_ENTIRE_original_graph_independent_child_W_census]
  exact (marked_tower_hierarchy_mixed_entry_ENTIRE_signed_census vertices header marks fresh depth entryMarked
    proper freshUnmarked entryColor consume).symm

theorem marked_tower_hierarchy_ENTIRE_mixed_entry_independent_child_W_fiber
    (entryMarked : Bool) (proper : header≠fresh) (freshUnmarked : ¬marks fresh)
    (entryColor : entryMarked=decide (marks header)) (wanted : MarkedTowerRefinedSourceSignature) :
    ((if entryMarked then 1 else (vertices.elements.length-1)-selectionSize vertices.elements marks : Nat) : Int)*
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (fun profile => markedTowerOriginalHierarchyIndependentNumericProfileObservation
          vertices header marks fresh depth profile (fun signature => if signature=wanted then 1 else 0))).sum=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedMixedEntryStockListing vertices header marks fresh depth entryMarked)
        (fun data => markedTowerHierarchyMixedEntryStockSignature vertices header marks fresh depth entryMarked data=wanted)⟩ : Int) :=
  (marked_tower_hierarchy_ENTIRE_mixed_entry_independent_child_W_census vertices header marks fresh depth
    entryMarked proper freshUnmarked entryColor (fun signature => if signature=wanted then 1 else 0)).trans
    (finite_listing_indicator_count_integer _ _)

end HierarchyIndependentWNumericProfiles

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A numeric fixed-entry graph dictionary, defined from the entire original
returned graph/tag domain. Identifying this dictionary with the production
recursive W evaluator is a separate obligation. -/
noncomputable def markedTowerNumericFixedEntryHierarchyGraphW
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  let proper := marks-bitValue entryMarked
  let plain := size-marks-bitValue (!entryMarked)
  let vertices := optionListing (markedTowerNumericReturnedCellListing proper plain)
  let header := some (markedTowerNumericReturnedCellEntry proper plain)
  let colored := markedTowerNumericReturnedCellMarks proper plain
  weightedTableCoalesce
    ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header colored none depth).elements.map
      (fun data => (markedTowerRefinedOriginalHierarchySignature vertices header colored none depth data,1)))

section NumericPointedHierarchy
variable {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop) (depth : Nat)

/-- The physical entry and the actual fresh return are fixed by the numeric
color normalization, for every returned graph and every complete route tag. -/
noncomputable def markedTowerOriginalPointedHierarchyNumericLabels :
    let properMarks := fun a => marks a ∧ a≠entry
    let proper := (splitSelectedListing vertices properMarks).elements.length
    let plain := (splitComplementListing vertices properMarks).elements.length-1
    LabelIso (MarkedTowerRefinedOriginalReturnedTaggedGraphs (optionListing vertices) (some entry)
      (markedTowerReturnedPointedCellMarks entry marks) none depth)
      (MarkedTowerRefinedOriginalReturnedTaggedGraphs
        (optionListing (markedTowerNumericReturnedCellListing proper plain))
        (some (markedTowerNumericReturnedCellEntry proper plain))
        (markedTowerNumericReturnedCellMarks proper plain) none depth) := by
  dsimp only
  let properMarks := fun a => marks a ∧ a≠entry
  have outside : ¬properMarks entry := fun marked => marked.2 rfl
  let labels := protectedOptionLabels (coloredCanonicalLabels outside vertices)
  have root := congrArg some (colored_canonical_labels_root outside vertices)
  have colors : ∀ a : Option C,markedTowerReturnedPointedCellMarks entry marks a ↔
      markedTowerNumericReturnedCellMarks _ _ (labels.forward a) := by
    intro a
    cases a with
    | none => exact Iff.rfl
    | some a => exact (colored_canonical_labels_color outside vertices a).symm
  exact markedTowerRefinedOriginalReturnedTagRelabelLabels (optionListing vertices)
    (optionListing (markedTowerNumericReturnedCellListing _ _)) labels (some entry)
    (some (markedTowerNumericReturnedCellEntry _ _)) (markedTowerReturnedPointedCellMarks entry marks)
    (markedTowerNumericReturnedCellMarks _ _) none none depth root colors rfl

theorem marked_tower_pointed_hierarchy_ENTIRE_numeric_forward_key
    (data : MarkedTowerRefinedOriginalReturnedTaggedGraphs (optionListing vertices) (some entry)
      (markedTowerReturnedPointedCellMarks entry marks) none depth) :
    let properMarks := fun a => marks a ∧ a≠entry
    let proper := (splitSelectedListing vertices properMarks).elements.length
    let plain := (splitComplementListing vertices properMarks).elements.length-1
    markedTowerRefinedOriginalHierarchySignature (optionListing vertices) (some entry)
      (markedTowerReturnedPointedCellMarks entry marks) none depth data=
      markedTowerRefinedOriginalHierarchySignature
        (optionListing (markedTowerNumericReturnedCellListing proper plain))
        (some (markedTowerNumericReturnedCellEntry proper plain))
        (markedTowerNumericReturnedCellMarks proper plain) none depth
        ((markedTowerOriginalPointedHierarchyNumericLabels vertices entry marks depth).forward data) := by
  dsimp only
  exact marked_tower_refined_original_hierarchy_ENTIRE_relabel_signature _ _ _ _ _ _ _ _ _ depth _ _ rfl data

theorem marked_tower_pointed_hierarchy_ENTIRE_numeric_backward_key
    (data : MarkedTowerRefinedOriginalReturnedTaggedGraphs
      (optionListing (markedTowerNumericReturnedCellListing
        (splitSelectedListing vertices (fun a => marks a ∧ a≠entry)).elements.length
        ((splitComplementListing vertices (fun a => marks a ∧ a≠entry)).elements.length-1)))
      (some (markedTowerNumericReturnedCellEntry _ _)) (markedTowerNumericReturnedCellMarks _ _) none depth) :
    markedTowerRefinedOriginalHierarchySignature (optionListing vertices) (some entry)
      (markedTowerReturnedPointedCellMarks entry marks) none depth
      ((markedTowerOriginalPointedHierarchyNumericLabels vertices entry marks depth).backward data)=
      markedTowerRefinedOriginalHierarchySignature _ _ _ none depth data := by
  have forward := marked_tower_pointed_hierarchy_ENTIRE_numeric_forward_key vertices entry marks depth
    ((markedTowerOriginalPointedHierarchyNumericLabels vertices entry marks depth).backward data)
  dsimp only at forward
  rw [(markedTowerOriginalPointedHierarchyNumericLabels vertices entry marks depth).right_inverse] at forward
  exact forward

theorem marked_tower_pointed_hierarchy_ENTIRE_size_mark_entry_W_observation
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedOriginalReturnedTaggedGraphListing (optionListing vertices) (some entry)
      (markedTowerReturnedPointedCellMarks entry marks) none depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalHierarchySignature (optionListing vertices) (some entry)
        (markedTowerReturnedPointedCellMarks entry marks) none depth data))).sum=
      weightedTableObservation (markedTowerNumericFixedEntryHierarchyGraphW vertices.elements.length
        (selectionSize vertices.elements marks) (decide (marks entry)) depth) consume := by
  have parameters := marked_tower_original_pointed_cell_ENTIRE_numeric_state_parameters vertices entry marks
  let properMarks := fun a => marks a ∧ a≠entry
  let proper := (splitSelectedListing vertices properMarks).elements.length
  let plain := (splitComplementListing vertices properMarks).elements.length-1
  let target := optionListing (markedTowerNumericReturnedCellListing proper plain)
  let root := some (markedTowerNumericReturnedCellEntry proper plain)
  let colored := markedTowerNumericReturnedCellMarks proper plain
  have relabel := weighted_sum_relabel_integer
    (markedTowerRefinedOriginalReturnedTaggedGraphListing (optionListing vertices) (some entry)
      (markedTowerReturnedPointedCellMarks entry marks) none depth)
    (markedTowerRefinedOriginalReturnedTaggedGraphListing target root colored none depth)
    (markedTowerOriginalPointedHierarchyNumericLabels vertices entry marks depth)
    (fun data => consume (markedTowerRefinedOriginalHierarchySignature (optionListing vertices) (some entry)
      (markedTowerReturnedPointedCellMarks entry marks) none depth data))
    (fun data => consume (markedTowerRefinedOriginalHierarchySignature target root colored none depth data))
    (fun data => congrArg consume (marked_tower_pointed_hierarchy_ENTIRE_numeric_forward_key vertices entry marks depth data))
  dsimp only [target,root,colored,proper,plain,properMarks] at parameters relabel
  rw [parameters.1,parameters.2] at relabel
  refine relabel.trans ?_
  rw [markedTowerNumericFixedEntryHierarchyGraphW,weighted_table_coalesce_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]

end NumericPointedHierarchy

theorem marked_tower_child_hierarchy_ENTIRE_numeric_W_observation
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (depth : Nat)
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerOriginalChildHierarchyW vertices frame marks depth q) consume=
      weightedTableObservation (markedTowerNumericFixedEntryHierarchyGraphW
        (subtypeListing vertices (fun a => frame.owner a=q.val)).elements.length
        (selectionSize (subtypeListing vertices (fun a => frame.owner a=q.val)).elements (fun a => marks a.val))
        (decide (marks (frame.entry q.val))) (depth+1)) consume := by
  rw [marked_tower_child_hierarchy_ENTIRE_original_W_observation]
  let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
  let entry : SelfcoreTowerCell frame.owner q.val := ⟨frame.entry q.val,frame.entryIn q.val⟩
  let properMarks := fun a : SelfcoreTowerCell frame.owner q.val => marks a.val ∧ a≠entry
  let proper := (splitSelectedListing cell properMarks).elements.length
  let plain := (splitComplementListing cell properMarks).elements.length-1
  let target := optionListing (markedTowerNumericReturnedCellListing proper plain)
  let root := some (markedTowerNumericReturnedCellEntry proper plain)
  let colored := markedTowerNumericReturnedCellMarks proper plain
  let pointedMarks := markedTowerReturnedPointedCellMarks entry (fun a => marks a.val)
  have colors : ∀ a,markedTowerFiniteNativeChildMarks frame marks q.val a ↔ pointedMarks a := by
    intro a
    cases a <;> exact Iff.rfl
  let point := markedTowerRefinedOriginalReturnedTagRelabelLabels
    (optionListing cell) (optionListing cell) (LabelIso.identity _) (some entry) (some entry)
    (markedTowerFiniteNativeChildMarks frame marks q.val) pointedMarks none none (depth+1) rfl colors rfl
  let numeric := markedTowerOriginalPointedHierarchyNumericLabels cell entry (fun a => marks a.val) (depth+1)
  let labels := point.trans numeric
  have relabel := weighted_sum_relabel_integer
    (markedTowerFiniteOriginalChildFullTagListing vertices frame marks depth q)
    (markedTowerRefinedOriginalReturnedTaggedGraphListing target root colored none (depth+1)) labels
    (fun data => consume (markedTowerOriginalChildHierarchySignature vertices frame marks depth q data))
    (fun data => consume (markedTowerRefinedOriginalHierarchySignature target root colored none (depth+1) data))
    (fun data => congrArg consume
      ((marked_tower_refined_original_hierarchy_ENTIRE_relabel_signature
        (optionListing cell) (optionListing cell) (LabelIso.identity _) (some entry) (some entry)
        (markedTowerFiniteNativeChildMarks frame marks q.val) pointedMarks none none (depth+1) rfl colors rfl data).trans
        (marked_tower_pointed_hierarchy_ENTIRE_numeric_forward_key cell entry (fun a => marks a.val) (depth+1)
          (point.forward data))))
  have parameters := marked_tower_original_pointed_cell_ENTIRE_numeric_state_parameters cell entry (fun a => marks a.val)
  dsimp only [target,root,colored,proper,plain,properMarks,entry,cell] at relabel parameters
  rw [parameters.1,parameters.2] at relabel
  refine relabel.trans ?_
  rw [markedTowerNumericFixedEntryHierarchyGraphW,weighted_table_coalesce_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u v

theorem marked_tower_refined_children_siblings_ENTIRE_observation_congr
    (depth n : Nat) (first second : Fin n → FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (same : ∀ i consume,weightedTableObservation (first i) consume=weightedTableObservation (second i) consume)
    (acc : MarkedTowerRefinedSourceSignature) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth n first acc) consume=
      weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth n second acc) consume := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [markedTowerRefinedChildrenSiblingFold,markedTowerRefinedChildrenSiblingFold,
      weighted_table_coalesce_observation,weighted_table_coalesce_observation,
      weighted_table_bind_observation,weighted_table_bind_observation,same]
    apply weighted_table_observation_congr
    intro added
    exact ih (fun i => first i.succ) (fun i => second i.succ) (fun i => same i.succ) _

theorem weighted_table_ENTIRE_coalesced_flat_map_observation_congr
    {X : Type u} {K : Type v} [DecidableEq K] (xs : List X)
    (first second : X → FiniteWeightedTable K)
    (same : ∀ x consume,weightedTableObservation (first x) consume=weightedTableObservation (second x) consume)
    (consume : K → Int) :
    weightedTableObservation (weightedTableCoalesce (xs.flatMap first)) consume=
      weightedTableObservation (weightedTableCoalesce (xs.flatMap second)) consume := by
  rw [weighted_table_coalesce_observation,weighted_table_coalesce_observation]
  change (_ : List Int).sum=(_ : List Int).sum
  rw [flat_map_weight_sum_integer,flat_map_weight_sum_integer]
  exact congrArg List.sum (List.map_congr_left (fun x _ => same x consume))

section NumericChildParent
variable {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (ret : Option C) (depth : Nat)

noncomputable def markedTowerNumericHierarchyChildCalls
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
  markedTowerNumericFixedEntryHierarchyGraphW cell.elements.length
    (selectionSize cell.elements (fun a => marks a.val)) (decide (marks (frame.entry q.val))) (depth+1)

noncomputable def markedTowerHierarchyALLChildrenFromW
    (childW : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} →
      FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner)) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let slots := listingLabelIso roster
  markedTowerRefinedChildrenSiblingFold depth roster.elements.length (fun i =>
    let q := slots.backward i
    markedTowerRefinedChildOptionsFromTable
      (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q.val).elements.length depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q.val) (childW q))
    (markedTowerRefinedChildrenZero depth)

include vertices in
theorem marked_tower_hierarchy_ENTIRE_children_W_substitution
    (childW : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} →
      FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (same : ∀ q consume,weightedTableObservation (markedTowerOriginalChildHierarchyW vertices frame marks depth q) consume=
      weightedTableObservation (childW q) consume)
    (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerOriginalHierarchyALLChildrenDictionary vertices frame marks ret outer depth) consume=
      weightedTableObservation (markedTowerHierarchyALLChildrenFromW frame marks ret depth childW outer) consume := by
  unfold markedTowerOriginalHierarchyALLChildrenDictionary markedTowerHierarchyALLChildrenFromW
  dsimp only
  apply marked_tower_refined_children_siblings_ENTIRE_observation_congr
  intro i observe
  rw [marked_tower_refined_child_options_ENTIRE_consumer,marked_tower_refined_child_options_ENTIRE_consumer]
  exact same _ _

/-- The original FULL-key/outer/thin-tag/naming loops, parameterized by whole
child dictionaries. The independent physical source operations are unchanged. -/
noncomputable def markedTowerHierarchyALLNamingsFromW
    (childW : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} →
      FiniteWeightedTable MarkedTowerRefinedSourceSignature) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce ((markedTowerFiniteNativeChildIndexingListing frame).elements.flatMap (fun indexing =>
    weightedTableCoalesce ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.flatMap (fun key =>
      weightedTableCoalesce ((markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key).elements.flatMap
        (fun outer => if ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q then
          weightedTableCoalesce ((markedTowerFiniteRefinedALLThinTagsListing frame marks ret outer.val depth).elements.flatMap
            (fun hard => weightedTablePushforward (markedTowerRefinedChildrenMerge depth
              (markedTowerFiniteRefinedThinParentSignature vertices frame header marks ret outer.val depth hard))
              (markedTowerHierarchyALLChildrenFromW frame marks ret depth childW outer.val)))
        else []))))))

theorem marked_tower_hierarchy_ENTIRE_ALL_namings_W_substitution
    (childW : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} →
      FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (same : ∀ q consume,weightedTableObservation (markedTowerOriginalChildHierarchyW vertices frame marks depth q) consume=
      weightedTableObservation (childW q) consume)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerOriginalHierarchyIndependentALLChildNamingsDictionary vertices frame header marks ret depth) consume=
      weightedTableObservation (markedTowerHierarchyALLNamingsFromW vertices frame header marks ret depth childW) consume := by
  unfold markedTowerOriginalHierarchyIndependentALLChildNamingsDictionary markedTowerHierarchyALLNamingsFromW
  apply weighted_table_ENTIRE_coalesced_flat_map_observation_congr
  intro indexing observe
  unfold markedTowerOriginalHierarchyIndependentALLFULLKeysDictionary
  apply weighted_table_ENTIRE_coalesced_flat_map_observation_congr
  intro key observe
  unfold markedTowerOriginalHierarchyIndependentFULLKeyDictionary
  apply weighted_table_ENTIRE_coalesced_flat_map_observation_congr
  intro outer observe
  unfold markedTowerOriginalHierarchyIndependentParentDictionary
  split
  · apply weighted_table_ENTIRE_coalesced_flat_map_observation_congr
    intro hard observe
    rw [weighted_table_pushforward_observation,weighted_table_pushforward_observation]
    exact marked_tower_hierarchy_ENTIRE_children_W_substitution vertices frame marks ret depth childW same outer.val _
  · rfl

end NumericChildParent

section NumericChildProfileCensus
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)

/-- Each original numeric physical profile uses numeric size/mark/entry child
graph dictionaries, retaining both physical color factors and naming divisions.
These calls still require identification with the production recursive W. -/
noncomputable def markedTowerHierarchyNumericChildProfileObservation
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (consume : MarkedTowerRefinedSourceSignature → Int) : Int :=
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  (((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
    (markedTowerPhysicalLabelPool vertices frame marks false).elements.length : Nat) : Int) *
    weightedTableObservation (markedTowerHierarchyALLNamingsFromW vertices frame header marks (some fresh) depth
      (markedTowerNumericHierarchyChildCalls vertices frame marks depth)) consume) /
    ((markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)

theorem marked_tower_hierarchy_ENTIRE_numeric_child_W_profile_substitution
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    markedTowerOriginalHierarchyIndependentNumericProfileObservation vertices header marks fresh depth profile consume=
      markedTowerHierarchyNumericChildProfileObservation vertices header marks fresh depth profile consume := by
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  have same : ∀ q observe,weightedTableObservation (markedTowerOriginalChildHierarchyW vertices frame marks depth q) observe=
      weightedTableObservation (markedTowerNumericHierarchyChildCalls vertices frame marks depth q) observe := by
    intro q observe
    unfold markedTowerNumericHierarchyChildCalls
    dsimp only
    exact marked_tower_child_hierarchy_ENTIRE_numeric_W_observation vertices frame marks depth q observe
  unfold markedTowerOriginalHierarchyIndependentNumericProfileObservation markedTowerHierarchyNumericChildProfileObservation
  dsimp only
  rw [marked_tower_hierarchy_ENTIRE_ALL_namings_W_substitution vertices frame header marks (some fresh) depth
    (markedTowerNumericHierarchyChildCalls vertices frame marks depth) same]

/-- ALL numeric physical profiles with independent numeric child calls count
EVERY original returned graph/tag, with its actual hierarchy-selected key. -/
theorem marked_tower_hierarchy_ENTIRE_original_graph_numeric_child_W_census
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
      (fun profile => markedTowerHierarchyNumericChildProfileObservation vertices header marks fresh depth profile consume)).sum=
      ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
        (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum := by
  simp only [←marked_tower_hierarchy_ENTIRE_numeric_child_W_profile_substitution]
  exact marked_tower_hierarchy_ENTIRE_original_graph_independent_child_W_census vertices header marks fresh depth consume

theorem marked_tower_hierarchy_ENTIRE_original_graph_numeric_child_W_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
      (fun profile => markedTowerHierarchyNumericChildProfileObservation vertices header marks fresh depth profile
        (fun signature => if signature=wanted then 1 else 0))).sum=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
        (fun data => markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_hierarchy_ENTIRE_original_graph_numeric_child_W_census vertices header marks fresh depth
    (fun signature => if signature=wanted then 1 else 0)).trans (finite_listing_indicator_count_integer _ _)

theorem marked_tower_hierarchy_ENTIRE_mixed_entry_numeric_child_W_census
    (entryMarked : Bool) (proper : header≠fresh) (freshUnmarked : ¬marks fresh)
    (entryColor : entryMarked=decide (marks header))
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((if entryMarked then 1 else (vertices.elements.length-1)-selectionSize vertices.elements marks : Nat) : Int)*
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (fun profile => markedTowerHierarchyNumericChildProfileObservation vertices header marks fresh depth profile consume)).sum=
      ((markedTowerRefinedMixedEntryStockListing vertices header marks fresh depth entryMarked).elements.map
        (fun data => consume (markedTowerHierarchyMixedEntryStockSignature vertices header marks fresh depth entryMarked data))).sum := by
  rw [marked_tower_hierarchy_ENTIRE_original_graph_numeric_child_W_census]
  exact (marked_tower_hierarchy_mixed_entry_ENTIRE_signed_census vertices header marks fresh depth entryMarked
    proper freshUnmarked entryColor consume).symm

theorem marked_tower_hierarchy_ENTIRE_mixed_entry_numeric_child_W_fiber
    (entryMarked : Bool) (proper : header≠fresh) (freshUnmarked : ¬marks fresh)
    (entryColor : entryMarked=decide (marks header)) (wanted : MarkedTowerRefinedSourceSignature) :
    ((if entryMarked then 1 else (vertices.elements.length-1)-selectionSize vertices.elements marks : Nat) : Int)*
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (fun profile => markedTowerHierarchyNumericChildProfileObservation vertices header marks fresh depth profile
          (fun signature => if signature=wanted then 1 else 0))).sum=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedMixedEntryStockListing vertices header marks fresh depth entryMarked)
        (fun data => markedTowerHierarchyMixedEntryStockSignature vertices header marks fresh depth entryMarked data=wanted)⟩ : Int) :=
  (marked_tower_hierarchy_ENTIRE_mixed_entry_numeric_child_W_census vertices header marks fresh depth
    entryMarked proper freshUnmarked entryColor (fun signature => if signature=wanted then 1 else 0)).trans
    (finite_listing_indicator_count_integer _ _)

end NumericChildProfileCensus
end ReducibleFlow.Formal


/-! FR558: entire ordered child DP and actual physical graph/source bridge. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u v

theorem weighted_table_ENTIRE_flat_map_observation
    {X : Type u} {K : Type v} (xs : List X) (table : X → FiniteWeightedTable K)
    (consume : K → Int) :
    weightedTableObservation (xs.flatMap table) consume=
      (xs.map (fun x => weightedTableObservation (table x) consume)).sum :=
  flat_map_weight_sum_integer xs table (fun entry => entry.2*consume entry.1)

/-- The explicit free-pool guard is redundant as a signed observation because
the very same physical-subset binomial vanishes outside the pool. -/
theorem marked_tower_refined_children_row_ENTIRE_unguarded_consumer
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat) (input : Nat × Bool)
    (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow)
    (consume : MarkedTowerRefinedChildrenState → Int) :
    weightedTableObservation (markedTowerRefinedChildrenRowTransition childW depth input state row) consume=
      (markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row : Int)*
        weightedTableObservation (markedTowerRefinedChildrenRowOptions childW depth row input)
          (fun added => consume (markedTowerRefinedChildrenAdvance depth row state added)) := by
  rw [marked_tower_refined_children_row_ENTIRE_consumer]
  split
  · rename_i above
    rw [markedTowerRefinedChildrenLabelFactor,binomial_above _ _ above,
      Nat.zero_mul,Nat.zero_mul,Int.natCast_zero,Int.zero_mul]
  · rfl

/-- The actual remaining-pool coefficient of a complete ordered child row
word, including each marked-entry designation. -/
def markedTowerRefinedOrderedChildLabelProduct :
    List MarkedTowerNumericChildRow → Nat → Nat → Nat
  | [],_,_ => 1
  | row::rows,free,proper =>
    markedTowerRefinedChildrenLabelFactor free proper row *
      markedTowerRefinedOrderedChildLabelProduct rows
        (free-(row.1-row.2.1)) (proper-row.2.1)

/-- Whole-key child convolution at a prescribed row word. Only label factors
are extracted; every graph key, source lift, collision and ordered merge remains. -/
noncomputable def markedTowerRefinedFixedRowChildrenFromW
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat) :
    List MarkedTowerNumericChildRow → List (Nat × Bool) →
      MarkedTowerRefinedSourceSignature → FiniteWeightedTable MarkedTowerRefinedSourceSignature
  | [],_,acc => [(acc,1)]
  | row::rows,inputs,acc => weightedTableCoalesce (weightedTableBind
      (markedTowerRefinedChildrenRowOptions childW depth row (inputs.headD (0,false)))
      (fun added => markedTowerRefinedFixedRowChildrenFromW childW depth rows inputs.tail
        (markedTowerRefinedChildrenMerge depth acc added)))

/-- Exact row grouping of the literal ordered states/nxt derivations. Terminal
size AND mark exhaustion is imposed by the genuine production row iterator. -/
theorem marked_tower_refined_children_derivations_ENTIRE_ordered_rows
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat) (inputs : List (Nat × Bool))
    (size proper free : Nat) (acc : MarkedTowerRefinedSourceSignature)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildrenDerivations childW depth inputs
      (size,proper,free,acc))
      (fun state => if state.1=0 ∧ state.2.1=0 then consume state.2.2.2 else 0)=
      ((markedTowerNumericWChildRowIteration inputs.length size proper).map (fun rows =>
        (markedTowerRefinedOrderedChildLabelProduct rows free proper : Int)*
          weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW childW depth rows inputs acc) consume)).sum := by
  induction inputs generalizing size proper free acc with
  | nil =>
    simp only [List.length_nil,markedTowerRefinedChildrenDerivations,markedTowerNumericWChildRowIteration]
    by_cases empty : size=0 ∧ proper=0
    · rw [ite_eq_left empty]
      simp only [weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        markedTowerRefinedOrderedChildLabelProduct,markedTowerRefinedFixedRowChildrenFromW,
        Int.natCast_one,Int.one_mul,Int.add_zero,ite_eq_left empty]
    · rw [ite_eq_right empty]
      simp only [weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Int.one_mul,Int.add_zero,ite_eq_right empty]
  | cons input inputs ih =>
    simp only [List.length_cons,markedTowerRefinedChildrenDerivations,
      markedTowerNumericWChildRowIteration]
    rw [weighted_table_bind_observation]
    unfold markedTowerRefinedChildrenTransition
    rw [weighted_table_ENTIRE_flat_map_observation,flat_map_weight_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro childSize _
    rw [weighted_table_ENTIRE_flat_map_observation,flat_map_weight_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro childMarks _
    rw [weighted_table_ENTIRE_flat_map_observation,flat_map_weight_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro childEntry _
    rw [marked_tower_refined_children_row_ENTIRE_unguarded_consumer,List.map_map]
    have branches : ∀ added : MarkedTowerRefinedSourceSignature,
        weightedTableObservation (markedTowerRefinedChildrenDerivations childW depth inputs
          (markedTowerRefinedChildrenAdvance depth (childSize,childMarks,childEntry)
            (size,proper,free,acc) added))
          (fun state => if state.1=0 ∧ state.2.1=0 then consume state.2.2.2 else 0)=
        ((markedTowerNumericWChildRowIteration inputs.length (size-childSize) (proper-childMarks)).map
          (fun rows => (markedTowerRefinedOrderedChildLabelProduct rows
              (free-(childSize-childMarks)) (proper-childMarks) : Int)*
            weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW childW depth rows inputs
              (markedTowerRefinedChildrenMerge depth acc added)) consume)).sum := by
      intro added
      exact ih (size-childSize) (proper-childMarks) (free-(childSize-childMarks)) _
    rw [weighted_table_observation_congr _ _ _ branches,
      marked_tower_child_W_ENTIRE_observation_sum,←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    simp only [Function.comp_def,markedTowerRefinedOrderedChildLabelProduct,
      markedTowerRefinedFixedRowChildrenFromW,List.headD_cons,List.tail_cons,
      weighted_table_coalesce_observation,weighted_table_bind_observation,Int.natCast_mul]
    rw [Int.mul_assoc]
    congr 1
    simp only [weightedTableObservation,←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry _
    apply congrArg List.sum
    apply List.map_congr_left
    intro source _
    ac_rfl

/-- The literal dictionary loop at ALL orders is the whole ordered-row sum,
with the actual successive label pools and every full output key retained. -/
theorem marked_tower_refined_children_DP_ENTIRE_ordered_row_census
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat) (inputs : List (Nat × Bool))
    (size proper free : Nat) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildrenDictionary childW depth inputs size proper free) consume=
      ((markedTowerNumericWChildRowIteration inputs.length size proper).map (fun rows =>
        (markedTowerRefinedOrderedChildLabelProduct rows free proper : Int)*
          weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW childW depth rows inputs
            (markedTowerRefinedChildrenZero depth)) consume)).sum := by
  rw [marked_tower_refined_children_ENTIRE_ordered_derivations,
    marked_tower_refined_children_derivations_ENTIRE_ordered_rows]

theorem marked_tower_refined_children_ENTIRE_ordered_label_multinomials
    (rows : List MarkedTowerNumericChildRow) (free proper : Nat) :
    markedTowerRefinedOrderedChildLabelProduct rows free proper=
      numericSequentialMultinomial free (rows.map (fun row => row.1-row.2.1))*
        numericSequentialMultinomial proper (rows.map (fun row => row.2.1))*
        (rows.map (fun row => if row.2.2 then row.2.1 else 1)).prod := by
  induction rows generalizing free proper with
  | nil => simp only [markedTowerRefinedOrderedChildLabelProduct,List.map_nil,List.prod_nil,
      numericSequentialMultinomial,Nat.mul_one]
  | cons row rows ih =>
    simp only [markedTowerRefinedOrderedChildLabelProduct,markedTowerRefinedChildrenLabelFactor,
      List.map_cons,List.prod_cons,numericSequentialMultinomial,ih]
    ac_rfl

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

/-- The literal production W convention designates an unmarked entry in its
free population. The dictionary here is still a whole graph census, not W. -/
noncomputable def markedTowerNumericMixedEntryHierarchyGraphW
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  if bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size then
    weightedTableScale ((if entryMarked then 1 else size-marks : Nat) : Int)
      (markedTowerNumericFixedEntryHierarchyGraphW size marks entryMarked depth)
  else []

abbrev MarkedTowerNumericHierarchyGraphData (row : MarkedTowerNumericChildRow) (depth : Nat) :=
  MarkedTowerRefinedOriginalReturnedTaggedGraphs
    (optionListing (markedTowerNumericReturnedCellListing (row.2.1-bitValue row.2.2)
      (row.1-row.2.1-bitValue (!row.2.2))))
    (some (markedTowerNumericReturnedCellEntry (row.2.1-bitValue row.2.2)
      (row.1-row.2.1-bitValue (!row.2.2))))
    (markedTowerNumericReturnedCellMarks (row.2.1-bitValue row.2.2)
      (row.1-row.2.1-bitValue (!row.2.2))) none depth

noncomputable def markedTowerNumericHierarchyGraphDataListing
    (row : MarkedTowerNumericChildRow) (depth : Nat) :
    FiniteListing (MarkedTowerNumericHierarchyGraphData row depth) :=
  markedTowerRefinedOriginalReturnedTaggedGraphListing _ _ _ _ _

noncomputable def markedTowerNumericHierarchyGraphDataSignature
    (row : MarkedTowerNumericChildRow) (depth : Nat)
    (data : MarkedTowerNumericHierarchyGraphData row depth) : MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedOriginalHierarchySignature _ _ _ _ _ data

theorem marked_tower_numeric_hierarchy_ENTIRE_fixed_entry_graph_W_observation
    (row : MarkedTowerNumericChildRow) (depth : Nat)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerNumericFixedEntryHierarchyGraphW row.1 row.2.1 row.2.2 depth) consume=
      ((markedTowerNumericHierarchyGraphDataListing row depth).elements.map
        (fun data => consume (markedTowerNumericHierarchyGraphDataSignature row depth data))).sum := by
  rw [markedTowerNumericFixedEntryHierarchyGraphW,weighted_table_coalesce_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]
  rfl

/-- At every actual child row the invalid unmarked-entry case has zero
entry choices. This retains the production W guard without adding a grammar. -/
theorem marked_tower_numeric_hierarchy_ENTIRE_mixed_entry_graph_W_observation
    (row : MarkedTowerNumericChildRow) (depth : Nat)
    (positive : 0<row.2.1) (bounded : row.2.1≤row.1)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW row.1 row.2.1 row.2.2 depth) consume=
      ((if row.2.2 then 1 else row.1-row.2.1 : Nat) : Int)*
        weightedTableObservation (markedTowerNumericFixedEntryHierarchyGraphW row.1 row.2.1 row.2.2 depth) consume := by
  unfold markedTowerNumericMixedEntryHierarchyGraphW
  split
  · exact weighted_table_scale_observation _ _ _
  · rename_i invalid
    have zero : (if row.2.2 then 1 else row.1-row.2.1 : Nat)=0 := by
      cases em : row.2.2 <;> simp [em,bitValue] at invalid ⊢ <;> omega
    rw [zero,Int.natCast_zero,Int.zero_mul]
    rfl

theorem marked_tower_refined_children_fixed_rows_ENTIRE_indexed
    (childW : MarkedTowerRefinedWDictionaryTable) (depth n : Nat)
    (rows : Fin n → MarkedTowerNumericChildRow) (inputs : Fin n → Nat × Bool)
    (acc : MarkedTowerRefinedSourceSignature) :
    markedTowerRefinedFixedRowChildrenFromW childW depth ((finListing n).elements.map rows)
      ((finListing n).elements.map inputs) acc=
      markedTowerRefinedChildrenSiblingFold depth n
        (fun i => markedTowerRefinedChildrenRowOptions childW depth (rows i) (inputs i)) acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    change markedTowerRefinedFixedRowChildrenFromW childW depth ((List.finRange (n+1)).map rows)
      ((List.finRange (n+1)).map inputs) acc=_
    rw [List.finRange_succ]
    simp only [List.map_cons,List.map_map,Function.comp_def,markedTowerRefinedFixedRowChildrenFromW,
      List.headD_cons,List.tail_cons,markedTowerRefinedChildrenSiblingFold]
    congr 2
    funext added
    exact ih (fun i => rows i.succ) (fun i => inputs i.succ) _

theorem marked_tower_refined_children_siblings_ENTIRE_scale_consumer
    (depth n : Nat) (options : Fin n → FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (acc : MarkedTowerRefinedSourceSignature) (factor : Int)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth n options acc)
      (fun signature => factor*consume signature)=
      factor*weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth n options acc) consume := by
  simp only [weightedTableObservation,←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  ac_rfl

theorem marked_tower_refined_children_siblings_ENTIRE_slot_scales
    (depth n : Nat) (options : Fin n → FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (factors : Fin n → Int) (acc : MarkedTowerRefinedSourceSignature)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth n
      (fun i => weightedTableScale (factors i) (options i)) acc) consume=
      (((finListing n).elements.map factors).prod)*
        weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth n options acc) consume := by
  induction n generalizing acc with
  | zero =>
    simp only [markedTowerRefinedChildrenSiblingFold,weightedTableObservation,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Int.one_mul,Int.add_zero,finListing,List.finRange_zero,List.prod_nil]
  | succ n ih =>
    rw [markedTowerRefinedChildrenSiblingFold,weighted_table_coalesce_observation,
      weighted_table_bind_observation,weighted_table_scale_observation]
    have tail : ∀ added,weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth n
        (fun i => weightedTableScale (factors i.succ) (options i.succ))
        (markedTowerRefinedChildrenMerge depth acc added)) consume=
        (((finListing n).elements.map (fun i => factors i.succ)).prod)*
          weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth n
            (fun i => options i.succ) (markedTowerRefinedChildrenMerge depth acc added)) consume := by
      intro added
      exact ih (fun i => options i.succ) (fun i => factors i.succ) _
    rw [weighted_table_observation_congr _ _ _ tail]
    change _=(((List.finRange (n+1)).map factors).prod)*_
    rw [List.finRange_succ,List.map_cons,List.prod_cons,List.map_map,
      markedTowerRefinedChildrenSiblingFold,weighted_table_coalesce_observation,weighted_table_bind_observation]
    rw [Int.mul_assoc]
    congr 1
    simp only [weightedTableObservation,←sum_map_mul_left_integer,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry _
    ac_rfl

/-- Every actual ordered child row contracts the ENTIRE independent returned
graph/tag stocks, at the actual next depth. The entry-choice factor is retained
even for an impossible unmarked-entry row, which then contributes zero. -/
theorem marked_tower_refined_children_ENTIRE_numeric_graph_rows
    (depth n : Nat) (rows : Fin n → MarkedTowerNumericChildRow) (inputs : Fin n → Nat × Bool)
    (positive : ∀ i,0<(rows i).2.1) (bounded : ∀ i,(rows i).2.1≤(rows i).1)
    (acc : MarkedTowerRefinedSourceSignature) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW
      markedTowerNumericMixedEntryHierarchyGraphW depth ((finListing n).elements.map rows)
      ((finListing n).elements.map inputs) acc) consume=
      (((finListing n).elements.map (fun i =>
        ((if (rows i).2.2 then 1 else (rows i).1-(rows i).2.1 : Nat) : Int))).prod)*
      ((generalPiListing (finListing n) (fun i => markedTowerNumericHierarchyGraphDataListing (rows i) (depth+1))).elements.map
        (fun graphs => weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth n
          (fun i => markedTowerRefinedChildOptionAt (inputs i).1 depth (inputs i).2
            (markedTowerNumericHierarchyGraphDataSignature (rows i) (depth+1) (graphs i))) acc) consume)).sum := by
  rw [marked_tower_refined_children_fixed_rows_ENTIRE_indexed]
  let stocks := fun i => markedTowerNumericHierarchyGraphDataListing (rows i) (depth+1)
  let branch := fun i (data : MarkedTowerNumericHierarchyGraphData (rows i) (depth+1)) =>
    weightedTableScale ((if (rows i).2.2 then 1 else (rows i).1-(rows i).2.1 : Nat) : Int)
      (markedTowerRefinedChildOptionAt (inputs i).1 depth (inputs i).2
        (markedTowerNumericHierarchyGraphDataSignature (rows i) (depth+1) data))
  have exactSlot : ∀ i observe,
      weightedTableObservation (markedTowerRefinedChildrenRowOptions
        markedTowerNumericMixedEntryHierarchyGraphW depth (rows i) (inputs i)) observe=
      ((stocks i).elements.map (fun data => weightedTableObservation (branch i data) observe)).sum := by
    intro i observe
    rw [markedTowerRefinedChildrenRowOptions,marked_tower_refined_child_options_ENTIRE_consumer,
      marked_tower_numeric_hierarchy_ENTIRE_mixed_entry_graph_W_observation (rows i) (depth+1) (positive i) (bounded i),
      marked_tower_numeric_hierarchy_ENTIRE_fixed_entry_graph_W_observation,←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro data _
    exact (weighted_table_scale_observation _ _ _).symm
  rw [marked_tower_refined_children_siblings_ENTIRE_varying_populations depth n
    (fun i => MarkedTowerNumericHierarchyGraphData (rows i) (depth+1)) stocks branch _ exactSlot acc consume,
    ←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graphs _
  exact marked_tower_refined_children_siblings_ENTIRE_slot_scales depth n _ _ acc consume

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem marked_tower_refined_children_ENTIRE_row_word_reconstruction
    (rows : List MarkedTowerNumericChildRow) :
    (finListing rows.length).elements.map (fun i => rows.get i)=rows := by
  apply List.ext_getElem
  · simp only [List.length_map,fin_listing_length]
  · intro i first second
    simp only [finListing,List.getElem_map,List.getElem_finRange,List.get_eq_getElem,Fin.val_cast]

theorem marked_tower_refined_children_ENTIRE_input_word_reconstruction
    (inputs : List (Nat × Bool)) (n : Nat) (arity : inputs.length=n) :
    (finListing n).elements.map (fun i => inputs.getD i.val (0,false))=inputs := by
  apply List.ext_getElem
  · simp only [List.length_map,fin_listing_length,arity]
  · intro i first second
    simp only [finListing,List.getElem_map,List.getElem_finRange,Fin.val_cast,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem second,Option.getD_some]

/-- Whole returned graphs/tags are chosen independently in each actual row
slot, then their genuine child_options lifts are merged in production order. -/
noncomputable def markedTowerRefinedOrderedGraphChildrenSourceObservation
    (depth : Nat) (rows : List MarkedTowerNumericChildRow) (inputs : List (Nat × Bool))
    (acc : MarkedTowerRefinedSourceSignature) (consume : MarkedTowerRefinedSourceSignature → Int) : Int :=
  ((generalPiListing (finListing rows.length)
      (fun i => markedTowerNumericHierarchyGraphDataListing (rows.get i) (depth+1))).elements.map
    (fun graphs => weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth rows.length
      (fun i => markedTowerRefinedChildOptionAt (inputs.getD i.val (0,false)).1 depth
        (inputs.getD i.val (0,false)).2
        (markedTowerNumericHierarchyGraphDataSignature (rows.get i) (depth+1) (graphs i))) acc) consume)).sum

theorem marked_tower_refined_children_fixed_rows_ENTIRE_graph_source_census
    (depth : Nat) (rows : List MarkedTowerNumericChildRow) (inputs : List (Nat × Bool))
    (arity : inputs.length=rows.length)
    (positive : ∀ row∈rows,0<row.2.1) (bounded : ∀ row∈rows,row.2.1≤row.1)
    (acc : MarkedTowerRefinedSourceSignature) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW
      markedTowerNumericMixedEntryHierarchyGraphW depth rows inputs acc) consume=
      ((rows.map (fun row => ((if row.2.2 then 1 else row.1-row.2.1 : Nat) : Int))).prod)*
        markedTowerRefinedOrderedGraphChildrenSourceObservation depth rows inputs acc consume := by
  let rowAt := fun i : Fin rows.length => rows.get i
  let inputAt := fun i : Fin rows.length => inputs.getD i.val (0,false)
  have member : ∀ i : Fin rows.length,rowAt i∈rows := fun i => List.get_mem rows i
  have evaluated := marked_tower_refined_children_ENTIRE_numeric_graph_rows depth rows.length rowAt inputAt
    (fun i => positive _ (member i)) (fun i => bounded _ (member i)) acc consume
  have rowMap : (finListing rows.length).elements.map rowAt=rows :=
    marked_tower_refined_children_ENTIRE_row_word_reconstruction rows
  have inputMap : (finListing rows.length).elements.map inputAt=inputs :=
    marked_tower_refined_children_ENTIRE_input_word_reconstruction inputs rows.length arity
  rw [rowMap,inputMap] at evaluated
  refine evaluated.trans ?_
  change _=_*markedTowerRefinedOrderedGraphChildrenSourceObservation depth rows inputs acc consume
  congr 1
  change ((finListing rows.length).elements.map
    ((fun row : MarkedTowerNumericChildRow => ((if row.2.2 then 1 else row.1-row.2.1 : Nat) : Int)) ∘ rowAt)).prod=_
  rw [←List.map_map,rowMap]

/-- Both physical color pools and ALL actual entry designations in the
ordered child stock, including its unmarked entries. -/
def markedTowerRefinedOrderedGraphChildrenLabelFactor
    (rows : List MarkedTowerNumericChildRow) (free proper : Nat) : Nat :=
  numericSequentialMultinomial free (rows.map (fun row => row.1-row.2.1))*
    numericSequentialMultinomial proper (rows.map (fun row => row.2.1))*
    (rows.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod

theorem marked_tower_refined_children_ENTIRE_all_entry_label_product
    (rows : List MarkedTowerNumericChildRow) (free proper : Nat) :
    (markedTowerRefinedOrderedChildLabelProduct rows free proper : Int)*
      ((rows.map (fun row => ((if row.2.2 then 1 else row.1-row.2.1 : Nat) : Int))).prod)=
      (markedTowerRefinedOrderedGraphChildrenLabelFactor rows free proper : Int) := by
  induction rows generalizing free proper with
  | nil => simp only [markedTowerRefinedOrderedChildLabelProduct,markedTowerRefinedOrderedGraphChildrenLabelFactor,
      numericSequentialMultinomial,List.map_nil,List.prod_nil,Nat.mul_one,Int.natCast_one,Int.mul_one]
  | cons row rows ih =>
    rw [markedTowerRefinedOrderedChildLabelProduct,List.map_cons,List.prod_cons,Int.natCast_mul]
    calc
      _= (Binomial free (row.1-row.2.1) : Int)*(Binomial proper row.2.1 : Int)*
          ((if row.2.2 then row.2.1 else row.1-row.2.1 : Nat) : Int)*
          ((markedTowerRefinedOrderedChildLabelProduct rows
              (free-(row.1-row.2.1)) (proper-row.2.1) : Int)*
            (rows.map (fun row => ((if row.2.2 then 1 else row.1-row.2.1 : Nat) : Int))).prod) := by
        unfold markedTowerRefinedChildrenLabelFactor
        simp only [Int.natCast_mul]
        cases em : row.2.2 <;> simp [em] <;> ac_rfl
      _= _ := by
        rw [ih]
        simp only [markedTowerRefinedOrderedGraphChildrenLabelFactor,List.map_cons,List.prod_cons,
          numericSequentialMultinomial,Int.natCast_mul]
        ac_rfl

/-- The genuine ordered children DP, with the production mixed-entry W
convention, is the ENTIRE independent original graph/tag/source sum over every
visited numeric row word. No recursive W correctness or native grammar premise
is assumed. Every signed consumer, absent key and terminal pool check is kept. -/
theorem marked_tower_refined_children_DP_ENTIRE_original_graph_source_census
    (depth : Nat) (inputs : List (Nat × Bool)) (size proper free : Nat)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildrenDictionary
      markedTowerNumericMixedEntryHierarchyGraphW depth inputs size proper free) consume=
      ((markedTowerNumericWChildRowIteration inputs.length size proper).map (fun rows =>
        (markedTowerRefinedOrderedGraphChildrenLabelFactor rows free proper : Int)*
          markedTowerRefinedOrderedGraphChildrenSourceObservation depth rows inputs
            (markedTowerRefinedChildrenZero depth) consume)).sum := by
  rw [marked_tower_refined_children_DP_ENTIRE_ordered_row_census]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows member
  have valid := (marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership inputs.length size proper rows).mp member
  rw [marked_tower_refined_children_fixed_rows_ENTIRE_graph_source_census depth rows inputs valid.1.symm
    (fun row included => (valid.2.2.2 row included).2.1)
    (fun row included => (valid.2.2.2 row included).2.2),
    ←Int.mul_assoc,marked_tower_refined_children_ENTIRE_all_entry_label_product]

theorem marked_tower_refined_children_DP_ENTIRE_original_graph_source_fiber
    (depth : Nat) (inputs : List (Nat × Bool)) (size proper free : Nat)
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup (markedTowerRefinedChildrenDictionary
      markedTowerNumericMixedEntryHierarchyGraphW depth inputs size proper free) wanted=
      ((markedTowerNumericWChildRowIteration inputs.length size proper).map (fun rows =>
        (markedTowerRefinedOrderedGraphChildrenLabelFactor rows free proper : Int)*
          markedTowerRefinedOrderedGraphChildrenSourceObservation depth rows inputs
            (markedTowerRefinedChildrenZero depth) (fun signature => if signature=wanted then 1 else 0))).sum :=
  marked_tower_refined_children_DP_ENTIRE_original_graph_source_census depth inputs size proper free _

/-- Only strictly smaller recursive dictionaries can be read at a fixed row
word. This is whole-key observation equality, not finite-prefix agreement. -/
theorem marked_tower_refined_children_fixed_rows_ENTIRE_smaller_W_congr
    (first second : MarkedTowerRefinedWDictionaryTable) (parent depth : Nat)
    (agree : ∀ child,child<parent → ∀ marks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (first child marks em childDepth) observe=
        weightedTableObservation (second child marks em childDepth) observe)
    (rows : List MarkedTowerNumericChildRow) (small : ∀ row∈rows,row.1<parent)
    (inputs : List (Nat × Bool)) (acc : MarkedTowerRefinedSourceSignature)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW first depth rows inputs acc) consume=
      weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW second depth rows inputs acc) consume := by
  induction rows generalizing inputs acc with
  | nil => rfl
  | cons row rows ih =>
    rw [markedTowerRefinedFixedRowChildrenFromW,markedTowerRefinedFixedRowChildrenFromW,
      weighted_table_coalesce_observation,weighted_table_coalesce_observation,
      weighted_table_bind_observation,weighted_table_bind_observation]
    have tail : ∀ added,weightedTableObservation
        (markedTowerRefinedFixedRowChildrenFromW first depth rows inputs.tail
          (markedTowerRefinedChildrenMerge depth acc added)) consume=
        weightedTableObservation
          (markedTowerRefinedFixedRowChildrenFromW second depth rows inputs.tail
            (markedTowerRefinedChildrenMerge depth acc added)) consume := by
      intro added
      exact ih (fun other member => small other (List.mem_cons_of_mem _ member)) _ _
    rw [weighted_table_observation_congr _ _ _ tail,
      markedTowerRefinedChildrenRowOptions,markedTowerRefinedChildrenRowOptions,
      marked_tower_refined_child_options_ENTIRE_consumer,marked_tower_refined_child_options_ENTIRE_consumer,
      agree row.1 (small row List.mem_cons_self) row.2.1 row.2.2 (depth+1) (by omega)]

/-- The complete states/nxt loop admits induction on the actual parent
physical size: EVERY W query in EVERY row is strictly smaller. -/
theorem marked_tower_refined_children_DP_ENTIRE_smaller_W_congr
    (first second : MarkedTowerRefinedWDictionaryTable) (parent depth : Nat)
    (agree : ∀ child,child<parent → ∀ marks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (first child marks em childDepth) observe=
        weightedTableObservation (second child marks em childDepth) observe)
    (inputs : List (Nat × Bool)) (size proper free : Nat) (smaller : size<parent)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildrenDictionary first depth inputs size proper free) consume=
      weightedTableObservation (markedTowerRefinedChildrenDictionary second depth inputs size proper free) consume := by
  rw [marked_tower_refined_children_DP_ENTIRE_ordered_row_census,
    marked_tower_refined_children_DP_ENTIRE_ordered_row_census]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows member
  congr 1
  apply marked_tower_refined_children_fixed_rows_ENTIRE_smaller_W_congr first second parent depth agree rows
  intro row included
  have bound : ∀ (xs : List MarkedTowerNumericChildRow) (r : MarkedTowerNumericChildRow),
      r∈xs → r.1≤(xs.map (fun x => x.1)).sum := by
    intro xs
    induction xs with
    | nil => intro r member; cases member
    | cons x xs ih =>
      intro r member
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp member with same|member
      · subst r; omega
      · have tail := ih r member; omega
  have total := ((marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership inputs.length size proper rows).mp member).2.1
  have bounded := bound rows row included
  omega

/-- Once genuine smaller W calls have been identified, the actual entire
children loop inherits the original graph/source census, without any assumption
on a parent's own W value. -/
theorem marked_tower_refined_children_DP_ENTIRE_smaller_recursive_original_graph_census
    (childW : MarkedTowerRefinedWDictionaryTable) (parent depth : Nat)
    (agree : ∀ child,child<parent → ∀ marks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child marks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child marks em childDepth) observe)
    (inputs : List (Nat × Bool)) (size proper free : Nat) (smaller : size<parent)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildrenDictionary childW depth inputs size proper free) consume=
      ((markedTowerNumericWChildRowIteration inputs.length size proper).map (fun rows =>
        (markedTowerRefinedOrderedGraphChildrenLabelFactor rows free proper : Int)*
          markedTowerRefinedOrderedGraphChildrenSourceObservation depth rows inputs
            (markedTowerRefinedChildrenZero depth) consume)).sum := by
  rw [marked_tower_refined_children_DP_ENTIRE_smaller_W_congr childW
    markedTowerNumericMixedEntryHierarchyGraphW parent depth agree inputs size proper free smaller]
  exact marked_tower_refined_children_DP_ENTIRE_original_graph_source_census depth inputs size proper free consume

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

section ActualPhysicalGraphChildren
variable {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner)) (depth : Nat)

noncomputable def markedTowerHierarchyActualOrderedChildRow
    (i : Fin (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.length) :
    MarkedTowerNumericChildRow :=
  let q := (listingLabelIso (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame))).backward i
  let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
  (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q.val)))

noncomputable def markedTowerHierarchyActualOrderedChildInput
    (i : Fin (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.length) : Nat × Bool :=
  let q := (listingLabelIso (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame))).backward i
  ((markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q.val).elements.length,
    levelActualReturnShot outer.val (ret.map frame.owner) q.val)

variable (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q)

theorem marked_tower_hierarchy_ENTIRE_actual_numeric_child_option_bridge
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (markedCell : ∃ a,marks a ∧ frame.owner a=q.val) (input : Nat × Bool)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
    let row : MarkedTowerNumericChildRow :=
      (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q.val)))
    weightedTableObservation (markedTowerRefinedChildrenRowOptions
      markedTowerNumericMixedEntryHierarchyGraphW depth row input) consume=
      ((if row.2.2 then 1 else row.1-row.2.1 : Nat) : Int)*
        weightedTableObservation (markedTowerRefinedChildOptionsFromTable input.1 depth input.2
          (markedTowerOriginalChildHierarchyW vertices frame marks depth q)) consume := by
  dsimp only
  let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
  let row : MarkedTowerNumericChildRow :=
    (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q.val)))
  have positive : 0<row.2.1 := by
    apply (selection_size_positive_iff_exists cell (fun a => marks a.val)).mpr
    obtain ⟨a,marked,owned⟩ := markedCell
    exact ⟨⟨a,owned⟩,marked⟩
  have bounded : row.2.1≤row.1 := selection_size_bound cell.elements (fun a => marks a.val)
  rw [markedTowerRefinedChildrenRowOptions,marked_tower_refined_child_options_ENTIRE_consumer,
    marked_tower_numeric_hierarchy_ENTIRE_mixed_entry_graph_W_observation _ _ positive bounded,
    marked_tower_refined_child_options_ENTIRE_consumer,
    marked_tower_child_hierarchy_ENTIRE_numeric_W_observation vertices frame marks depth q]

include populated in

/-- The actual physical roster, return flags and non-return degrees select
the SAME complete graph/source child convolution inside the numeric row loop.
Only literal independent unmarked-entry choices supply the displayed factor. -/
theorem marked_tower_hierarchy_ENTIRE_actual_numeric_child_row_W_bridge
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
    let row := markedTowerHierarchyActualOrderedChildRow vertices frame marks
    let input := markedTowerHierarchyActualOrderedChildInput frame marks ret outer
    weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW
      markedTowerNumericMixedEntryHierarchyGraphW depth ((finListing roster.elements.length).elements.map row)
      ((finListing roster.elements.length).elements.map input) (markedTowerRefinedChildrenZero depth)) consume=
      (((finListing roster.elements.length).elements.map
        (fun i => ((if (row i).2.2 then 1 else (row i).1-(row i).2.1 : Nat) : Int))).prod)*
        weightedTableObservation
          (markedTowerOriginalHierarchyALLChildrenDictionary vertices frame marks ret outer depth) consume := by
  dsimp only
  rw [marked_tower_refined_children_fixed_rows_ENTIRE_indexed]
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let slots := listingLabelIso roster
  let row := markedTowerHierarchyActualOrderedChildRow vertices frame marks
  let input := markedTowerHierarchyActualOrderedChildInput frame marks ret outer
  let physical := fun i : Fin roster.elements.length =>
    let q := slots.backward i
    markedTowerRefinedChildOptionsFromTable (input i).1 depth (input i).2
      (markedTowerOriginalChildHierarchyW vertices frame marks depth q)
  let factor := fun i : Fin roster.elements.length =>
    ((if (row i).2.2 then 1 else (row i).1-(row i).2.1 : Nat) : Int)
  have same : ∀ i observe,
      weightedTableObservation (markedTowerRefinedChildrenRowOptions
        markedTowerNumericMixedEntryHierarchyGraphW depth (row i) (input i)) observe=
      weightedTableObservation (weightedTableScale (factor i) (physical i)) observe := by
    intro i observe
    let q := slots.backward i
    rw [weighted_table_scale_observation]
    exact marked_tower_hierarchy_ENTIRE_actual_numeric_child_option_bridge vertices frame marks depth q
      (populated q.val q.property) (input i) observe
  refine (marked_tower_refined_children_siblings_ENTIRE_observation_congr depth roster.elements.length _
    (fun i => weightedTableScale (factor i) (physical i)) same (markedTowerRefinedChildrenZero depth) consume).trans ?_
  exact marked_tower_refined_children_siblings_ENTIRE_slot_scales depth roster.elements.length physical factor
    (markedTowerRefinedChildrenZero depth) consume

include populated in
/-- The numeric child row used by the literal loop counts the ENTIRE actual
compatible recursive child/source stock. Its native/graph maps retain every
child graph, full next-depth key and physical source column. -/
theorem marked_tower_hierarchy_ENTIRE_actual_numeric_child_row_original_source_population
    (fuel : Nat)
    (bounds : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
    let row := markedTowerHierarchyActualOrderedChildRow vertices frame marks
    let input := markedTowerHierarchyActualOrderedChildInput frame marks ret outer
    weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW
      markedTowerNumericMixedEntryHierarchyGraphW depth ((finListing roster.elements.length).elements.map row)
      ((finListing roster.elements.length).elements.map input) (markedTowerRefinedChildrenZero depth)) consume=
      (((finListing roster.elements.length).elements.map
        (fun i => ((if (row i).2.2 then 1 else (row i).1-(row i).2.1 : Nat) : Int))).prod)*
      ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
        weightedTableObservation (markedTowerFiniteHierarchyALLRoutedChildrenDictionary
          fuel vertices frame marks ret outer children.val depth) consume)).sum := by
  dsimp only
  rw [marked_tower_hierarchy_ENTIRE_actual_numeric_child_row_W_bridge vertices frame marks ret outer depth populated,
    marked_tower_hierarchy_ENTIRE_ALL_child_W_actual_source_population
      vertices frame marks ret outer depth fuel populated bounds]

end ActualPhysicalGraphChildren
end ReducibleFlow.Formal


/-! Original M own-tag and ordered-child production numerator census. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

/-- The two physical shooter colors remain independent populations. -/
noncomputable def markedTowerRefinedOwnShooterTagLabels
    {X : Type u} (hard shoot : X → Prop) (depth : Nat) :
    LabelIso ({a : X // shoot a} → Fin depth)
      (({a : X // hard a ∧ shoot a} → Fin depth) ×
       ({a : X // ¬hard a ∧ shoot a} → Fin depth)) where
  forward tag := (fun a => tag ⟨a.val,a.property.2⟩,fun a => tag ⟨a.val,a.property.2⟩)
  backward tags a := if color : hard a.val then tags.1 ⟨a.val,color,a.property⟩
    else tags.2 ⟨a.val,color,a.property⟩
  left_inverse := by intro tag; funext a; split <;> rfl
  right_inverse := by
    intro tags
    apply Prod.ext <;> funext a
    · exact dite_eq_left a.property.1
    · exact dite_eq_right a.property.1

/-- The own-level key is read from physical labels and actual shooter tags;
the histogram and open bins have exactly those same coordinates. -/
theorem marked_tower_refined_own_tags_ENTIRE_physical_coordinates
    {X : Type u} (vertices : FiniteListing X) (hard shoot : X → Prop)
    (degree : X → Nat) (depth : Nat) (tag : {a : X // shoot a} → Fin depth) :
    let colors := (markedTowerRefinedOwnShooterTagLabels hard shoot depth).forward tag
    markedTowerRefinedPhysicalParentSignature vertices hard
      (markedTowerHierarchyShooterRoute shoot tag) degree=
      (selfcorePhysicalHistogram (subtypeListing vertices (fun a => hard a ∧ shoot a)) depth colors.1,
       markedTowerRefinedPhysicalOpenBins (subtypeListing vertices (fun a => ¬hard a ∧ shoot a))
         (fun a => degree a.val) depth colors.2,
       markedTowerRefinedPhysicalPriorSettledWord hard shoot vertices degree) := by
  dsimp only
  let labels (color : X → Prop) (i : Fin depth) :
      LabelIso {a : X // color a ∧ markedTowerHierarchyShooterRoute shoot tag a=some i}
        {a : {a : X // color a ∧ shoot a} // tag ⟨a.val,a.property.2⟩=i} := {
    forward := fun a =>
      let hit := (marked_tower_hierarchy_shooter_route_ENTIRE_some shoot tag a.val i).mp a.property.2
      ⟨⟨a.val,a.property.1,hit.choose⟩,hit.choose_spec⟩
    backward := fun a => ⟨a.val.val,a.val.property.1,
      (marked_tower_hierarchy_shooter_route_ENTIRE_some shoot tag a.val.val i).mpr
        ⟨a.val.property.2,a.property⟩⟩
    left_inverse := by intro a; rfl
    right_inverse := by intro a; rfl }
  apply Prod.ext
  · apply List.map_congr_left
    intro i _
    exact bijection_listing_length _ _ (labels hard i).forward (labels hard i).backward
      (labels hard i).left_inverse (labels hard i).right_inverse
  · apply Prod.ext
    · apply List.map_congr_left
      intro i _
      apply sorted_mass_permutation_equal
      have same := (label_iso_listing_permutation
        (subtypeListing vertices (fun a => ¬hard a ∧ markedTowerHierarchyShooterRoute shoot tag a=some i))
        (subtypeListing (subtypeListing vertices (fun a => ¬hard a ∧ shoot a))
          (fun a => tag ⟨a.val,a.property.2⟩=i)) (labels (fun a => ¬hard a) i)).map
            (fun a => degree a.val.val)
      simpa only [labels,markedTowerRefinedOwnShooterTagLabels,List.map_map,Function.comp_def] using same
    · unfold markedTowerRefinedPhysicalPriorSettledWord
      change sortedMassList _=sortedMassList _
      have same : (fun a => ¬hard a ∧ markedTowerHierarchyShooterRoute shoot tag a=none)=
          (fun a => ¬hard a ∧ ¬shoot a) := by
        funext a
        exact propext (and_congr_right (fun _ => marked_tower_hierarchy_shooter_route_ENTIRE_none shoot tag a))
      rw [same]

/-- The literal hard histogram and open-splits loops count ALL physical
own-level tags jointly, under any complete signed output observation. -/
theorem marked_tower_refined_own_tags_ENTIRE_histogram_open_splits
    {X : Type u} (vertices : FiniteListing X) (hard shoot : X → Prop)
    (degree : X → Nat) (depth : Nat) (positive : 0<depth)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((generalPiListing (subtypeListing vertices shoot) (fun _ => finListing depth)).elements.map
      (fun tag => consume (markedTowerRefinedPhysicalParentSignature vertices hard
        (markedTowerHierarchyShooterRoute shoot tag) degree))).sum=
      ((standaloneValidHeaderSelfcoreHists
        (subtypeListing vertices (fun a => hard a ∧ shoot a)).elements.length depth).map
        (fun histogram => (standaloneValidHeaderSelfcoreHistWeight
          (subtypeListing vertices (fun a => hard a ∧ shoot a)).elements.length histogram : Int)*
          markedTowerRefinedOpenSplitObservation
            (markedTowerRefinedOpenSplits
              ((subtypeListing vertices (fun a => ¬hard a ∧ shoot a)).elements.map (fun a => degree a.val)) depth)
            (fun bins => consume (histogram,bins,
              markedTowerRefinedPhysicalPriorSettledWord hard shoot vertices degree)))).sum := by
  let hardRows := subtypeListing vertices (fun a => hard a ∧ shoot a)
  let openRows := subtypeListing vertices (fun a => ¬hard a ∧ shoot a)
  have split := weighted_sum_relabel_integer
    (generalPiListing (subtypeListing vertices shoot) (fun _ => finListing depth))
    (productListing (generalPiListing hardRows (fun _ => finListing depth))
      (generalPiListing openRows (fun _ => finListing depth)))
    (markedTowerRefinedOwnShooterTagLabels hard shoot depth)
    (fun tag => consume (markedTowerRefinedPhysicalParentSignature vertices hard
      (markedTowerHierarchyShooterRoute shoot tag) degree))
    (fun tags => consume (selfcorePhysicalHistogram hardRows depth tags.1,
      markedTowerRefinedPhysicalOpenBins openRows (fun a => degree a.val) depth tags.2,
      markedTowerRefinedPhysicalPriorSettledWord hard shoot vertices degree))
    (fun tag => congrArg consume
      (marked_tower_refined_own_tags_ENTIRE_physical_coordinates vertices hard shoot degree depth tag))
  refine split.trans ?_
  rw [weighted_product_sum_integer]
  have openSum : ∀ histogram,
      ((generalPiListing openRows (fun _ => finListing depth)).elements.map (fun tag => consume
        (histogram,markedTowerRefinedPhysicalOpenBins openRows (fun a => degree a.val) depth tag,
         markedTowerRefinedPhysicalPriorSettledWord hard shoot vertices degree))).sum=
      markedTowerRefinedOpenSplitObservation
        (markedTowerRefinedOpenSplits (openRows.elements.map (fun a => degree a.val)) depth)
        (fun bins => consume (histogram,bins,markedTowerRefinedPhysicalPriorSettledWord hard shoot vertices degree)) := by
    intro histogram
    exact (marked_tower_refined_open_splits_ENTIRE_physical_consumer openRows
      (fun a => degree a.val) depth
      (fun bins => consume (histogram,bins,markedTowerRefinedPhysicalPriorSettledWord hard shoot vertices degree))).symm
  simp only [openSum]
  exact marked_tower_refined_histogram_ENTIRE_physical_consumer hardRows depth positive
    (fun histogram => markedTowerRefinedOpenSplitObservation
      (markedTowerRefinedOpenSplits (openRows.elements.map (fun a => degree a.val)) depth)
      (fun bins => consume (histogram,bins,markedTowerRefinedPhysicalPriorSettledWord hard shoot vertices degree)))

/-- The own M population excludes the distinct return and ALL child slots. -/
def MarkedTowerOriginalRefinedOwnPosition {V : Type u} (r : V) (children : V → Prop) :=
  {a : V // some r≠some a ∧ ¬children a}

noncomputable def markedTowerOriginalRefinedOwnPositions {V : Type u}
    (vertices : FiniteListing V) (r : V) (children : V → Prop) :
    FiniteListing (MarkedTowerOriginalRefinedOwnPosition r children) :=
  subtypeListing vertices _

/-- The physical hard population is exactly the literal M hard count,
including its actual root shot and excluding every child and return. -/
theorem marked_tower_original_refined_M_ENTIRE_own_hard_count
    {V : Type u} {h r : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) (some r)) :
    (subtypeListing (markedTowerOriginalRefinedOwnPositions vertices r children)
      (fun a => (marks a.val ∨ a.val=h) ∧ levelActualReturnShot graph.val (some r) a.val=true)).elements.length=
      (markedTowerOriginalRefinedMOrbitKey vertices marks children graph).1 := by
  let shot := fun a => levelActualReturnShot graph.val (some r) a=true
  have returnPins := colors.properReturn r rfl
  have rootChild : ¬children h := fun hit => colors.childNonroot h hit rfl
  have contained : ∀ a,(marks a ∨ a=h) ∧ shot a → some r≠some a ∧ ¬children a := by
    intro a hit
    rcases hit.1 with mark|root
    · exact ⟨fun same => returnPins.2.1 ((Option.some.inj same) ▸ mark),colors.disjoint a mark⟩
    · subst a
      exact ⟨fun same => returnPins.1 (Option.some.inj same),rootChild⟩
  rw [selection_size_listing]
  change selectionSize (subtypeListing vertices _).elements (subsetRestriction _ (fun a => (marks a ∨ a=h) ∧ shot a))=_
  rw [contained_selection_size vertices contained]
  have split : ∀ xs : List V,
      selectionSize xs (fun a => (marks a ∨ a=h) ∧ shot a)=
        selectionSize xs (fun a => marks a ∧ a≠h ∧ shot a)+
        selectionSize xs (fun a => a=h ∧ shot a) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases root : a=h
      · subst a
        have absent : ¬marks h := fun hit => colors.markNonroot h hit rfl
        by_cases hit : shot h <;>
          simp [selectionSize,absent,hit] at ih ⊢ <;> omega
      · by_cases marked : marks a <;> by_cases hit : shot a <;>
          simp [selectionSize,marked,root,hit] at ih ⊢ <;> omega
  rw [split,selection_size_at_point]
  unfold markedTowerOriginalRefinedMOrbitKey markedTowerFlatRefinedHardShooters
  congr 1
  cases flag : levelActualReturnShot graph.val (some r) h <;> simp [shot,flag,bitValue]


/-- Both free return colors retain their ENTIRE physical degree word.
The positions are the actual nonreturn/nonchild vertices, not supplied keys. -/
theorem marked_tower_original_refined_M_ENTIRE_own_free_word
    {V : Type u} {h r : V} (vertices : FiniteListing V) (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) (some r)) (shot : Bool) :
    (markedTowerRefinedOwnDegreeWord (markedTowerOriginalRefinedMOrbitKey vertices marks children graph).2.2 shot).Perm
      ((subtypeListing (markedTowerOriginalRefinedOwnPositions vertices r children)
        (fun a => ¬(marks a.val ∨ a.val=h) ∧ levelActualReturnShot graph.val (some r) a.val=shot)).elements.map
          (fun a => levelActualNonReturnDegree vertices graph.val (some r) a.val.val)) := by
  let pool := markedTowerOriginalRefinedOwnPositions vertices r children
  let free := fun a : V => some r≠some a ∧ a≠h ∧ ¬(marks a ∨ children a) ∧
    levelActualReturnShot graph.val (some r) a=shot
  let labels : LabelIso {a : MarkedTowerOriginalRefinedOwnPosition r children // ¬(marks a.val ∨ a.val=h) ∧
      levelActualReturnShot graph.val (some r) a.val=shot} {a : V // free a} := {
    forward := fun a => ⟨a.val.val,a.val.property.1,
      fun root => a.property.1 (Or.inr root),
      fun hit => hit.elim (fun mark => a.property.1 (Or.inl mark)) a.val.property.2,a.property.2⟩
    backward := fun a => ⟨⟨a.val,a.property.1,fun child => a.property.2.2.1 (Or.inr child)⟩,
      fun hit => hit.elim (fun mark => a.property.2.2.1 (Or.inl mark)) a.property.2.1,a.property.2.2.2⟩
    left_inverse := by intro a; rfl
    right_inverse := by intro a; rfl }
  have physical := (label_iso_listing_permutation
    (subtypeListing pool (fun a => ¬(marks a.val ∨ a.val=h) ∧ levelActualReturnShot graph.val (some r) a.val=shot))
    (subtypeListing vertices free) labels).map (fun a => levelActualNonReturnDegree vertices graph.val (some r) a.val)
  have raw : (markedTowerRefinedOwnDegreeWord (markedTowerOriginalRefinedMOrbitKey vertices marks children graph).2.2 shot).Perm
      ((subtypeListing vertices free).elements.map (fun a => levelActualNonReturnDegree vertices graph.val (some r) a.val)) := by
    apply List.perm_iff_count.mpr
    intro degree
    rw [marked_tower_refined_own_degree_word_ENTIRE_histogram]
    change (markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) (some r)).count (degree,shot)=_
    rw [marked_tower_flat_refined_free_word_ENTIRE_count]
    have counted : ((subtypeListing vertices free).elements.map
        (fun a => levelActualNonReturnDegree vertices graph.val (some r) a.val)).count degree=
        selectionSize (subtypeListing vertices free).elements
          (fun a => levelActualNonReturnDegree vertices graph.val (some r) a.val=degree) := by
      rw [list_count_map_nat_indicator,sum_map_indicator_filter]
      simp only [Nat.mul_one,selectionSize]
      apply congrArg List.length
      apply List.filter_congr
      intro a _
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
    rw [counted]
    have contained : ∀ a,free a ∧ levelActualNonReturnDegree vertices graph.val (some r) a=degree → free a := fun _ hit => hit.1
    have restricted := contained_selection_size vertices contained
    have mask : subsetRestriction free (fun a => free a ∧ levelActualNonReturnDegree vertices graph.val (some r) a=degree)=
        (fun a => levelActualNonReturnDegree vertices graph.val (some r) a.val=degree) := by
      funext a
      apply propext
      exact ⟨fun hit => hit.2,fun hit => ⟨a.property,hit⟩⟩
    rw [mask] at restricted
    rw [restricted]
    apply congrArg (selectionSize vertices.elements)
    funext a
    apply propext
    simp only [free,Prod.mk.injEq]
    constructor
    · rintro ⟨nr,nh,unmarked,d,flag⟩
      exact ⟨⟨nr,nh,unmarked,flag⟩,d⟩
    · rintro ⟨⟨nr,nh,unmarked,flag⟩,d⟩
      exact ⟨nr,nh,unmarked,d,flag⟩
  exact raw.trans (by simpa only [labels,List.map_map,Function.comp_def] using physical.symm)

/-- Every actual own shooter receives an independent ancestor coordinate. -/
def MarkedTowerOriginalRefinedOwnTags {V : Type u} {h r : V}
    (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) (some r)) (depth : Nat) :=
  {a : MarkedTowerOriginalRefinedOwnPosition r children //
    levelActualReturnShot graph.val (some r) a.val=true} → Fin depth

noncomputable def markedTowerOriginalRefinedOwnTagListing {V : Type u} {h r : V}
    (vertices : FiniteListing V) (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) (some r)) (depth : Nat) :
    FiniteListing (MarkedTowerOriginalRefinedOwnTags marks children graph depth) :=
  generalPiListing (subtypeListing (markedTowerOriginalRefinedOwnPositions vertices r children)
    (fun a => levelActualReturnShot graph.val (some r) a.val=true)) (fun _ => finListing depth)

noncomputable def markedTowerOriginalRefinedOwnSignature {V : Type u} {h r : V}
    (vertices : FiniteListing V) (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) (some r)) (depth : Nat)
    (tag : MarkedTowerOriginalRefinedOwnTags marks children graph depth) : MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedPhysicalParentSignature (markedTowerOriginalRefinedOwnPositions vertices r children)
    (fun a => marks a.val ∨ a.val=h)
    (markedTowerHierarchyShooterRoute (fun a => levelActualReturnShot graph.val (some r) a.val=true) tag)
    (fun a => levelActualNonReturnDegree vertices graph.val (some r) a.val)

/-- Literal production hard-histogram and open_splits dictionary before the
parent merges any returned child. Equal complete keys remain meaningful. -/
noncomputable def markedTowerRefinedOwnSignatureDictionary
    (depth : Nat) (key : MarkedTowerRefinedMOrbitKey) : FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableBind ((standaloneValidHeaderSelfcoreHists key.1 depth).map
    (fun histogram => (histogram,(standaloneValidHeaderSelfcoreHistWeight key.1 histogram : Int))))
    (fun histogram => (markedTowerRefinedOpenSplits (markedTowerRefinedOwnOpen key.2.2) depth).map
      (fun row => ((histogram,row.1,markedTowerRefinedOwnSettled key.2.2),(row.2 : Int))))

theorem marked_tower_refined_own_signature_dictionary_ENTIRE_loops
    (depth : Nat) (key : MarkedTowerRefinedMOrbitKey) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedOwnSignatureDictionary depth key) consume=
      ((standaloneValidHeaderSelfcoreHists key.1 depth).map
        (fun histogram => (standaloneValidHeaderSelfcoreHistWeight key.1 histogram : Int)*
          markedTowerRefinedOpenSplitObservation (markedTowerRefinedOpenSplits (markedTowerRefinedOwnOpen key.2.2) depth)
            (fun bins => consume (histogram,bins,markedTowerRefinedOwnSettled key.2.2)))).sum := by
  rw [markedTowerRefinedOwnSignatureDictionary,weighted_table_bind_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,markedTowerRefinedOpenSplitObservation]

/-- The production own dictionary is the ENTIRE original M shooter-tag
population, retaining actual physical root/marked/free coordinates jointly. -/
theorem marked_tower_original_refined_M_ENTIRE_own_signature_dictionary
    {V : Type u} {h r : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) (some r))
    (depth : Nat) (positive : 0<depth) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedOwnSignatureDictionary depth
      (markedTowerOriginalRefinedMOrbitKey vertices marks children graph)) consume=
      ((markedTowerOriginalRefinedOwnTagListing vertices marks children graph depth).elements.map
        (fun tag => consume (markedTowerOriginalRefinedOwnSignature vertices marks children graph depth tag))).sum := by
  let pool := markedTowerOriginalRefinedOwnPositions vertices r children
  let hard := fun a : MarkedTowerOriginalRefinedOwnPosition r children => marks a.val ∨ a.val=h
  let shoot := fun a : MarkedTowerOriginalRefinedOwnPosition r children => levelActualReturnShot graph.val (some r) a.val=true
  let degree := fun a : MarkedTowerOriginalRefinedOwnPosition r children => levelActualNonReturnDegree vertices graph.val (some r) a.val
  have settled : markedTowerRefinedPhysicalPriorSettledWord hard shoot pool degree=
      markedTowerRefinedOwnSettled (markedTowerOriginalRefinedMOrbitKey vertices marks children graph).2.2 := by
    have mask : (fun a => ¬hard a ∧ ¬shoot a)=
        (fun a => ¬hard a ∧ levelActualReturnShot graph.val (some r) a.val=false) := by
      funext a
      apply propext
      simp only [shoot,Bool.not_eq_true]
    unfold markedTowerRefinedPhysicalPriorSettledWord
    rw [mask]
    exact (sorted_mass_permutation_equal
      (marked_tower_original_refined_M_ENTIRE_own_free_word vertices marks children graph false)).symm
  have counted := marked_tower_refined_own_tags_ENTIRE_histogram_open_splits pool hard shoot degree depth positive consume
  rw [marked_tower_original_refined_M_ENTIRE_own_hard_count vertices colors graph,
    ←marked_tower_refined_open_splits_ENTIRE_permutation
      (marked_tower_original_refined_M_ENTIRE_own_free_word vertices marks children graph true),settled] at counted
  exact (marked_tower_refined_own_signature_dictionary_ENTIRE_loops depth _ consume).trans counted.symm

/-- Fixed outer-loop production numerator: cached M, hard tags, open bins,
and the entire ordered child DP. J! division has not been performed here. -/
noncomputable def markedTowerRefinedMChildrenNumerator
    (childW : MarkedTowerRefinedWDictionaryTable) (m J sig depth size proper free : Nat)
    (cache : MarkedTowerRefinedOrbitCache) : FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce (weightedTableBind (markedTowerRefinedMOrbitCached m J sig cache).1
    (fun key => weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth key)
      (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
        (markedTowerRefinedChildrenDictionary childW depth key.2.1 size proper free))))

/-- The fixed outer-loop numerator is the ALL original-level/physical-tag
sum of the genuine child DP, preserving every complete output and collision. -/
theorem marked_tower_refined_M_children_numerator_ENTIRE_physical_tags
    {V : Type u} {h r : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat) (positive : 0<depth)
    (size proper free : Nat) (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedMChildrenNumerator childW (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) depth size proper free cache) consume=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) (some r)).elements.map
        (fun graph => ((markedTowerOriginalRefinedOwnTagListing vertices marks children graph depth).elements.map
          (fun tag => weightedTableObservation (markedTowerRefinedChildrenDictionary childW depth
            (markedTowerFlatRefinedChildWord vertices graph.val h children (some r)) size proper free)
            (fun added => consume (markedTowerRefinedChildrenMerge depth
              (markedTowerOriginalRefinedOwnSignature vertices marks children graph depth tag) added)))).sum)).sum := by
  rw [markedTowerRefinedMChildrenNumerator,weighted_table_coalesce_observation,weighted_table_bind_observation]
  refine (marked_tower_refined_M_orbit_cached_ENTIRE_physical_consumer vertices colors cache valid
    (fun key => weightedTableObservation (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth key)
      (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
        (markedTowerRefinedChildrenDictionary childW depth key.2.1 size proper free))) consume)).1.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  rw [weighted_table_bind_observation]
  simp only [weighted_table_pushforward_observation]
  exact marked_tower_original_refined_M_ENTIRE_own_signature_dictionary vertices colors graph depth positive
    (fun own => weightedTableObservation (markedTowerRefinedChildrenDictionary childW depth
      (markedTowerFlatRefinedChildWord vertices graph.val h children (some r)) size proper free)
      (fun added => consume (markedTowerRefinedChildrenMerge depth own added)))

/-- The actual fixed-outer-loop production numerator has the ENTIRE
original M graph/physical own-tag/independent child graph/source census.
Both child color multinomials and all marked/unmarked entries are retained. -/
theorem marked_tower_refined_M_children_numerator_ENTIRE_original_graph_source_census
    {V : Type u} {h r : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (depth : Nat) (positive : 0<depth) (size proper free : Nat)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedMChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
      (vertices.elements.length-1) (selectionSize vertices.elements children)
      (selectionSize vertices.elements marks) depth size proper free cache) consume=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) (some r)).elements.map
        (fun graph => ((markedTowerOriginalRefinedOwnTagListing vertices marks children graph depth).elements.map
          (fun tag => ((markedTowerNumericWChildRowIteration
            (markedTowerFlatRefinedChildWord vertices graph.val h children (some r)).length size proper).map
            (fun rows => (markedTowerRefinedOrderedGraphChildrenLabelFactor rows free proper : Int)*
              markedTowerRefinedOrderedGraphChildrenSourceObservation depth rows
                (markedTowerFlatRefinedChildWord vertices graph.val h children (some r))
                (markedTowerRefinedChildrenZero depth)
                (fun added => consume (markedTowerRefinedChildrenMerge depth
                  (markedTowerOriginalRefinedOwnSignature vertices marks children graph depth tag) added)))).sum)).sum)).sum := by
  rw [marked_tower_refined_M_children_numerator_ENTIRE_physical_tags vertices colors
    markedTowerNumericMixedEntryHierarchyGraphW depth positive size proper free cache valid]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  apply congrArg List.sum
  apply List.map_congr_left
  intro tag _
  exact marked_tower_refined_children_DP_ENTIRE_original_graph_source_census depth
    (markedTowerFlatRefinedChildWord vertices graph.val h children (some r)) size proper free
    (fun added => consume (markedTowerRefinedChildrenMerge depth
      (markedTowerOriginalRefinedOwnSignature vertices marks children graph depth tag) added))

/-- Every temporary complete key, including an absent key, has that same
original graph/source census BEFORE division or any outer-loop summation. -/
theorem marked_tower_refined_M_children_numerator_ENTIRE_original_graph_source_key
    {V : Type u} {h r : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (depth : Nat) (positive : 0<depth) (size proper free : Nat)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup (markedTowerRefinedMChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
      (vertices.elements.length-1) (selectionSize vertices.elements children)
      (selectionSize vertices.elements marks) depth size proper free cache) wanted=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) (some r)).elements.map
        (fun graph => ((markedTowerOriginalRefinedOwnTagListing vertices marks children graph depth).elements.map
          (fun tag => ((markedTowerNumericWChildRowIteration
            (markedTowerFlatRefinedChildWord vertices graph.val h children (some r)).length size proper).map
            (fun rows => (markedTowerRefinedOrderedGraphChildrenLabelFactor rows free proper : Int)*
              markedTowerRefinedOrderedGraphChildrenSourceObservation depth rows
                (markedTowerFlatRefinedChildWord vertices graph.val h children (some r))
                (markedTowerRefinedChildrenZero depth)
                (fun added => if markedTowerRefinedChildrenMerge depth
                  (markedTowerOriginalRefinedOwnSignature vertices marks children graph depth tag) added=wanted then 1 else 0))).sum)).sum)).sum :=
  marked_tower_refined_M_children_numerator_ENTIRE_original_graph_source_census
    vertices colors depth positive size proper free cache valid _

/-- The whole parent M/own/children numerator reads only strictly smaller
W calls. It is therefore available for physical-size induction, without assuming
correctness of the parent's recursive W value. -/
theorem marked_tower_refined_M_children_numerator_ENTIRE_smaller_W_congr
    (first second : MarkedTowerRefinedWDictionaryTable) (parent : Nat)
    (agree : ∀ child,child<parent → ∀ marks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (first child marks em childDepth) observe=
        weightedTableObservation (second child marks em childDepth) observe)
    (m J sig depth size proper free : Nat) (smaller : size<parent)
    (cache : MarkedTowerRefinedOrbitCache) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedMChildrenNumerator first m J sig depth size proper free cache) consume=
      weightedTableObservation (markedTowerRefinedMChildrenNumerator second m J sig depth size proper free cache) consume := by
  rw [markedTowerRefinedMChildrenNumerator,markedTowerRefinedMChildrenNumerator,
    weighted_table_coalesce_observation,weighted_table_coalesce_observation,
    weighted_table_bind_observation,weighted_table_bind_observation]
  apply weighted_table_observation_congr
  intro key
  rw [weighted_table_bind_observation,weighted_table_bind_observation]
  apply weighted_table_observation_congr
  intro own
  rw [weighted_table_pushforward_observation,weighted_table_pushforward_observation]
  exact marked_tower_refined_children_DP_ENTIRE_smaller_W_congr first second parent depth agree
    key.2.1 size proper free smaller (fun added => consume (markedTowerRefinedChildrenMerge depth own added))

end ReducibleFlow.Formal


/-! Actual M owner/entry, own tags and whole parent graph/source census. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

section ActualMOwnPhysicalFrame
variable {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (fresh : C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks ((some fresh).map frame.owner))

theorem marked_tower_actual_M_ENTIRE_fat_child_coordinate (q : frame.quotient) :
    MarkedTowerPhysicalCellFat frame q ↔ markedTowerPhysicalChildSlots frame q := by
  constructor
  · intro fat
    refine ⟨?_,fat⟩
    intro same
    obtain ⟨a,b,ha,hb,ne⟩ := fat
    exact ne ((frame.singletonRoot a (ha.trans same)).trans
      (frame.singletonRoot b (hb.trans same)).symm)
  · exact fun child => child.2

noncomputable def markedTowerActualMOwnPhysicalLabels :
    LabelIso (MarkedTowerRefinedThinOrdinaryPool frame (some fresh))
      (MarkedTowerOriginalRefinedOwnPosition (frame.owner fresh) (markedTowerPhysicalChildSlots frame)) where
  forward a := ⟨frame.owner a.val,by
    constructor
    · intro same
      have owned := Option.some.inj same
      have point := marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame
        (frame.owner a.val) a.property.1 ⟨a.val,rfl⟩
      have freshPoint := marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame
        (frame.owner a.val) a.property.1 ⟨fresh,owned⟩
      exact a.property.2 (congrArg some (freshPoint.symm.trans point))
    · exact fun child => a.property.1 child.2⟩
  backward q := ⟨frame.entry q.val,by
    constructor
    · rw [frame.entryIn]
      exact fun fat => q.property.2 ((marked_tower_actual_M_ENTIRE_fat_child_coordinate frame q.val).mp fat)
    · intro same
      apply q.property.1
      exact congrArg (fun a => some (frame.owner a)) (Option.some.inj same) |>.trans (congrArg some (frame.entryIn q.val))⟩
  left_inverse := by
    intro a
    exact Subtype.ext (marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame
      (frame.owner a.val) a.property.1 ⟨a.val,rfl⟩)
  right_inverse := by intro q; exact Subtype.ext (frame.entryIn q.val)

noncomputable def markedTowerActualMOwnShooterLabels :
    LabelIso {a : MarkedTowerOriginalRefinedOwnPosition (frame.owner fresh) (markedTowerPhysicalChildSlots frame) //
      levelActualReturnShot outer.val (some (frame.owner fresh)) a.val=true}
      (MarkedTowerFiniteHardShooters frame marks (some fresh) outer) where
  forward a := ⟨a.val.val,
    fun fat => a.val.property.2 ((marked_tower_actual_M_ENTIRE_fat_child_coordinate frame a.val.val).mp fat),
    a.property⟩
  backward q := ⟨⟨q.val,by
    constructor
    · intro same
      have point := Option.some.inj same
      have loop : outer.val q.val q.val := by
        have shot := q.property.2
        simp only [levelActualReturnShot,Option.map_some,decide_eq_true_eq] at shot
        obtain ⟨r,hr,edge⟩ := shot
        have target : frame.owner fresh=r := Option.some.inj hr
        exact (congrArg (fun b : frame.quotient => outer.val q.val b)
          (target.symm.trans point)).mp edge
      exact outer.property.loopless q.val loop
    · exact fun child => q.property.1 child.2⟩,q.property.2⟩
  left_inverse := by intro a; rfl
  right_inverse := by intro q; rfl

noncomputable def markedTowerActualMOwnTagLabels (depth : Nat) :
    LabelIso (MarkedTowerOriginalRefinedOwnTags (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) outer depth)
      (MarkedTowerFiniteHardParentTags frame marks (some fresh) outer depth) where
  forward tag q := tag ((markedTowerActualMOwnShooterLabels frame marks fresh outer).backward q)
  backward tag a := tag ((markedTowerActualMOwnShooterLabels frame marks fresh outer).forward a)
  left_inverse := by intro tag; funext a; rfl
  right_inverse := by intro tag; funext q; rfl

theorem marked_tower_actual_M_ENTIRE_own_hard_color
    (a : MarkedTowerRefinedThinOrdinaryPool frame (some fresh)) :
    (markedTowerPhysicalSingletonSlots frame marks (frame.owner a.val) ∨ frame.owner a.val=frame.root) ↔
      marks a.val ∨ a.val=frame.entry frame.root := by
  have point := marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame
    (frame.owner a.val) a.property.1 ⟨a.val,rfl⟩
  constructor
  · rintro (single | root)
    · obtain ⟨b,marked,owned⟩ := single.2.1
      have same := marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame
        (frame.owner a.val) a.property.1 ⟨b,owned⟩
      exact Or.inl ((same.symm.trans point) ▸ marked)
    · exact Or.inr (point.symm.trans (congrArg frame.entry root))
  · rintro (marked | root)
    · by_cases same : frame.owner a.val=frame.root
      · exact Or.inr same
      · exact Or.inl ⟨same,⟨a.val,marked,rfl⟩,a.property.1⟩
    · exact Or.inr ((congrArg frame.owner root).trans (frame.entryIn frame.root))

/-- BOTH independent owner/entry maps retain the full own key at the actual
physical frame, including all hard bins, open degree words and settled degrees. -/
theorem marked_tower_actual_M_ENTIRE_own_physical_signature
    (vertices : FiniteListing C) (depth : Nat)
    (tag : MarkedTowerOriginalRefinedOwnTags (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) outer depth) :
    markedTowerOriginalRefinedOwnSignature frame.vertices (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) outer depth tag=
    markedTowerFiniteRefinedThinParentSignature vertices frame (frame.entry frame.root) marks
      (some fresh) outer depth ((markedTowerActualMOwnTagLabels frame marks fresh outer depth).forward tag) := by
  symm
  apply marked_tower_refined_physical_parent_ENTIRE_transport depth _ _
    (markedTowerActualMOwnPhysicalLabels frame fresh)
  · exact marked_tower_actual_M_ENTIRE_own_hard_color frame marks fresh
  · intro a
    dsimp only [markedTowerHierarchyShooterRoute,markedTowerActualMOwnPhysicalLabels]
    simp only [Option.map_some]
    by_cases shot : levelActualReturnShot outer.val (some (frame.owner fresh)) (frame.owner a.val)=true
    · rw [dite_eq_left shot,dite_eq_left shot]
      rfl
    · rw [dite_eq_right shot,dite_eq_right shot]
  · intro a; rfl

include outer in
theorem marked_tower_actual_M_ENTIRE_native_slot_colors :
    LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh)) := by
  refine ⟨fun q hit => hit.1,fun q hit => hit.1,?_,?_⟩
  · intro q single child
    exact single.2.2 child.2
  · intro r returned
    have proper := outer.property.properReturn r returned
    exact ⟨Ne.symm proper.1,fun hit => proper.2 (Or.inl hit),fun hit => proper.2 (Or.inr hit)⟩

/-- The literal hard-histogram/open_splits own dictionary counts ALL actual
physical thin tags, through the independently supplied owner and entry maps. -/
theorem marked_tower_actual_M_ENTIRE_own_dictionary_physical_tags
    (vertices : FiniteListing C) (depth : Nat) (positive : 0<depth)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedOwnSignatureDictionary depth
      (markedTowerOriginalRefinedMOrbitKey frame.vertices
        (markedTowerPhysicalSingletonSlots frame marks) (markedTowerPhysicalChildSlots frame) outer)) consume=
    ((markedTowerFiniteRefinedALLThinTagsListing frame marks (some fresh) outer depth).elements.map
      (fun hard => consume (markedTowerFiniteRefinedThinParentSignature vertices frame
        (frame.entry frame.root) marks (some fresh) outer depth hard))).sum := by
  rw [marked_tower_original_refined_M_ENTIRE_own_signature_dictionary frame.vertices
    (marked_tower_actual_M_ENTIRE_native_slot_colors frame marks fresh outer) outer depth positive]
  exact weighted_sum_relabel_integer _ _ (markedTowerActualMOwnTagLabels frame marks fresh outer depth)
    _ _ (fun tag => congrArg consume
      (marked_tower_actual_M_ENTIRE_own_physical_signature frame marks fresh outer vertices depth tag))

include marks fresh outer in
/-- Both the physical header and actual fresh return lie outside every fat
cell. Thus each child W query has strictly smaller ordinary physical size. -/
theorem marked_tower_actual_M_ENTIRE_child_physical_size_smaller
    (vertices : FiniteListing C) (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    (subtypeListing vertices (fun a => frame.owner a=q)).elements.length<vertices.elements.length-1 := by
  let actual := markedTowerPhysicalNativeContentsFrame frame marks (some (frame.owner fresh)) outer
  have seeds : (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q))=
      (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) := by
    funext q
    exact propext (marked_tower_physical_ALL_native_slot_union frame marks q).symm
  have native : LevelMarkedFlatSpec outer.val frame.root
      (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q))
      (some (frame.owner fresh)) := by
    rw [seeds]
    exact outer.property
  have smaller := marked_tower_physical_native_ENTIRE_returned_child_size_decrease vertices actual marks
    (some fresh) native q fat
  change 2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q))).elements.length<
    2*vertices.elements.length+0 at smaller
  rw [option_listing_size] at smaller
  omega

end ActualMOwnPhysicalFrame

section ActualMParentGraphSourceCensus
variable {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (fresh : C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks ((some fresh).map frame.owner)) (depth : Nat)

/-- The actual physical child roster has exactly the ENTIRE literal M
schedule, retaining every repeated nonreturn degree and return color. -/
theorem marked_tower_actual_M_ENTIRE_child_schedule
    : (((finListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.length).elements.map
        (markedTowerHierarchyActualOrderedChildInput frame marks (some fresh) outer))).Perm
      (markedTowerFlatRefinedChildWord frame.vertices outer.val frame.root
        (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) := by
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let slots := listingLabelIso roster
  let pair := fun q : frame.quotient =>
    (levelActualNonReturnDegree frame.vertices outer.val (some (frame.owner fresh)) q,
      levelActualReturnShot outer.val (some (frame.owner fresh)) q)
  have coordinate (i : Fin roster.elements.length) :
      markedTowerHierarchyActualOrderedChildInput frame marks (some fresh) outer i=pair (slots.backward i).val := by
    apply Prod.ext
    · change (markedTowerFiniteReturnedNonReturnTargetsListing frame marks (some fresh) outer (slots.backward i).val).elements.length=_
      rw [markedTowerFiniteReturnedNonReturnTargetsListing,selection_size_listing]
      rfl
    · rfl
  have positions := (label_iso_listing_permutation (finListing roster.elements.length) roster slots.symm).map
    (fun q => pair q.val)
  have reindexed : ((finListing roster.elements.length).elements.map
      (markedTowerHierarchyActualOrderedChildInput frame marks (some fresh) outer)).Perm
      (roster.elements.map (fun q => pair q.val)) := by
    simpa only [List.map_map,Function.comp_def,LabelIso.symm,←coordinate] using positions
  have thinWord : roster.elements.map (fun q => pair q.val)=
      ((frame.vertices.elements.filter (fun q => decide (MarkedTowerPhysicalCellFat frame q))).map pair) := by
    change ((uniqueList (subtypeVertices (MarkedTowerPhysicalCellFat frame) frame.vertices.elements)).map
      (fun q => pair q.val))=_
    rw [uniqueList_eq_of_nodup (subtypeVertices_nodup _ frame.vertices.nodup)]
    have values := congrArg (fun qs : List frame.quotient => qs.map pair)
      (subtypeVertices_values (MarkedTowerPhysicalCellFat frame) frame.vertices.elements)
    simpa only [List.map_map,Function.comp_def] using values
  have filters : frame.vertices.elements.filter (fun q => decide (MarkedTowerPhysicalCellFat frame q))=
      frame.vertices.elements.filter (fun q => decide (markedTowerPhysicalChildSlots frame q ∧ q≠frame.root)) := by
    apply List.filter_congr
    intro q _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro fat
      have child := (marked_tower_actual_M_ENTIRE_fat_child_coordinate frame q).mp fat
      exact ⟨child,child.1⟩
    · exact fun hit => hit.1.2
  rw [thinWord,filters] at reindexed
  exact reindexed.trans (List.mergeSort_perm _ _).symm

/-- The actual physical frame fixes the child row word and its actual native
return/degree schedule. The parent still uses the literal production own loop. -/
noncomputable def markedTowerActualMFixedPhysicalParentDictionary
    (childW : MarkedTowerRefinedWDictionaryTable) : FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  weightedTableCoalesce (weightedTableBind
    (markedTowerRefinedOwnSignatureDictionary depth
      (markedTowerOriginalRefinedMOrbitKey frame.vertices
        (markedTowerPhysicalSingletonSlots frame marks) (markedTowerPhysicalChildSlots frame) outer))
    (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
      (markedTowerRefinedFixedRowChildrenFromW childW depth
        ((finListing roster.elements.length).elements.map (markedTowerHierarchyActualOrderedChildRow vertices frame marks))
        ((finListing roster.elements.length).elements.map (markedTowerHierarchyActualOrderedChildInput frame marks (some fresh) outer))
        (markedTowerRefinedChildrenZero depth))))

noncomputable def markedTowerActualMPhysicalChildEntryFactor : Int :=
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let row := markedTowerHierarchyActualOrderedChildRow vertices frame marks
  ((finListing roster.elements.length).elements.map
    (fun i => ((if (row i).2.2 then 1 else (row i).1-(row i).2.1 : Nat) : Int))).prod

/-- The joined own-tag and actual ordered-child loops count the ENTIRE
independent physical parent dictionary, retaining its actual outer graph,
owner/entry allocation and unmarked child entry factors. -/
theorem marked_tower_actual_M_ENTIRE_fixed_physical_parent_W
    (positive : 0<depth)
    (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerActualMFixedPhysicalParentDictionary vertices frame marks fresh outer depth
      markedTowerNumericMixedEntryHierarchyGraphW) consume=
    markedTowerActualMPhysicalChildEntryFactor vertices frame marks *
      weightedTableObservation (markedTowerOriginalHierarchyIndependentParentDictionary vertices frame
        (frame.entry frame.root) marks (some fresh) depth outer) consume := by
  rw [markedTowerActualMFixedPhysicalParentDictionary,weighted_table_coalesce_observation,
    weighted_table_bind_observation]
  simp only [weighted_table_pushforward_observation]
  rw [marked_tower_actual_M_ENTIRE_own_dictionary_physical_tags frame marks fresh outer vertices depth positive]
  have each := fun hard => marked_tower_hierarchy_ENTIRE_actual_numeric_child_row_W_bridge
    vertices frame marks (some fresh) outer depth populated
    (fun added => consume (markedTowerRefinedChildrenMerge depth
      (markedTowerFiniteRefinedThinParentSignature vertices frame (frame.entry frame.root) marks
        (some fresh) outer depth hard) added))
  change (_ : List Int).sum = _
  simp only [each]
  rw [sum_map_mul_left_integer]
  congr 1
  rw [markedTowerOriginalHierarchyIndependentParentDictionary,ite_eq_left populated,
    weighted_table_coalesce_observation]
  change _ = (_ : List Int).sum
  rw [flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro hard _
  exact (weighted_table_pushforward_observation _ _ consume).symm

/-- At EVERY finite admissible fuel the production own/actual-child row loops
have the ENTIRE compatible original parent graph/source population. No supplied
key, grammar or quotient labeling identifies that population. -/
theorem marked_tower_actual_M_ENTIRE_fixed_parent_original_source_population
    (positive : 0<depth)
    (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q)
    (fuel : Nat)
    (bounds : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerActualMFixedPhysicalParentDictionary vertices frame marks fresh outer depth
      markedTowerNumericMixedEntryHierarchyGraphW) consume=
    markedTowerActualMPhysicalChildEntryFactor vertices frame marks *
      ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
        weightedTableObservation (markedTowerFiniteHierarchyWholeParentDictionary fuel vertices frame
          (frame.entry frame.root) marks (some fresh) outer children.val depth) consume)).sum := by
  rw [marked_tower_actual_M_ENTIRE_fixed_physical_parent_W vertices frame marks fresh outer depth positive populated,
    marked_tower_hierarchy_ENTIRE_independent_parent_W_actual_population vertices frame
      (frame.entry frame.root) marks (some fresh) depth fuel bounds outer consume]

/-- The entire actual parent census holds at EACH complete key, before any
outer sum or division; collisions and absent keys are retained. -/
theorem marked_tower_actual_M_ENTIRE_fixed_parent_original_source_key
    (positive : 0<depth)
    (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q)
    (fuel : Nat)
    (bounds : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel)
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup (markedTowerActualMFixedPhysicalParentDictionary vertices frame marks fresh outer depth
      markedTowerNumericMixedEntryHierarchyGraphW) wanted=
    markedTowerActualMPhysicalChildEntryFactor vertices frame marks *
      ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
        weightedTableObservation (markedTowerFiniteHierarchyWholeParentDictionary fuel vertices frame
          (frame.entry frame.root) marks (some fresh) outer children.val depth)
          (fun signature => if signature=wanted then 1 else 0))).sum :=
  marked_tower_actual_M_ENTIRE_fixed_parent_original_source_population
    vertices frame marks fresh outer depth positive populated fuel bounds _

/-- Correctness of strictly smaller W dictionaries suffices for the actual
whole parent own/child numerator. No correctness premise for this parent is used. -/
theorem marked_tower_actual_M_ENTIRE_fixed_parent_smaller_W_congr
    (first second : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (first child childMarks em childDepth) observe=
        weightedTableObservation (second child childMarks em childDepth) observe)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerActualMFixedPhysicalParentDictionary vertices frame marks fresh outer depth first) consume=
      weightedTableObservation (markedTowerActualMFixedPhysicalParentDictionary vertices frame marks fresh outer depth second) consume := by
  rw [markedTowerActualMFixedPhysicalParentDictionary,markedTowerActualMFixedPhysicalParentDictionary,
    weighted_table_coalesce_observation,weighted_table_coalesce_observation,
    weighted_table_bind_observation,weighted_table_bind_observation]
  apply weighted_table_observation_congr
  intro own
  rw [weighted_table_pushforward_observation,weighted_table_pushforward_observation]
  apply marked_tower_refined_children_fixed_rows_ENTIRE_smaller_W_congr
    first second (vertices.elements.length-1) depth agree
  intro row member
  obtain ⟨i,_,same⟩ := List.mem_map.mp member
  subst row
  exact marked_tower_actual_M_ENTIRE_child_physical_size_smaller frame marks fresh outer vertices
    _ ((listingLabelIso (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame))).backward i).property

/-- The genuine physical-size induction step joins production own/child rows
to the whole original compatible parent graph/source population at EVERY key. -/
theorem marked_tower_actual_M_ENTIRE_smaller_recursive_parent_source_census
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth)
    (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q)
    (fuel : Nat)
    (bounds : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerActualMFixedPhysicalParentDictionary vertices frame marks fresh outer depth childW) consume=
    markedTowerActualMPhysicalChildEntryFactor vertices frame marks *
      ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
        weightedTableObservation (markedTowerFiniteHierarchyWholeParentDictionary fuel vertices frame
          (frame.entry frame.root) marks (some fresh) outer children.val depth) consume)).sum := by
  rw [marked_tower_actual_M_ENTIRE_fixed_parent_smaller_W_congr vertices frame marks fresh outer depth
    childW markedTowerNumericMixedEntryHierarchyGraphW agree]
  exact marked_tower_actual_M_ENTIRE_fixed_parent_original_source_population
    vertices frame marks fresh outer depth positive populated fuel bounds consume

end ActualMParentGraphSourceCensus
end ReducibleFlow.Formal


/-! Simultaneous actual child-row sorting and the literal M whole-parent census. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u w

theorem marked_tower_refined_children_ENTIRE_weighted_exchange
    {A : Type u} {B : Type w} (first : FiniteWeightedTable A) (second : FiniteWeightedTable B)
    (consume : A → B → Int) :
    weightedTableObservation first (fun a => weightedTableObservation second (consume a))=
      weightedTableObservation second (fun b => weightedTableObservation first (fun a => consume a b)) := by
  simp only [weightedTableObservation,←sum_map_mul_left_integer]
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  ac_rfl

/-- A row moves together with its actual native degree/return input. No
    repeated row, input, child state or complete output key is identified. -/
theorem marked_tower_refined_children_fixed_rows_ENTIRE_paired_permutation
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat)
    {first second : List (MarkedTowerNumericChildRow × (Nat × Bool))}
    (same : first.Perm second) (prior : List MarkedTowerRefinedSourceSignature)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW childW depth
      (first.map Prod.fst) (first.map Prod.snd)
      (markedTowerRefinedChildrenDirectCensus depth prior)) consume=
    weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW childW depth
      (second.map Prod.fst) (second.map Prod.snd)
      (markedTowerRefinedChildrenDirectCensus depth prior)) consume := by
  induction same generalizing prior with
  | nil => rfl
  | cons pair same ih =>
    simp only [List.map_cons,markedTowerRefinedFixedRowChildrenFromW,List.headD_cons,List.tail_cons,
      weighted_table_coalesce_observation,weighted_table_bind_observation]
    apply weighted_table_observation_congr
    intro added
    rw [marked_tower_refined_children_direct_ENTIRE_append]
    exact ih (prior++[added])
  | swap a b rest =>
    simp only [List.map_cons,markedTowerRefinedFixedRowChildrenFromW,List.headD_cons,List.tail_cons,
      weighted_table_coalesce_observation,weighted_table_bind_observation]
    rw [marked_tower_refined_children_ENTIRE_weighted_exchange]
    apply weighted_table_observation_congr
    intro added
    apply weighted_table_observation_congr
    intro other
    have ordered := marked_tower_refined_children_direct_ENTIRE_permutation depth
      ((List.Perm.swap other added []).append_left prior)
    simp only [marked_tower_refined_children_direct_ENTIRE_append,List.append_assoc,
      List.cons_append,List.nil_append]
    rw [ordered]
  | trans same next ih nextih => exact (ih prior).trans (nextih prior)

def markedTowerRefinedSortedPairedChildren
    (pairs : List (MarkedTowerNumericChildRow × (Nat × Bool))) :=
  pairs.mergeSort (fun a b => markedTowerLevelRawChildLE a.2 b.2)

theorem marked_tower_refined_children_sorted_pairs_ENTIRE_inputs
    (pairs : List (MarkedTowerNumericChildRow × (Nat × Bool))) :
    (markedTowerRefinedSortedPairedChildren pairs).map Prod.snd=
      (pairs.map Prod.snd).mergeSort markedTowerLevelRawChildLE := by
  apply List.Perm.eq_of_pairwise
    (fun a b _ _ => marked_tower_level_raw_child_order_ENTIRE_antisymmetric a b)
  · rw [List.pairwise_map]
    exact List.pairwise_mergeSort
      (fun a b c => marked_tower_level_raw_child_order_ENTIRE_transitive a.2 b.2 c.2)
      (fun a b => marked_tower_level_raw_child_order_ENTIRE_total a.2 b.2) pairs
  · exact List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive
      marked_tower_level_raw_child_order_ENTIRE_total _
  · exact ((List.mergeSort_perm pairs _).map Prod.snd).trans (List.mergeSort_perm _ _).symm

theorem marked_tower_refined_children_fixed_rows_ENTIRE_simultaneous_sort
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat)
    (pairs : List (MarkedTowerNumericChildRow × (Nat × Bool)))
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW childW depth
      ((markedTowerRefinedSortedPairedChildren pairs).map Prod.fst)
      ((pairs.map Prod.snd).mergeSort markedTowerLevelRawChildLE)
      (markedTowerRefinedChildrenZero depth)) consume=
    weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW childW depth
      (pairs.map Prod.fst) (pairs.map Prod.snd)
      (markedTowerRefinedChildrenZero depth)) consume := by
  rw [←marked_tower_refined_children_sorted_pairs_ENTIRE_inputs]
  simpa only [marked_tower_refined_children_direct_ENTIRE_empty,markedTowerRefinedSortedPairedChildren] using
    marked_tower_refined_children_fixed_rows_ENTIRE_paired_permutation childW depth
      (List.mergeSort_perm pairs _) [] consume

section ActualMSimultaneousSorting
variable {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (fresh : C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks ((some fresh).map frame.owner))

/-- The physical row and its actual native input stay paired during sorting.
    Equal native inputs remain separate occurrences. -/
noncomputable def markedTowerActualMSortedPairedChildren :
    List (MarkedTowerNumericChildRow × (Nat × Bool)) :=
  markedTowerRefinedSortedPairedChildren
    ((finListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.length).elements.map
      (fun i => (markedTowerHierarchyActualOrderedChildRow vertices frame marks i,
        markedTowerHierarchyActualOrderedChildInput frame marks (some fresh) outer i)))

/-- Sorting actual row/input pairs gives exactly the literal original M word,
    including every repeated degree and return shot. -/
theorem marked_tower_actual_M_sorted_pairs_ENTIRE_literal_schedule :
    (markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.snd=
      (markedTowerOriginalRefinedMOrbitKey frame.vertices
        (markedTowerPhysicalSingletonSlots frame marks) (markedTowerPhysicalChildSlots frame) outer).2.1 := by
  rw [markedTowerActualMSortedPairedChildren,marked_tower_refined_children_sorted_pairs_ENTIRE_inputs]
  simp only [List.map_map,Function.comp_def]
  have same := (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr
    (marked_tower_actual_M_ENTIRE_child_schedule frame marks fresh outer)
  exact same.trans (marked_tower_refined_word_sort_ENTIRE_idempotent _)

theorem marked_tower_actual_M_sorted_pairs_ENTIRE_rows_permutation :
    ((markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst).Perm
      ((finListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.length).elements.map
        (markedTowerHierarchyActualOrderedChildRow vertices frame marks)) := by
  simpa only [List.map_map,Function.comp_def,markedTowerActualMSortedPairedChildren,
    markedTowerRefinedSortedPairedChildren] using
    (List.mergeSort_perm
      ((finListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.length).elements.map
        (fun i => (markedTowerHierarchyActualOrderedChildRow vertices frame marks i,
          markedTowerHierarchyActualOrderedChildInput frame marks (some fresh) outer i)))
      (fun a b => markedTowerLevelRawChildLE a.2 b.2)).map Prod.fst

/-- The marked/unmarked physical entry choices survive the simultaneous sort. -/
theorem marked_tower_actual_M_sorted_pairs_ENTIRE_entry_factor :
    (((markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst).map
      (fun row => ((if row.2.2 then 1 else row.1-row.2.1 : Nat) : Int))).prod=
      markedTowerActualMPhysicalChildEntryFactor vertices frame marks := by
  have same := (marked_tower_actual_M_sorted_pairs_ENTIRE_rows_permutation
    vertices frame marks fresh outer).map (fun row => ((if row.2.2 then 1 else row.1-row.2.1 : Nat) : Int))
  simpa only [List.map_map,Function.comp_def,markedTowerActualMPhysicalChildEntryFactor] using
    permutation_product_integer same

/-- The literal M own loop and literal sorted input word, with the actual
    physical rows moved along with their inputs. -/
noncomputable def markedTowerActualMSortedPhysicalParentDictionary
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  let key := markedTowerOriginalRefinedMOrbitKey frame.vertices
    (markedTowerPhysicalSingletonSlots frame marks) (markedTowerPhysicalChildSlots frame) outer
  weightedTableCoalesce (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth key)
    (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
      (markedTowerRefinedFixedRowChildrenFromW childW depth
        ((markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst)
        key.2.1 (markedTowerRefinedChildrenZero depth))))

theorem marked_tower_actual_M_sorted_parent_ENTIRE_original_dictionary
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerActualMSortedPhysicalParentDictionary vertices frame marks fresh outer depth childW) consume=
    weightedTableObservation
      (markedTowerActualMFixedPhysicalParentDictionary vertices frame marks fresh outer depth childW) consume := by
  rw [markedTowerActualMSortedPhysicalParentDictionary,markedTowerActualMFixedPhysicalParentDictionary,
    weighted_table_coalesce_observation,weighted_table_coalesce_observation,
    weighted_table_bind_observation,weighted_table_bind_observation]
  apply weighted_table_observation_congr
  intro own
  rw [weighted_table_pushforward_observation,weighted_table_pushforward_observation,
    ←marked_tower_actual_M_sorted_pairs_ENTIRE_literal_schedule vertices frame marks fresh outer]
  have same := marked_tower_refined_children_fixed_rows_ENTIRE_paired_permutation childW depth
    (List.mergeSort_perm
      ((finListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.length).elements.map
        (fun i => (markedTowerHierarchyActualOrderedChildRow vertices frame marks i,
          markedTowerHierarchyActualOrderedChildInput frame marks (some fresh) outer i)))
      (fun a b => markedTowerLevelRawChildLE a.2 b.2)) []
    (fun added => consume (markedTowerRefinedChildrenMerge depth own added))
  simpa only [marked_tower_refined_children_direct_ENTIRE_empty,List.map_map,Function.comp_def,
    markedTowerActualMSortedPairedChildren,markedTowerRefinedSortedPairedChildren] using same

/-- With the actual literal sorted M schedule the whole graph/source census
    holds at every admissible finite fuel and every signed complete-key consumer. -/
theorem marked_tower_actual_M_sorted_parent_ENTIRE_original_source_population
    (depth : Nat) (positive : 0<depth)
    (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q)
    (fuel : Nat)
    (bounds : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerActualMSortedPhysicalParentDictionary vertices frame marks fresh outer depth
      markedTowerNumericMixedEntryHierarchyGraphW) consume=
    markedTowerActualMPhysicalChildEntryFactor vertices frame marks *
      ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
        weightedTableObservation (markedTowerFiniteHierarchyWholeParentDictionary fuel vertices frame
          (frame.entry frame.root) marks (some fresh) outer children.val depth) consume)).sum := by
  rw [marked_tower_actual_M_sorted_parent_ENTIRE_original_dictionary]
  exact marked_tower_actual_M_ENTIRE_fixed_parent_original_source_population
    vertices frame marks fresh outer depth positive populated fuel bounds consume

/-- Sorted actual M rows retain the genuine physical-size induction step;
    only strictly smaller child W calls are assumed correct. -/
theorem marked_tower_actual_M_sorted_parent_ENTIRE_smaller_recursive_source_census
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth)
    (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q)
    (fuel : Nat)
    (bounds : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerActualMSortedPhysicalParentDictionary vertices frame marks fresh outer depth childW) consume=
    markedTowerActualMPhysicalChildEntryFactor vertices frame marks *
      ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
        weightedTableObservation (markedTowerFiniteHierarchyWholeParentDictionary fuel vertices frame
          (frame.entry frame.root) marks (some fresh) outer children.val depth) consume)).sum := by
  rw [marked_tower_actual_M_sorted_parent_ENTIRE_original_dictionary]
  exact marked_tower_actual_M_ENTIRE_smaller_recursive_parent_source_census
    vertices frame marks fresh outer depth childW agree positive populated fuel bounds consume

/-- The literal sorted schedule retains the complete output-key fiber, before
    division or any outer summation. Smaller child W correctness suffices. -/
theorem marked_tower_actual_M_sorted_parent_ENTIRE_smaller_recursive_source_key
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth)
    (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q)
    (fuel : Nat)
    (bounds : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel)
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup (markedTowerActualMSortedPhysicalParentDictionary vertices frame marks fresh outer depth childW) wanted=
    markedTowerActualMPhysicalChildEntryFactor vertices frame marks *
      ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
        weightedTableObservation (markedTowerFiniteHierarchyWholeParentDictionary fuel vertices frame
          (frame.entry frame.root) marks (some fresh) outer children.val depth)
          (fun signature => if signature=wanted then 1 else 0))).sum :=
  marked_tower_actual_M_sorted_parent_ENTIRE_smaller_recursive_source_census
    vertices frame marks fresh outer depth childW agree positive populated fuel bounds _

theorem marked_tower_actual_M_sorted_pairs_ENTIRE_smaller_child_sizes
    (row : MarkedTowerNumericChildRow)
    (member : row∈(markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst) :
    row.1<vertices.elements.length-1 := by
  have original := (marked_tower_actual_M_sorted_pairs_ENTIRE_rows_permutation
    vertices frame marks fresh outer).mem_iff.mp member
  obtain ⟨i,_,same⟩ := List.mem_map.mp original
  subst row
  exact marked_tower_actual_M_ENTIRE_child_physical_size_smaller frame marks fresh outer vertices
    _ ((listingLabelIso (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame))).backward i).property

end ActualMSimultaneousSorting
end ReducibleFlow.Formal


/-! Actual sorted M allocation coefficients and whole-naming key division. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem marked_tower_refined_children_ENTIRE_sequential_multinomial_permutation
    {first second : List Nat} (same : first.Perm second) (total : Nat)
    (exhaust : first.sum=total) :
    numericSequentialMultinomial total first=numericSequentialMultinomial total second := by
  rw [numeric_sequential_multinomial_quotient total first exhaust,
    numeric_sequential_multinomial_quotient total second
      ((permutation_sum_nat same).symm.trans exhaust),
    permutation_product_nat (same.map Factorial)]

section ActualMAllocationRows
variable {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (fresh : C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks ((some fresh).map frame.owner))

theorem marked_tower_actual_M_sorted_rows_ENTIRE_physical_indexing
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    ((markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst).Perm
      (markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing) := by
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let row := fun q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} =>
    let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
    (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q.val)))
  have actual := (label_iso_listing_permutation (finListing roster.elements.length) roster
    (listingLabelIso roster).symm).map row
  have indexed := (label_iso_listing_permutation
    (finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) roster
    (markedTowerPhysicalNativeFatChildIndexLabels frame indexing)).map row
  have asfun : markedTowerHierarchyActualOrderedChildRow vertices frame marks =
      (fun i => row ((listingLabelIso roster).backward i)) := by
    funext i
    rfl
  refine (marked_tower_actual_M_sorted_pairs_ENTIRE_rows_permutation
    vertices frame marks fresh outer).trans ?_
  exact (show (((finListing roster.elements.length).elements.map
      (markedTowerHierarchyActualOrderedChildRow vertices frame marks))).Perm (roster.elements.map row) from by
        rw [asfun]
        simpa only [List.map_map,Function.comp_def,LabelIso.symm]
          using actual).trans (show (markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing).Perm
            (roster.elements.map row) from by
              simpa only [List.map_map,Function.comp_def,markedTowerPhysicalOrderedNumericChildRows,
                markedTowerPhysicalNativeFatChildIndexLabels] using indexed).symm

theorem marked_tower_actual_M_sorted_rows_ENTIRE_remaining_color_pools
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (color : Bool) :
    (((markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst).map
      (fun row => if color then row.2.1 else row.1-row.2.1)).sum=
      (markedTowerPhysicalLabelPool vertices frame marks color).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks color := by
  rw [permutation_sum_nat ((marked_tower_actual_M_sorted_rows_ENTIRE_physical_indexing
    vertices frame marks fresh outer indexing).map (fun row => if color then row.2.1 else row.1-row.2.1))]
  rw [←marked_tower_physical_ENTIRE_ordered_numeric_child_color_rows]
  exact marked_tower_physical_ENTIRE_ordered_child_remaining_pool_sum vertices frame marks indexing color

noncomputable def markedTowerActualMOwnPhysicalLabelFactor : Nat :=
  Binomial (markedTowerPhysicalLabelPool vertices frame marks false).elements.length
      (markedTowerPhysicalOwnColorCount vertices frame marks false) *
    Factorial (markedTowerPhysicalOwnColorCount vertices frame marks false) *
    (Binomial (markedTowerPhysicalLabelPool vertices frame marks true).elements.length
      (markedTowerPhysicalOwnColorCount vertices frame marks true) *
      Factorial (markedTowerPhysicalOwnColorCount vertices frame marks true))

theorem marked_tower_actual_M_sorted_rows_ENTIRE_color_multinomial
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    markedTowerPhysicalColorMultinomialFactor vertices frame marks=
      markedTowerActualMOwnPhysicalLabelFactor vertices frame marks *
      numericSequentialMultinomial
        ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
          markedTowerPhysicalOwnColorCount vertices frame marks false)
        (((markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst).map
          (fun row => row.1-row.2.1)) *
      numericSequentialMultinomial
        ((markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
          markedTowerPhysicalOwnColorCount vertices frame marks true)
        (((markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst).map
          (fun row => row.2.1)) := by
  have free := marked_tower_refined_children_ENTIRE_sequential_multinomial_permutation
    ((marked_tower_actual_M_sorted_rows_ENTIRE_physical_indexing vertices frame marks fresh outer indexing).map
      (fun row => row.1-row.2.1)) _
    (by simpa only [Bool.false_eq_true,ite_false] using
      marked_tower_actual_M_sorted_rows_ENTIRE_remaining_color_pools vertices frame marks fresh outer indexing false)
  have marked := marked_tower_refined_children_ENTIRE_sequential_multinomial_permutation
    ((marked_tower_actual_M_sorted_rows_ENTIRE_physical_indexing vertices frame marks fresh outer indexing).map
      (fun row => row.2.1)) _
    (by simpa only [ite_true] using
      marked_tower_actual_M_sorted_rows_ENTIRE_remaining_color_pools vertices frame marks fresh outer indexing true)
  rw [marked_tower_physical_ENTIRE_original_child_numeric_binomial_loop_factor vertices frame marks indexing,
    markedTowerNumericOrderedChildBinomialFactor,
    ←marked_tower_physical_ENTIRE_own_plain_color_literal_sing vertices frame marks,
    ←marked_tower_physical_ENTIRE_own_mark_color_literal_sigma vertices frame marks,←free,←marked]
  unfold markedTowerActualMOwnPhysicalLabelFactor
  ac_rfl

theorem marked_tower_actual_M_sorted_rows_ENTIRE_physical_entry_choices :
    ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod=
    (((markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst).map
      (fun row => if row.2.2 then row.2.1 else 1)).prod *
    (((markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst).map
      (fun row => if row.2.2 then 1 else row.1-row.2.1)).prod := by
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let weight := fun row : MarkedTowerNumericChildRow => if row.2.2 then row.2.1 else row.1-row.2.1
  have enumeration := permutation_product_nat
    ((label_iso_listing_permutation (finListing roster.elements.length) roster
      (listingLabelIso roster).symm).map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val))
  have same := permutation_product_nat
    ((marked_tower_actual_M_sorted_pairs_ENTIRE_rows_permutation vertices frame marks fresh outer).map weight)
  have actual : ((finListing roster.elements.length).elements.map
      (fun i => markedTowerPhysicalEntryColorChoiceCount vertices frame marks
        ((listingLabelIso roster).backward i).val)).prod=
      ((finListing roster.elements.length).elements.map
        (fun i => weight (markedTowerHierarchyActualOrderedChildRow vertices frame marks i))).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    exact marked_tower_physical_ENTIRE_entry_color_choice_state_parameters vertices frame marks _
  have sorted : (roster.elements.map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod=
      (((markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst).map weight).prod := by
    calc
      _ = ((finListing roster.elements.length).elements.map
          (fun i => markedTowerPhysicalEntryColorChoiceCount vertices frame marks
            ((listingLabelIso roster).backward i).val)).prod := by
        simpa only [List.map_map,Function.comp_def,LabelIso.symm] using enumeration.symm
      _ = _ := actual.trans (by simpa only [List.map_map,Function.comp_def] using same.symm)
  rw [sorted,←product_map_mul]
  apply congrArg List.prod
  apply List.map_congr_left
  intro row _
  dsimp only [weight]
  cases row.2.2 <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.mul_one,Nat.one_mul]

noncomputable def markedTowerActualMSortedPhysicalLabelFactor : Nat :=
  markedTowerActualMOwnPhysicalLabelFactor vertices frame marks *
    markedTowerRefinedOrderedChildLabelProduct
      ((markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst)
      ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks false)
      ((markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks true)

/-- The literal own/ordered-child label coefficients and the mixed-entry W
    factors equal the genuine independent owner/entry allocation cardinality. -/
theorem marked_tower_actual_M_sorted_rows_ENTIRE_independent_allocation_factor :
    (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)=
      (markedTowerActualMSortedPhysicalLabelFactor vertices frame marks fresh outer : Int)*
        markedTowerActualMPhysicalChildEntryFactor vertices frame marks := by
  have color := marked_tower_actual_M_sorted_rows_ENTIRE_color_multinomial
    vertices frame marks fresh outer (markedTowerPhysicalActualNativeChildIndexing frame)
  have natural : markedTowerPhysicalSlotAllocationFactor vertices frame marks=
      markedTowerActualMSortedPhysicalLabelFactor vertices frame marks fresh outer *
        (((markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst).map
          (fun row => if row.2.2 then 1 else row.1-row.2.1)).prod := by
    rw [marked_tower_physical_ENTIRE_allocation_color_multinomial_fat_entries,color,
      marked_tower_actual_M_sorted_rows_ENTIRE_physical_entry_choices,
      markedTowerActualMSortedPhysicalLabelFactor,
      marked_tower_refined_children_ENTIRE_ordered_label_multinomials]
    ac_rfl
  have cast := congrArg (fun n : Nat => (n : Int)) natural
  rw [Int.natCast_mul,←product_map_nat_cast,
    marked_tower_actual_M_sorted_pairs_ENTIRE_entry_factor] at cast
  exact cast

/-- At each complete key consumer, the allocated literal sorted M own/child
    loop is exactly the independently counted physical parent census. -/
theorem marked_tower_actual_M_allocated_sorted_parent_ENTIRE_original_dictionary
    (depth : Nat) (positive : 0<depth)
    (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    (markedTowerActualMSortedPhysicalLabelFactor vertices frame marks fresh outer : Int)*
      weightedTableObservation (markedTowerActualMSortedPhysicalParentDictionary vertices frame marks fresh outer depth
        markedTowerNumericMixedEntryHierarchyGraphW) consume=
    (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
      weightedTableObservation (markedTowerOriginalHierarchyIndependentParentDictionary vertices frame
        (frame.entry frame.root) marks (some fresh) depth outer) consume := by
  rw [marked_tower_actual_M_sorted_parent_ENTIRE_original_dictionary,
    marked_tower_actual_M_ENTIRE_fixed_physical_parent_W vertices frame marks fresh outer depth positive populated,
    ←Int.mul_assoc,←marked_tower_actual_M_sorted_rows_ENTIRE_independent_allocation_factor]

theorem marked_tower_actual_M_allocated_sorted_parent_ENTIRE_smaller_W_dictionary
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth)
    (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    (markedTowerActualMSortedPhysicalLabelFactor vertices frame marks fresh outer : Int)*
      weightedTableObservation (markedTowerActualMSortedPhysicalParentDictionary vertices frame marks fresh outer depth
        childW) consume=
    (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
      weightedTableObservation (markedTowerOriginalHierarchyIndependentParentDictionary vertices frame
        (frame.entry frame.root) marks (some fresh) depth outer) consume := by
  rw [marked_tower_actual_M_sorted_parent_ENTIRE_original_dictionary,
    marked_tower_actual_M_ENTIRE_fixed_parent_smaller_W_congr vertices frame marks fresh outer depth
      childW markedTowerNumericMixedEntryHierarchyGraphW agree,
    ←marked_tower_actual_M_sorted_parent_ENTIRE_original_dictionary]
  exact marked_tower_actual_M_allocated_sorted_parent_ENTIRE_original_dictionary
    vertices frame marks fresh outer depth positive populated consume

end ActualMAllocationRows

section ActualMAllocatedWholeNamedCensus
variable {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (fresh : C) (depth : Nat)

/-- ALL actual physical child namings and ALL literal FULL keys, weighted by
    the original own/ordered-row allocation coefficients. Every repeated row
    and every complete-key collision is retained. -/
noncomputable def markedTowerActualMAllocatedSortedALLChildNamingsDictionary
    (childW : MarkedTowerRefinedWDictionaryTable) : FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce ((markedTowerFiniteNativeChildIndexingListing frame).elements.flatMap (fun indexing =>
    (levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.flatMap (fun key =>
        (markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks (some fresh) indexing key).elements.flatMap
          (fun outer => weightedTableScale
            (markedTowerActualMSortedPhysicalLabelFactor vertices frame marks fresh outer.val : Int)
            (markedTowerActualMSortedPhysicalParentDictionary vertices frame marks fresh outer.val depth childW)))))

/-- The ENTIRE allocation-weighted literal sorted schedule contracts to the
    independent physical parent census over ALL FULL keys and child namings.
    Only strictly smaller W correctness is assumed. -/
theorem marked_tower_actual_M_allocated_sorted_ENTIRE_ALL_keys_namings_census
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth)
    (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerActualMAllocatedSortedALLChildNamingsDictionary vertices frame marks fresh depth childW) consume=
    (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
      weightedTableObservation (markedTowerOriginalHierarchyIndependentALLChildNamingsDictionary vertices frame
        (frame.entry frame.root) marks (some fresh) depth) consume := by
  simp only [markedTowerActualMAllocatedSortedALLChildNamingsDictionary,
    markedTowerOriginalHierarchyIndependentALLChildNamingsDictionary,
    markedTowerOriginalHierarchyIndependentALLFULLKeysDictionary,
    markedTowerOriginalHierarchyIndependentFULLKeyDictionary,
    weighted_table_coalesce_observation,weighted_table_ENTIRE_flat_map_observation,
    weighted_table_scale_observation]
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro indexing _
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro outer _
  exact marked_tower_actual_M_allocated_sorted_parent_ENTIRE_smaller_W_dictionary
    vertices frame marks fresh outer.val depth childW agree positive populated consume

/-- Exact J! division at EACH complete output key of the actual allocated
    sorted physical census, before any outer summation. The population is the
    genuine finite returned tagged-parent stock, not a production grammar. -/
theorem marked_tower_actual_M_allocated_sorted_ENTIRE_key_J_factorial_division
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth)
    (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q)
    (fuel : Nat)
    (bounds : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel)
    (wanted : MarkedTowerRefinedSourceSignature) :
    let numerator := weightedTableLookup
      (markedTowerActualMAllocatedSortedALLChildNamingsDictionary vertices frame marks fresh depth childW) wanted
    let count := (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
      (finiteCardinality ⟨subtypeListing
        (markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame (frame.entry frame.root)
          marks (some fresh) depth fresh)
        (fun data => markedTowerFiniteHierarchyUnindexedSignature fuel vertices frame
          (frame.entry frame.root) marks fresh depth data=wanted)⟩ : Int)
    let names := (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)
    numerator=names*count ∧ numerator/names=count ∧ numerator%names=0 := by
  dsimp only
  have original := marked_tower_hierarchy_ENTIRE_independent_child_W_ALL_namings_exact_fiber
    vertices frame (frame.entry frame.root) marks (some fresh) depth fuel bounds fresh rfl rfl wanted
  dsimp only at original
  have census := marked_tower_actual_M_allocated_sorted_ENTIRE_ALL_keys_namings_census
    vertices frame marks fresh depth childW agree positive populated
    (fun signature => if signature=wanted then 1 else 0)
  change weightedTableLookup _ wanted=_ at census
  have numerator := census.trans (congrArg
    (fun n : Int => (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*n) original.1)
  have rearranged := numerator.trans (show _ =
      (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)*
        ((markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
          (finiteCardinality ⟨subtypeListing
            (markedTowerFiniteRefinedNativeTaggedParentsListing fuel vertices frame (frame.entry frame.root)
              marks (some fresh) depth fresh)
            (fun data => markedTowerFiniteHierarchyUnindexedSignature fuel vertices frame
              (frame.entry frame.root) marks fresh depth data=wanted)⟩ : Int)) from by ac_rfl)
  refine ⟨rearranged,?_⟩
  rw [rearranged]
  have nonzero : (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)≠0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _))
  exact ⟨Int.mul_ediv_cancel_left _ nonzero,Int.mul_emod_right _ _⟩

end ActualMAllocatedWholeNamedCensus
end ReducibleFlow.Formal


/-! Production row support, exact fresh/profile/naming divisions and the whole original graph census. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

section SortedMProductionSupport
variable {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (fresh : C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks ((some fresh).map frame.owner))

/-- Literal dynamic child-row support is exactly physical fat-cell mark
population, including the previously unguarded zero-mark profile boundary. -/
theorem marked_tower_actual_M_sorted_rows_ENTIRE_production_support_iff :
    let rows := (markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst
    let free := (markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
      markedTowerPhysicalOwnColorCount vertices frame marks false
    let proper := (markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
      markedTowerPhysicalOwnColorCount vertices frame marks true
    rows∈markedTowerNumericWChildRowIteration
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) (free+proper) proper ↔
      ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q := by
  dsimp only
  let rows := (markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst
  let indexing := markedTowerPhysicalActualNativeChildIndexing frame
  have same := marked_tower_actual_M_sorted_rows_ENTIRE_physical_indexing
    vertices frame marks fresh outer indexing
  have bounded : ∀ row∈rows,2≤row.1 ∧ row.2.1≤row.1 := by
    intro row member
    obtain ⟨i,_,eq⟩ := List.mem_map.mp (same.mem_iff.mp member)
    subst row
    let q := (indexing.forward i).val
    let cell := subtypeListing vertices (fun a => frame.owner a=q)
    obtain ⟨a,b,ha,hb,different⟩ := (indexing.forward i).property.2
    have unique : ([⟨a,ha⟩,⟨b,hb⟩] : List (SelfcoreTowerCell frame.owner q)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,by simp⟩
      intro member
      exact different (congrArg Subtype.val (List.mem_singleton.mp member))
    have lower := unique.length_le_of_subset (fun z _ => cell.complete z)
    exact ⟨by simpa only [List.length_cons,List.length_nil] using lower,
      selection_size_bound cell.elements (fun a => marks a.val)⟩
  have length : rows.length=selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame) := by
    exact same.length_eq.trans (by simp only [markedTowerPhysicalOrderedNumericChildRows,List.length_map,fin_listing_length])
  have free := marked_tower_actual_M_sorted_rows_ENTIRE_remaining_color_pools
    vertices frame marks fresh outer indexing false
  have proper := marked_tower_actual_M_sorted_rows_ENTIRE_remaining_color_pools
    vertices frame marks fresh outer indexing true
  simp only [Bool.false_eq_true,ite_false,ite_true] at free proper
  have total : (rows.map (fun row => row.1)).sum=
      (markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks false+
      ((markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks true) := by
    have split : rows.map (fun row => row.1)=rows.map (fun row => (row.1-row.2.1)+row.2.1) := by
      apply List.map_congr_left
      intro row member
      have le := (bounded row member).2
      omega
    rw [split,sum_map_add_weights,free,proper]
  rw [marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership]
  constructor
  · intro supported q fat
    let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
    let i := (listingLabelIso roster).forward ⟨q,fat⟩
    have member : markedTowerHierarchyActualOrderedChildRow vertices frame marks i∈rows :=
      (marked_tower_actual_M_sorted_pairs_ENTIRE_rows_permutation vertices frame marks fresh outer).mem_iff.mpr
        (List.mem_map.mpr ⟨i,(finListing roster.elements.length).complete i,rfl⟩)
    have positive := (supported.2.2.2 _ member).2.1
    have recover := (listingLabelIso roster).left_inverse ⟨q,fat⟩
    change 0<selectionSize (subtypeListing vertices
      (fun a => frame.owner a=((listingLabelIso roster).backward i).val)).elements (fun a => marks a.val) at positive
    rw [recover] at positive
    obtain ⟨a,marked⟩ := (selection_size_positive_iff_exists
      (subtypeListing vertices (fun a => frame.owner a=q)) (fun a => marks a.val)).mp positive
    exact ⟨a.val,marked,a.property⟩
  · intro populated
    refine ⟨length,total,proper,?_⟩
    intro row member
    have guard := marked_tower_original_ENTIRE_actual_child_integer_loop_guards
      vertices frame marks indexing populated row (same.mem_iff.mp member)
    exact ⟨(bounded row member).1,by omega,(bounded row member).2⟩

end SortedMProductionSupport

section SupportedMWholeNamedCensus
variable {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (fresh : C) (depth : Nat)

/-- ALL physical outer objects are tested against the literal production row
iterator. No fat-cell population premise is imposed on the profile domain. -/
noncomputable def markedTowerActualMProductionSupportedALLNamingsDictionary
    (childW : MarkedTowerRefinedWDictionaryTable) : FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce ((markedTowerFiniteNativeChildIndexingListing frame).elements.flatMap (fun indexing =>
    (levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.flatMap (fun key =>
        (markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks (some fresh) indexing key).elements.flatMap
          (fun outer =>
            let rows := (markedTowerActualMSortedPairedChildren vertices frame marks fresh outer.val).map Prod.fst
            let free := (markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
              markedTowerPhysicalOwnColorCount vertices frame marks false
            let proper := (markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
              markedTowerPhysicalOwnColorCount vertices frame marks true
            if rows∈markedTowerNumericWChildRowIteration
                (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) (free+proper) proper then
              weightedTableScale
                (markedTowerActualMSortedPhysicalLabelFactor vertices frame marks fresh outer.val : Int)
                (markedTowerActualMSortedPhysicalParentDictionary vertices frame marks fresh outer.val depth childW)
            else []))))

/-- Removing the population hypothesis does not add zero-mark fat-cell
profiles: their actual literal row support is empty. All complete keys remain. -/
theorem marked_tower_actual_M_production_supported_ENTIRE_ALL_keys_namings_census
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerActualMProductionSupportedALLNamingsDictionary vertices frame marks fresh depth childW) consume=
    (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
      weightedTableObservation (markedTowerOriginalHierarchyIndependentALLChildNamingsDictionary vertices frame
        (frame.entry frame.root) marks (some fresh) depth) consume := by
  simp only [markedTowerActualMProductionSupportedALLNamingsDictionary,
    markedTowerOriginalHierarchyIndependentALLChildNamingsDictionary,
    markedTowerOriginalHierarchyIndependentALLFULLKeysDictionary,
    markedTowerOriginalHierarchyIndependentFULLKeyDictionary,
    weighted_table_coalesce_observation,weighted_table_ENTIRE_flat_map_observation]
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro indexing _
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro outer _
  have support := marked_tower_actual_M_sorted_rows_ENTIRE_production_support_iff
    vertices frame marks fresh outer.val
  dsimp only at support
  by_cases populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q
  · rw [ite_eq_left (support.mpr populated),weighted_table_scale_observation]
    exact marked_tower_actual_M_allocated_sorted_parent_ENTIRE_smaller_W_dictionary
      vertices frame marks fresh outer.val depth childW agree positive populated consume
  · rw [ite_eq_right (fun member => populated (support.mp member)),
      markedTowerOriginalHierarchyIndependentParentDictionary,ite_eq_right populated]
    simp only [weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero]

/-- Fixing the actual fresh return divides the independently counted allocation
stock by its actual unmarked label pool, with exact signed cancellation. -/
theorem marked_tower_actual_M_production_supported_ENTIRE_fresh_pinned_census
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh)))
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerActualMProductionSupportedALLNamingsDictionary vertices frame marks fresh depth childW) consume /
        ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length : Int)=
    ((markedTowerPhysicalFreshPinnedAllocationListing vertices frame marks fresh).elements.length : Int)*
      weightedTableObservation (markedTowerOriginalHierarchyIndependentALLChildNamingsDictionary vertices frame
        (frame.entry frame.root) marks (some fresh) depth) consume := by
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh colors
  have poolPositive := finite_listing_positive (markedTowerPhysicalLabelPool vertices frame marks false)
    ⟨fresh,pins.1,decide_eq_false pins.2.1⟩
  rw [marked_tower_actual_M_production_supported_ENTIRE_ALL_keys_namings_census
      vertices frame marks fresh depth childW agree positive consume,
    ←marked_tower_physical_fresh_pinned_ENTIRE_allocation_scaled_multinomial
      vertices frame marks fresh pins.1 pins.2.1 pins.2.2.1,Int.natCast_mul]
  have rearrange : ∀ a b c : Int,(a*b)*c=b*(a*c) := by intros; ac_rfl
  rw [rearrange,Int.mul_ediv_cancel_left]
  exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt poolPositive)


/-- All three physical divisions are exact together, separately for every
signed complete-output consumer. The quotient is a genuine shape/parent stock. -/
theorem marked_tower_actual_M_production_supported_ENTIRE_profile_scaled_census
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh)))
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    let numerator := weightedTableObservation
      (markedTowerActualMProductionSupportedALLNamingsDictionary vertices frame marks fresh depth childW) consume
    let denominator := ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length *
      (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) : Nat)
    let count := ((markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh).elements.length : Int)*
      markedTowerFiniteHierarchyFrameObservation (2*(vertices.elements.length+1)) vertices frame
        (frame.entry frame.root) marks fresh depth consume
    numerator=(denominator : Int)*count ∧ numerator/(denominator : Int)=count ∧ numerator%(denominator : Int)=0 := by
  dsimp only
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh colors
  have poolPositive := finite_listing_positive (markedTowerPhysicalLabelPool vertices frame marks false)
    ⟨fresh,pins.1,decide_eq_false pins.2.1⟩
  have scaled : weightedTableObservation
      (markedTowerActualMProductionSupportedALLNamingsDictionary vertices frame marks fresh depth childW) consume=
      (((markedTowerPhysicalLabelPool vertices frame marks false).elements.length *
        (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) : Nat) : Int)*
        (((markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh).elements.length : Int)*
          markedTowerFiniteHierarchyFrameObservation (2*(vertices.elements.length+1)) vertices frame
            (frame.entry frame.root) marks fresh depth consume) := by
    rw [marked_tower_actual_M_production_supported_ENTIRE_ALL_keys_namings_census
        vertices frame marks fresh depth childW agree positive consume,
      marked_tower_hierarchy_ENTIRE_independent_child_W_ALL_child_namings_contraction
        vertices frame (frame.entry frame.root) marks (some fresh) depth (2*(vertices.elements.length+1))
        (marked_tower_child_hierarchy_ENTIRE_uniform_fuel_bound vertices frame),
      marked_tower_finite_hierarchy_contracted_ENTIRE_varying_children_J_factorial_census
        (2*(vertices.elements.length+1)) vertices frame (frame.entry frame.root) marks depth fresh rfl consume,
      ←marked_tower_physical_fresh_pinned_ENTIRE_allocation_scaled_multinomial
        vertices frame marks fresh pins.1 pins.2.1 pins.2.2.1,
      ←marked_tower_physical_fresh_ENTIRE_profile_shape_naming_product vertices frame marks fresh]
    simp only [Int.natCast_mul,markedTowerFiniteHierarchyFrameObservation]
    ac_rfl
  have nonzero : (((markedTowerPhysicalLabelPool vertices frame marks false).elements.length *
      (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) : Nat) : Int)≠0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos poolPositive
      (Nat.mul_pos (marked_tower_physical_fresh_ENTIRE_profile_naming_factor_positive vertices frame marks fresh)
        (factorial_positive _))))
  refine ⟨scaled,?_⟩
  rw [scaled]
  exact ⟨Int.mul_ediv_cancel_left _ nonzero,Int.mul_emod_right _ _⟩

end SupportedMWholeNamedCensus

section SupportedMWholeOriginalProfiles
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)

/-- The literal production-supported sorted schedule on a varying physical
profile, retaining the actual fixed-fresh, repeated-profile and J! divisions. -/
noncomputable def markedTowerActualMProductionSupportedNumericProfileObservation
    (childW : MarkedTowerRefinedWDictionaryTable)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (consume : MarkedTowerRefinedSourceSignature → Int) : Int :=
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  (weightedTableObservation
    (markedTowerActualMProductionSupportedALLNamingsDictionary vertices frame marks fresh depth childW) consume /
      ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length : Int)) /
    ((markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)

theorem marked_tower_actual_M_production_supported_ENTIRE_numeric_profile_original_census
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    markedTowerActualMProductionSupportedNumericProfileObservation vertices header marks fresh depth childW profile consume=
      markedTowerOriginalHierarchyIndependentNumericProfileObservation vertices header marks fresh depth profile consume := by
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  have root := marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_header
    vertices header marks fresh profile
  have colors := marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_slot_colors
    vertices header marks fresh profile
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh colors
  unfold markedTowerActualMProductionSupportedNumericProfileObservation
    markedTowerOriginalHierarchyIndependentNumericProfileObservation
  dsimp only
  rw [marked_tower_actual_M_production_supported_ENTIRE_fresh_pinned_census
    vertices frame marks fresh depth childW agree positive colors consume,
    ←marked_tower_physical_fresh_pinned_ENTIRE_allocation_multinomial
      vertices frame marks fresh pins.1 pins.2.1 pins.2.2.1,root]

/-- At EACH varying numeric profile and EACH signed complete-output
consumer, the full fresh/profile/J! denominator divides the actual numerator.
The quotient is its original graph-profile observation, not a rounded sum. -/
theorem marked_tower_actual_M_production_supported_ENTIRE_numeric_profile_exact_division
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
    let numerator := weightedTableObservation
      (markedTowerActualMProductionSupportedALLNamingsDictionary vertices frame marks fresh depth childW) consume
    let denominator := ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length *
      (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) : Nat)
    let count := markedTowerOriginalHierarchyIndependentNumericProfileObservation
      vertices header marks fresh depth profile consume
    numerator=(denominator : Int)*count ∧ numerator/(denominator : Int)=count ∧ numerator%(denominator : Int)=0 := by
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  have colors := marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_slot_colors
    vertices header marks fresh profile
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh colors
  have poolPositive := finite_listing_positive (markedTowerPhysicalLabelPool vertices frame marks false)
    ⟨fresh,pins.1,decide_eq_false pins.2.1⟩
  have poolNonzero := Int.natCast_ne_zero.mpr (Nat.ne_of_gt poolPositive)
  have namesNonzero : ((markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)≠0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos
      (marked_tower_physical_fresh_ENTIRE_profile_naming_factor_positive vertices frame marks fresh)
      (factorial_positive _)))
  have scaled := marked_tower_actual_M_production_supported_ENTIRE_profile_scaled_census
    vertices frame marks fresh depth childW agree positive colors consume
  dsimp only at scaled ⊢
  have normalized : markedTowerActualMProductionSupportedNumericProfileObservation
      vertices header marks fresh depth childW profile consume=
      ((markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh).elements.length : Int)*
        markedTowerFiniteHierarchyFrameObservation (2*(vertices.elements.length+1)) vertices frame
          (frame.entry frame.root) marks fresh depth consume := by
    change (weightedTableObservation
      (markedTowerActualMProductionSupportedALLNamingsDictionary vertices frame marks fresh depth childW) consume /
        ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length : Int)) /
          ((markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
            Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)=_
    rw [scaled.1,Int.natCast_mul,Int.mul_assoc,
      Int.mul_ediv_cancel_left _ poolNonzero,Int.mul_ediv_cancel_left _ namesNonzero]
  have same := (marked_tower_actual_M_production_supported_ENTIRE_numeric_profile_original_census
    vertices header marks fresh depth childW agree positive profile consume).symm.trans normalized
  rw [same]
  exact scaled

/-- The whole original returned graph census follows from the literal row
support at every actual outer, over ALL physical numeric profiles. No mark
population or assumed grammar is supplied; only strictly smaller W correctness. -/
theorem marked_tower_actual_M_production_supported_ENTIRE_original_graph_ALL_profiles_census
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth) (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
      (fun profile => markedTowerActualMProductionSupportedNumericProfileObservation
        vertices header marks fresh depth childW profile consume)).sum=
      ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
        (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum := by
  simp only [marked_tower_actual_M_production_supported_ENTIRE_numeric_profile_original_census
    vertices header marks fresh depth childW agree positive]
  exact marked_tower_hierarchy_ENTIRE_original_graph_independent_child_W_census
    vertices header marks fresh depth consume

theorem marked_tower_actual_M_production_supported_ENTIRE_original_graph_ALL_profiles_fiber
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth) (wanted : MarkedTowerRefinedSourceSignature) :
    ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
      (fun profile => markedTowerActualMProductionSupportedNumericProfileObservation
        vertices header marks fresh depth childW profile (fun signature => if signature=wanted then 1 else 0))).sum=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
        (fun data => markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_actual_M_production_supported_ENTIRE_original_graph_ALL_profiles_census
    vertices header marks fresh depth childW agree positive _).trans (finite_listing_indicator_count_integer _ _)

/-- The same ALL-profile production-supported schedule gives the actual
mixed-entry graph stock, retaining the original whole free-entry population. -/
theorem marked_tower_actual_M_production_supported_ENTIRE_mixed_entry_ALL_profiles_census
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth)
    (entryMarked : Bool) (proper : header≠fresh) (freshUnmarked : ¬marks fresh)
    (entryColor : entryMarked=decide (marks header))
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((if entryMarked then 1 else (vertices.elements.length-1)-selectionSize vertices.elements marks : Nat) : Int)*
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (fun profile => markedTowerActualMProductionSupportedNumericProfileObservation
          vertices header marks fresh depth childW profile consume)).sum=
      ((markedTowerRefinedMixedEntryStockListing vertices header marks fresh depth entryMarked).elements.map
        (fun data => consume (markedTowerHierarchyMixedEntryStockSignature vertices header marks fresh depth entryMarked data))).sum := by
  simp only [marked_tower_actual_M_production_supported_ENTIRE_numeric_profile_original_census
    vertices header marks fresh depth childW agree positive]
  exact marked_tower_hierarchy_ENTIRE_mixed_entry_independent_child_W_census
    vertices header marks fresh depth entryMarked proper freshUnmarked entryColor consume


theorem marked_tower_actual_M_production_supported_ENTIRE_mixed_entry_ALL_profiles_fiber
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth)
    (entryMarked : Bool) (proper : header≠fresh) (freshUnmarked : ¬marks fresh)
    (entryColor : entryMarked=decide (marks header)) (wanted : MarkedTowerRefinedSourceSignature) :
    ((if entryMarked then 1 else (vertices.elements.length-1)-selectionSize vertices.elements marks : Nat) : Int)*
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (fun profile => markedTowerActualMProductionSupportedNumericProfileObservation
          vertices header marks fresh depth childW profile (fun signature => if signature=wanted then 1 else 0))).sum=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedMixedEntryStockListing vertices header marks fresh depth entryMarked)
        (fun data => markedTowerHierarchyMixedEntryStockSignature vertices header marks fresh depth entryMarked data=wanted)⟩ : Int) :=
  (marked_tower_actual_M_production_supported_ENTIRE_mixed_entry_ALL_profiles_census
    vertices header marks fresh depth childW agree positive entryMarked proper freshUnmarked entryColor _).trans
      (finite_listing_indicator_count_integer _ _)

end SupportedMWholeOriginalProfiles
end ReducibleFlow.Formal


/-! Entire arithmetic ordered-row/full-output graph census. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

section SingleNamingSupportedM
variable {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (fresh : C) (depth : Nat)

/-- One independent child naming, with every literal FULL key and its actual
paired row schedule. The support is the production child iterator itself. -/
noncomputable def markedTowerActualMProductionSupportedFixedIndexDictionary
    (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (childW : MarkedTowerRefinedWDictionaryTable) : FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.flatMap (fun key =>
      (markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks (some fresh) indexing key).elements.flatMap
        (fun outer =>
          let rows := (markedTowerActualMSortedPairedChildren vertices frame marks fresh outer.val).map Prod.fst
          let free := (markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
            markedTowerPhysicalOwnColorCount vertices frame marks false
          let proper := (markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
            markedTowerPhysicalOwnColorCount vertices frame marks true
          if rows∈markedTowerNumericWChildRowIteration
              (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) (free+proper) proper then
            weightedTableScale (markedTowerActualMSortedPhysicalLabelFactor vertices frame marks fresh outer.val : Int)
              (markedTowerActualMSortedPhysicalParentDictionary vertices frame marks fresh outer.val depth childW)
          else [])))

theorem marked_tower_actual_M_production_supported_ENTIRE_fixed_index_census
    (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerActualMProductionSupportedFixedIndexDictionary vertices frame marks fresh depth indexing childW) consume=
    (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
      weightedTableObservation (markedTowerOriginalHierarchyIndependentALLFULLKeysDictionary vertices frame
        (frame.entry frame.root) marks (some fresh) depth indexing) consume := by
  simp only [markedTowerActualMProductionSupportedFixedIndexDictionary,
    markedTowerOriginalHierarchyIndependentALLFULLKeysDictionary,
    markedTowerOriginalHierarchyIndependentFULLKeyDictionary,
    weighted_table_coalesce_observation,weighted_table_ENTIRE_flat_map_observation]
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro outer _
  have support := marked_tower_actual_M_sorted_rows_ENTIRE_production_support_iff vertices frame marks fresh outer.val
  dsimp only at support
  by_cases populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q
  · rw [ite_eq_left (support.mpr populated),weighted_table_scale_observation]
    exact marked_tower_actual_M_allocated_sorted_parent_ENTIRE_smaller_W_dictionary
      vertices frame marks fresh outer.val depth childW agree positive populated consume
  · rw [ite_eq_right (fun member => populated (support.mp member)),
      markedTowerOriginalHierarchyIndependentParentDictionary,ite_eq_right populated]
    simp only [weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero]

theorem marked_tower_hierarchy_ENTIRE_independent_fixed_index_frame_census
    (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerOriginalHierarchyIndependentALLFULLKeysDictionary vertices frame
      (frame.entry frame.root) marks (some fresh) depth indexing) consume=
    markedTowerFiniteHierarchyFrameObservation (2*(vertices.elements.length+1)) vertices frame
      (frame.entry frame.root) marks fresh depth consume :=
  (marked_tower_hierarchy_ENTIRE_independent_child_W_ALL_keys_contraction vertices frame
    (frame.entry frame.root) marks (some fresh) depth (2*(vertices.elements.length+1))
    (marked_tower_child_hierarchy_ENTIRE_uniform_fuel_bound vertices frame) indexing consume).trans
    ((marked_tower_finite_hierarchy_contracted_ENTIRE_ALL_keys_observation (2*(vertices.elements.length+1))
      vertices frame (frame.entry frame.root) marks depth fresh rfl indexing consume).trans
      (marked_tower_finite_hierarchy_ENTIRE_ALL_keys_source_census (2*(vertices.elements.length+1))
        vertices frame (frame.entry frame.root) marks fresh depth rfl indexing consume))

end SingleNamingSupportedM

section ArithmeticWholeOutputRows
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)
variable (loop : MarkedTowerNumericReturnedProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

/-- The literal own allocation after the fresh return has been fixed and the
ordinary singleton permutations removed. Child label factors remain in the DP. -/
def markedTowerReturnedArithmeticFreshOwnFactor {plain proper : Nat}
    (rows : MarkedTowerNumericReturnedProfileLoop plain proper) : Nat :=
  Binomial (plain-1) rows.sing * Binomial proper rows.sigma

theorem marked_tower_returned_ENTIRE_arithmetic_own_factor_scaled :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    markedTowerActualMOwnPhysicalLabelFactor vertices frame marks=
      (markedTowerNumericProperColorPool vertices header marks false).elements.length *
        (Factorial loop.sing * Factorial loop.sigma) * markedTowerReturnedArithmeticFreshOwnFactor loop := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  have headerPin : frame.entry frame.root=header :=
    (marked_tower_numeric_returned_ENTIRE_physical_reserved_entries vertices header fresh marks different unmarked loop).1
  have pool (color : Bool) : (markedTowerPhysicalLabelPool vertices frame marks color).elements.length=
      (markedTowerNumericProperColorPool vertices header marks color).elements.length := by
    unfold markedTowerPhysicalLabelPool
    rw [headerPin]
    rfl
  have own (color : Bool) := marked_tower_numeric_returned_ENTIRE_entry_shape_own_color_populations
    vertices header fresh marks different unmarked loop color
  have bounded : loop.sing+1≤plain := by have total := loop.plainTotal; omega
  have positive : 0<plain := by omega
  have choose : Binomial plain (loop.sing+1)*Factorial (loop.sing+1)=
      plain*(Binomial (plain-1) loop.sing * Factorial loop.sing) := by
    apply Nat.eq_of_mul_eq_mul_right (factorial_positive (plain-(loop.sing+1)))
    have remaining : plain-1-loop.sing=plain-(loop.sing+1) := by omega
    have lower := binomial_factorial_identity (plain-1) loop.sing (by omega)
    rw [remaining] at lower
    calc
      _ = Factorial plain := binomial_factorial_identity plain (loop.sing+1) bounded
      _ = plain*Factorial (plain-1) := by
        have next : plain-1+1=plain := by omega
        exact (congrArg Factorial next).symm.trans (by rw [Factorial,next])
      _ = _ := by rw [←lower]; simp only [Nat.mul_assoc]
  unfold markedTowerActualMOwnPhysicalLabelFactor
  rw [pool false,pool true,own false,own true]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [choose]
  unfold markedTowerReturnedArithmeticFreshOwnFactor
  dsimp only [plain]
  ac_rfl

/-- An independently enumerated arithmetic row word uses the actual M own
dictionary and whole child-W DP. Its label coefficient has neither profile
factorials nor naming divisions. The degree/return inputs move with their rows. -/
noncomputable def markedTowerReturnedArithmeticWholeOutputRowDictionary
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let indexing := markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop
  let free := (markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
    markedTowerPhysicalOwnColorCount vertices frame marks false
  let proper := (markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
    markedTowerPhysicalOwnColorCount vertices frame marks true
  weightedTableCoalesce ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.flatMap (fun key =>
      (markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks (some fresh) indexing key).elements.flatMap
        (fun outer =>
          let rows := (markedTowerActualMSortedPairedChildren vertices frame marks fresh outer.val).map Prod.fst
          if rows∈markedTowerNumericWChildRowIteration
              (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) (free+proper) proper then
            weightedTableScale ((markedTowerReturnedArithmeticFreshOwnFactor loop *
              markedTowerRefinedOrderedChildLabelProduct rows free proper : Nat) : Int)
              (markedTowerActualMSortedPhysicalParentDictionary vertices frame marks fresh outer.val depth childW)
          else [])))

theorem marked_tower_returned_ENTIRE_arithmetic_row_dictionary_scaled
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    let indexing := markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop
    (((markedTowerNumericProperColorPool vertices header marks false).elements.length *
      (Factorial loop.sing * Factorial loop.sigma) : Nat) : Int)*
      weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary vertices header fresh marks
        different unmarked loop depth childW) consume=
    weightedTableObservation (markedTowerActualMProductionSupportedFixedIndexDictionary
      vertices frame marks fresh depth indexing childW) consume := by
  dsimp only
  simp only [markedTowerReturnedArithmeticWholeOutputRowDictionary,
    markedTowerActualMProductionSupportedFixedIndexDictionary,
    weighted_table_coalesce_observation,weighted_table_ENTIRE_flat_map_observation]
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro outer _
  split
  · rw [weighted_table_scale_observation,weighted_table_scale_observation,
      markedTowerActualMSortedPhysicalLabelFactor,
      marked_tower_returned_ENTIRE_arithmetic_own_factor_scaled vertices header fresh marks different unmarked loop]
    simp only [Int.natCast_mul,Int.mul_assoc]
  · simp only [weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero]

end ArithmeticWholeOutputRows

/-- The full signed graph-profile observation can use ANY independently
realized physical frame. No selected reference frame is built into the term. -/
theorem marked_tower_hierarchy_ENTIRE_chosen_numeric_profile_signed_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (chosen : MarkedTowerFiniteNativeShape vertices header marks (some fresh))
    (realized : markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh chosen=profile.val)
    (depth : Nat) (consume : MarkedTowerRefinedSourceSignature → Int) :
    let frame := markedTowerFiniteEntryShapeFrame vertices chosen.val
    ((markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh).elements.length : Int)*
      markedTowerFiniteHierarchyFrameObservation (2*(vertices.elements.length+1)) vertices frame
        header marks fresh depth consume=
    markedTowerOriginalHierarchyIndependentNumericProfileObservation vertices header marks fresh depth profile consume := by
  let frame := markedTowerFiniteEntryShapeFrame vertices chosen.val
  let fuel := 2*(vertices.elements.length+1)
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh chosen.property.2
  have histogram := marked_tower_original_ENTIRE_chosen_profile_frame_histogram
    vertices header marks fresh profile chosen realized
  have chosenCensus := marked_tower_fresh_finite_hierarchy_contracted_ENTIRE_numeric_histogram_source_census
    fuel vertices frame marks fresh depth consume header chosen.property.1 chosen.property.2
  rw [histogram] at chosenCensus
  have referenceCensus := marked_tower_finite_hierarchy_contracted_ENTIRE_numeric_profile_source_census
    fuel vertices header marks fresh depth profile consume
  have comparison := referenceCensus.symm.trans chosenCensus
  have rhs :
      (((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length : Nat) : Int)*
        weightedTableObservation (markedTowerFiniteHierarchyContractedALLChildNamingsDictionary
          fuel vertices frame header marks (some fresh) depth) consume) /
        ((markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)=
      ((markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh).elements.length : Int)*
        markedTowerFiniteHierarchyFrameObservation fuel vertices frame header marks fresh depth consume := by
    rw [←marked_tower_physical_fresh_pinned_ENTIRE_allocation_multinomial
        vertices frame marks fresh pins.1 pins.2.1 pins.2.2.1,
      ←marked_tower_physical_fresh_ENTIRE_profile_shape_naming_product vertices frame marks fresh,
      marked_tower_finite_hierarchy_contracted_ENTIRE_varying_children_J_factorial_census
        fuel vertices frame header marks depth fresh chosen.property.1 consume]
    change ((↑(markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh).elements.length *
      ↑(markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh)) *
        (↑(Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) *
          markedTowerFiniteHierarchyFrameObservation fuel vertices frame header marks fresh depth consume)) /
      (↑(markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh) *
        ↑(Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))))=_
    have rearrange : ∀ a b c d : Int,(a*b)*(c*d)=(b*c)*(a*d) := by intros; ac_rfl
    rw [rearrange,Int.mul_ediv_cancel_left]
    exact Int.mul_ne_zero
      (Int.natCast_ne_zero.mpr (Nat.ne_of_gt
        (marked_tower_physical_fresh_ENTIRE_profile_naming_factor_positive vertices frame marks fresh)))
      (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _)))
  exact (comparison.trans rhs).symm.trans
    (marked_tower_hierarchy_ENTIRE_independent_child_W_numeric_profile_observation
      vertices header marks fresh depth profile consume).symm

section ArithmeticWholeOutputOrbit
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)
variable (loop : MarkedTowerNumericReturnedProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

/-- Each literal arithmetic ordered row contributes the exact repeated-row
stabilizer times its whole original graph-profile observation, for every signed
complete-output consumer. Only correctness of strictly smaller W is used. -/
theorem marked_tower_returned_ENTIRE_arithmetic_row_whole_original_profile
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary vertices header fresh marks
      different unmarked loop depth childW) consume=
    (markedTowerReturnedArithmeticRowStabilizer loop : Int)*
      markedTowerOriginalHierarchyIndependentNumericProfileObservation vertices header marks fresh depth
        (markedTowerNumericReturnedRealizedProfile vertices header fresh marks different unmarked loop) consume := by
  let chosen := markedTowerNumericReturnedNativeShape vertices header fresh marks different unmarked loop
  let frame := markedTowerFiniteEntryShapeFrame vertices chosen.val
  let indexing := markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh chosen.property.2
  have pool : (markedTowerPhysicalLabelPool vertices frame marks false).elements.length=plain := by
    unfold markedTowerPhysicalLabelPool
    rw [chosen.property.1]
    rfl
  have names := marked_tower_original_ENTIRE_physical_naming_factor_arithmetic
    vertices header fresh marks different unmarked loop
  change markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh=
    Factorial loop.sing * Factorial loop.sigma * markedTowerReturnedArithmeticRowStabilizer loop at names
  have allocation : markedTowerPhysicalSlotAllocationFactor vertices frame marks=
      (plain*(Factorial loop.sing * Factorial loop.sigma))*
        (markedTowerReturnedArithmeticRowStabilizer loop *
          (markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh).elements.length) := by
    rw [←marked_tower_physical_fresh_pinned_ENTIRE_allocation_scaled_multinomial
        vertices frame marks fresh pins.1 pins.2.1 pins.2.2.1,
      ←marked_tower_physical_fresh_ENTIRE_profile_shape_naming_product vertices frame marks fresh,pool,names]
    ac_rfl
  have scaled := marked_tower_returned_ENTIRE_arithmetic_row_dictionary_scaled
    vertices header fresh marks different unmarked loop depth childW consume
  change ((plain*(Factorial loop.sing * Factorial loop.sigma) : Nat) : Int)*
    weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary vertices header fresh marks
      different unmarked loop depth childW) consume=
    weightedTableObservation (markedTowerActualMProductionSupportedFixedIndexDictionary
      vertices frame marks fresh depth indexing childW) consume at scaled
  rw [marked_tower_actual_M_production_supported_ENTIRE_fixed_index_census
      vertices frame marks fresh depth indexing childW agree positive consume,
    marked_tower_hierarchy_ENTIRE_independent_fixed_index_frame_census
      vertices frame marks fresh depth indexing consume,
    allocation] at scaled
  have plainPositive : 0<plain := by have total := loop.plainTotal; omega
  have nonzero : ((plain*(Factorial loop.sing * Factorial loop.sigma) : Nat) : Int)≠0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt
      (Nat.mul_pos plainPositive (Nat.mul_pos (factorial_positive _) (factorial_positive _))))
  have regrouped : ((plain*(Factorial loop.sing * Factorial loop.sigma) : Nat) : Int)*
      weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary vertices header fresh marks
        different unmarked loop depth childW) consume=
      ((plain*(Factorial loop.sing * Factorial loop.sigma) : Nat) : Int)*
        ((markedTowerReturnedArithmeticRowStabilizer loop : Int)*
          ((markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh).elements.length : Int)*
          markedTowerFiniteHierarchyFrameObservation (2*(vertices.elements.length+1)) vertices frame
            (frame.entry frame.root) marks fresh depth consume) :=
    scaled.trans (show _ from
      (by
        have algebra (a b c : Nat) (d : Int) :
            ((a*(b*c) : Nat) : Int)*d=(a : Int)*((b : Int)*(c : Int)*d) := by
          simp only [Int.natCast_mul]
          ac_rfl
        exact algebra _ _ _ _))
  have cancelled := Int.eq_of_mul_eq_mul_left nonzero regrouped
  have represented := marked_tower_hierarchy_ENTIRE_chosen_numeric_profile_signed_census
    vertices header marks fresh (markedTowerNumericReturnedRealizedProfile vertices header fresh marks different unmarked loop)
    chosen (marked_tower_numeric_returned_ENTIRE_arithmetic_profile_realized
      vertices header fresh marks different unmarked loop) depth consume
  have headerPin : frame.entry frame.root=header := chosen.property.1
  have coordinate := congrArg (fun h => markedTowerFiniteHierarchyFrameObservation
    (2*(vertices.elements.length+1)) vertices frame h marks fresh depth consume) headerPin
  have representedAtEntry := (congrArg (fun z : Int =>
    ((markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh).elements.length : Int)*z)
    coordinate).trans represented
  exact cancelled.trans ((Int.mul_assoc _ _ _).trans
    (congrArg (fun z : Int => (markedTowerReturnedArithmeticRowStabilizer loop : Int)*z)
      representedAtEntry))

end ArithmeticWholeOutputOrbit

theorem marked_tower_returned_ENTIRE_arithmetic_row_stabilizer_histogram {plain marks : Nat}
    (first second : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool)
    (same : markedTowerNumericReturnedArithmeticProfileHistogram first rootColor=
      markedTowerNumericReturnedArithmeticProfileHistogram second rootColor) :
    markedTowerReturnedArithmeticRowStabilizer first=markedTowerReturnedArithmeticRowStabilizer second := by
  have arity := ((marked_tower_returned_ENTIRE_arithmetic_histogram_iff_child_row_permutation first second rootColor).mp same).2.2.length_eq
  have lengths : (markedTowerReturnedArithmeticHistogramFiberListing first rootColor).elements.length=
      (markedTowerReturnedArithmeticHistogramFiberListing second rootColor).elements.length := by
    unfold markedTowerReturnedArithmeticHistogramFiberListing
    rw [subtypeListing_length,subtypeListing_length]
    change selectionSize _ (fun loop => markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor=
      markedTowerNumericReturnedArithmeticProfileHistogram first rootColor)=_
    rw [same]
    rfl
  have positive := List.length_pos_of_mem
    ((markedTowerReturnedArithmeticHistogramFiberListing second rootColor).complete ⟨second,rfl⟩)
  have firstCount := marked_tower_returned_ENTIRE_arithmetic_histogram_fiber_scaled_count first rootColor
  have secondCount := marked_tower_returned_ENTIRE_arithmetic_histogram_fiber_scaled_count second rootColor
  rw [lengths,arity] at firstCount
  exact Nat.eq_of_mul_eq_mul_left positive (firstCount.trans secondCount.symm)


/-- The full ordered-row orbit, with repeated rows retained, has stabilizer
weight J!. This is an integer identity and supports signed output consumers. -/
theorem marked_tower_returned_ENTIRE_arithmetic_profile_stabilizer_weight
    {plain marks : Nat} {rootColor : Bool}
    (profile : MarkedTowerReturnedArithmeticProfiles plain marks rootColor) :
    ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
      if finiteTagImageTag (fun word : MarkedTowerNumericReturnedProfileLoop plain marks =>
        markedTowerNumericReturnedArithmeticProfileHistogram word rootColor) loop=profile then
          (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0)).sum=
      (Factorial (Classical.choose profile.property).children.length : Int) := by
  have guards (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :
      finiteTagImageTag (fun word : MarkedTowerNumericReturnedProfileLoop plain marks =>
        markedTowerNumericReturnedArithmeticProfileHistogram word rootColor) loop=profile ↔
      markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor=
        markedTowerNumericReturnedArithmeticProfileHistogram (Classical.choose profile.property) rootColor :=
    ⟨fun same => (congrArg Subtype.val same).trans (Classical.choose_spec profile.property).symm,
      fun same => Subtype.ext (same.trans (Classical.choose_spec profile.property))⟩
  have changed :
      ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
        if finiteTagImageTag (fun word : MarkedTowerNumericReturnedProfileLoop plain marks =>
          markedTowerNumericReturnedArithmeticProfileHistogram word rootColor) loop=profile then
          (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0)).sum=
      ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
        if markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor=
          markedTowerNumericReturnedArithmeticProfileHistogram (Classical.choose profile.property) rootColor then
          (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0)).sum := by
    apply congrArg List.sum
    exact List.map_congr_left (fun loop _ => ite_cond_congr (propext (guards loop)))
  refine changed.trans ((weighted_subtype_sum_integer (markedTowerReturnedArithmeticLoopListing plain marks)
    (fun loop => markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor=
      markedTowerNumericReturnedArithmeticProfileHistogram (Classical.choose profile.property) rootColor)
    (fun loop => (markedTowerReturnedArithmeticRowStabilizer loop : Int))).symm.trans ?_)
  change ((markedTowerReturnedArithmeticHistogramFiberListing (Classical.choose profile.property) rootColor).elements.map
    (fun other => (markedTowerReturnedArithmeticRowStabilizer other.val : Int))).sum=_
  rw [sum_map_nat_cast]
  apply congrArg (fun n : Nat => (n : Int))
  have weights := congrArg List.sum (List.map_congr_left
    (l := (markedTowerReturnedArithmeticHistogramFiberListing (Classical.choose profile.property) rootColor).elements)
    (fun other _ => marked_tower_returned_ENTIRE_arithmetic_row_stabilizer_histogram
      other.val (Classical.choose profile.property) rootColor other.property))
  exact weights.trans ((sum_map_constant _ _).trans
    (marked_tower_returned_ENTIRE_arithmetic_histogram_fiber_scaled_count _ _))

/-- All ordered arithmetic rows of one sigma/J/sing group are accumulated
before division. Every signed value on a complete profile keeps its full J!
multiplicity, including repeated child rows. -/
theorem marked_tower_returned_ENTIRE_arithmetic_dimension_signed_scaled
    {plain marks : Nat} (rootColor : Bool) (sigma j sing : Nat)
    (value : MarkedTowerReturnedArithmeticProfiles plain marks rootColor → Int)
    (term : MarkedTowerNumericReturnedProfileLoop plain marks → Int)
    (rowLaw : ∀ loop,term loop=(markedTowerReturnedArithmeticRowStabilizer loop : Int)*
      value (finiteTagImageTag (fun word : MarkedTowerNumericReturnedProfileLoop plain marks =>
        markedTowerNumericReturnedArithmeticProfileHistogram word rootColor) loop)) :
    ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
      if MarkedTowerReturnedNumericDimensionSelect sigma j sing loop then term loop else 0)).sum=
    (Factorial j : Int)*
      ((markedTowerReturnedArithmeticProfilesListing plain marks rootColor).elements.map (fun profile =>
        if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
          value profile else 0)).sum := by
  let tag := finiteTagImageTag (fun word : MarkedTowerNumericReturnedProfileLoop plain marks =>
    markedTowerNumericReturnedArithmeticProfileHistogram word rootColor)
  let select := MarkedTowerReturnedNumericDimensionSelect (plain := plain) (marks := marks) sigma j sing
  have invariant (first second : MarkedTowerNumericReturnedProfileLoop plain marks)
      (same : markedTowerNumericReturnedArithmeticProfileHistogram first rootColor=
        markedTowerNumericReturnedArithmeticProfileHistogram second rootColor) : select first ↔ select second := by
    have data := (marked_tower_returned_ENTIRE_arithmetic_histogram_iff_child_row_permutation first second rootColor).mp same
    dsimp only [select,MarkedTowerReturnedNumericDimensionSelect]
    rw [data.1,data.2.1,data.2.2.length_eq]
  have rows : ∀ loop, (if select loop then term loop else 0)=
      (if select loop then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0)*value (tag loop) := by
    intro loop
    rw [rowLaw loop]
    dsimp only [tag]
    by_cases hit : select loop <;> simp only [hit,ite_true,ite_false,Int.zero_mul]
  have grouped := (congrArg List.sum (List.map_congr_left (fun loop _ => rows loop))).trans
    (weighted_tag_grouping_integer (markedTowerReturnedArithmeticLoopListing plain marks).elements
      (markedTowerReturnedArithmeticProfilesListing plain marks rootColor) tag
      (fun loop => if select loop then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0) value)
  refine grouped.trans ?_
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  have guards (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (same : tag loop=profile) :
      select loop ↔ select (Classical.choose profile.property) :=
    invariant loop _ ((congrArg Subtype.val same).trans (Classical.choose_spec profile.property).symm)
  by_cases selected : select (Classical.choose profile.property)
  · rw [ite_eq_left selected]
    have weights : ∀ loop, (if tag loop=profile then
        (if select loop then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0) else 0)=
        (if tag loop=profile then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0) := by
      intro loop
      by_cases same : tag loop=profile
      · rw [ite_eq_left same,ite_eq_left same,ite_eq_left ((guards loop same).mpr selected)]
      · rw [ite_eq_right same,ite_eq_right same]
    have summed :
        ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
          if tag loop=profile then
            (if select loop then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0) else 0)).sum=
          (Factorial j : Int) := by
      calc
        _ = ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
          if tag loop=profile then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0)).sum :=
            congrArg List.sum (List.map_congr_left (fun loop _ => weights loop))
        _ = (Factorial (Classical.choose profile.property).children.length : Int) :=
          marked_tower_returned_ENTIRE_arithmetic_profile_stabilizer_weight profile
        _ = _ := congrArg (fun n => (Factorial n : Int)) selected.2.1
    refine Eq.trans ?_ (congrArg (fun z : Int => z*value profile) summed)
    apply congrArg (fun z : Int => z*value profile)
    apply congrArg List.sum
    apply List.map_congr_left
    intro loop _
    by_cases same : tag loop=profile <;> simp only [same,ite_true,ite_false]
  · rw [ite_eq_right selected,Int.mul_zero]
    have weights : ∀ loop, (if tag loop=profile then
        (if select loop then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0) else 0)=0 := by
      intro loop
      by_cases same : tag loop=profile
      · rw [ite_eq_left same,ite_eq_right (fun hit => selected ((guards loop same).mp hit))]
      · rw [ite_eq_right same]
    have summed :
        ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
          if tag loop=profile then
            (if select loop then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0) else 0)).sum=0 :=
      (congrArg List.sum (List.map_congr_left (fun loop _ => weights loop))).trans
        (sum_map_zero_integer _)
    refine Eq.trans ?_ ((congrArg (fun z : Int => z*value profile) summed).trans (Int.zero_mul _))
    apply congrArg (fun z : Int => z*value profile)
    apply congrArg List.sum
    apply List.map_congr_left
    intro loop _
    by_cases same : tag loop=profile <;> simp only [same,ite_true,ite_false]


section ArithmeticWholeOutputGroups
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)

noncomputable def markedTowerReturnedArithmeticWholeProfileObservation
    (depth : Nat)
    (profile : MarkedTowerReturnedArithmeticProfiles
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header)))
    (consume : MarkedTowerRefinedSourceSignature → Int) : Int :=
  markedTowerOriginalHierarchyIndependentNumericProfileObservation vertices header marks fresh depth
    ((markedTowerOriginalReturnedArithmeticProfileLabels vertices header fresh marks different unmarked).backward profile) consume

/-- An actual independent arithmetic row joins to its full original graph
profile, keeping every refined output and all repeated-row multiplicities. -/
theorem marked_tower_returned_ENTIRE_arithmetic_row_full_output_profile
    (loop : MarkedTowerNumericReturnedProfileLoop
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary vertices header fresh marks
      different unmarked loop depth childW) consume=
    (markedTowerReturnedArithmeticRowStabilizer loop : Int)*
      markedTowerReturnedArithmeticWholeProfileObservation vertices header fresh marks different unmarked depth
        (finiteTagImageTag (fun word : MarkedTowerNumericReturnedProfileLoop
          (markedTowerNumericProperColorPool vertices header marks false).elements.length
          (markedTowerNumericProperColorPool vertices header marks true).elements.length =>
            markedTowerNumericReturnedArithmeticProfileHistogram word (decide (marks header))) loop) consume := by
  exact marked_tower_returned_ENTIRE_arithmetic_row_whole_original_profile
    vertices header fresh marks different unmarked loop depth childW agree positive consume

/-- The complete arithmetic sigma/J/sing group accumulates all FULL keys,
outer graphs, actual paired schedules and child dictionary outputs first. -/
noncomputable def markedTowerReturnedArithmeticWholeOutputDimensionDictionary
    (sigma j sing depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce ((markedTowerReturnedArithmeticLoopListing
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length).elements.flatMap (fun loop =>
      if MarkedTowerReturnedNumericDimensionSelect sigma j sing loop then
        markedTowerReturnedArithmeticWholeOutputRowDictionary vertices header fresh marks
          different unmarked loop depth childW else []))

/-- Exact J! multiplicity for every entire arithmetic dimension group and
any signed complete-output consumer, using strictly smaller W correctness. -/
theorem marked_tower_returned_ENTIRE_arithmetic_full_output_dimension_scaled
    (sigma j sing depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerReturnedArithmeticWholeOutputDimensionDictionary
      vertices header fresh marks different unmarked sigma j sing depth childW) consume=
    (Factorial j : Int)*
      ((markedTowerReturnedArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
        (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
          markedTowerReturnedArithmeticWholeProfileObservation vertices header fresh marks different unmarked depth profile consume
            else 0)).sum := by
  have grouped := marked_tower_returned_ENTIRE_arithmetic_dimension_signed_scaled
    (decide (marks header)) sigma j sing
    (fun profile => markedTowerReturnedArithmeticWholeProfileObservation
      vertices header fresh marks different unmarked depth profile consume)
    (fun loop => weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary
      vertices header fresh marks different unmarked loop depth childW) consume)
    (fun loop => marked_tower_returned_ENTIRE_arithmetic_row_full_output_profile
      vertices header fresh marks different unmarked loop depth childW agree positive consume)
  refine Eq.trans ?_ grouped
  simp only [markedTowerReturnedArithmeticWholeOutputDimensionDictionary,weighted_table_coalesce_observation,
    weighted_table_ENTIRE_flat_map_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro loop _
  split <;> rfl

/-- Both quotient and remainder are exact for the whole signed output
observation of EVERY sigma/J/sing group. No individual row is floor-divided. -/
theorem marked_tower_returned_ENTIRE_arithmetic_full_output_dimension_exact_division
    (sigma j sing depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth) (consume : MarkedTowerRefinedSourceSignature → Int) :
    let numerator := weightedTableObservation (markedTowerReturnedArithmeticWholeOutputDimensionDictionary
      vertices header fresh marks different unmarked sigma j sing depth childW) consume
    numerator / (Factorial j : Int)=
      ((markedTowerReturnedArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
        (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
          markedTowerReturnedArithmeticWholeProfileObservation vertices header fresh marks different unmarked depth profile consume
            else 0)).sum ∧ numerator % (Factorial j : Int)=0 := by
  dsimp only
  rw [marked_tower_returned_ENTIRE_arithmetic_full_output_dimension_scaled
    vertices header fresh marks different unmarked sigma j sing depth childW agree positive consume]
  constructor
  · exact Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _)))
  · exact Int.mul_emod_right _ _

/-- These are ALL arithmetic numeric profiles, in bijection with the actual
physical profile classes. Their whole signed census is the original graph stock. -/
theorem marked_tower_returned_ENTIRE_arithmetic_ALL_profiles_full_output_original_graph
    (depth : Nat) (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerReturnedArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
      (fun profile => markedTowerReturnedArithmeticWholeProfileObservation
        vertices header fresh marks different unmarked depth profile consume)).sum=
    ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum := by
  let labels := markedTowerOriginalReturnedArithmeticProfileLabels vertices header fresh marks different unmarked
  have relabelled := weighted_sum_relabel_integer
    (markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh)
    (markedTowerReturnedArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))) labels
    (fun profile => markedTowerOriginalHierarchyIndependentNumericProfileObservation vertices header marks fresh depth profile consume)
    (fun profile => markedTowerReturnedArithmeticWholeProfileObservation
      vertices header fresh marks different unmarked depth profile consume)
    (fun profile => congrArg (fun p => markedTowerOriginalHierarchyIndependentNumericProfileObservation
      vertices header marks fresh depth p consume) (labels.left_inverse profile).symm)
  exact relabelled.symm.trans (marked_tower_hierarchy_ENTIRE_original_graph_independent_child_W_census
    vertices header marks fresh depth consume)

end ArithmeticWholeOutputGroups

public theorem fr564_bounded_group_integer {A : Type} (rows : List A)
    (bound : Nat) (tag : A → Nat) (within : ∀ a ∈ rows,tag a<bound) (weight : A → Int) :
    (rows.map weight).sum=((List.range bound).map (fun b =>
      (rows.map (fun a => if tag a=b then weight a else 0)).sum)).sum := by
  have points : ∀ a ∈ rows,weight a=((List.range bound).map (fun b => if tag a=b then weight a else 0)).sum := by
    intro a member
    have guards : (fun b => if tag a=b then weight a else 0)=(fun b => if b=tag a then weight a else 0) := by
      funext b
      exact ite_cond_congr (propext eq_comm)
    rw [guards]
    exact (sum_map_single_integer List.nodup_range (tag a) (List.mem_range.mpr (within a member)) (weight a)).symm
  exact (congrArg List.sum (List.map_congr_left points)).trans (sum_map_exchange_integer rows (List.range bound) _)

/-- Full arithmetic sigma/J/sing census. Every group accumulates all actual
complete outputs before its proved exact J! division. -/
noncomputable def markedTowerReturnedArithmeticWholeOutputGroupedObservation
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh) (depth : Nat)
    (childW : MarkedTowerRefinedWDictionaryTable) (consume : MarkedTowerRefinedSourceSignature → Int) : Int :=
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (plain+proper+1)).map (fun j =>
      ((List.range (plain+1)).map (fun sing =>
        weightedTableObservation (markedTowerReturnedArithmeticWholeOutputDimensionDictionary
          vertices header fresh marks different unmarked sigma j sing depth childW) consume / (Factorial j : Int))).sum)).sum)).sum

section ArithmeticWholeOriginalGraphCensus
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)
variable (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
variable (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
  weightedTableObservation (childW child childMarks em childDepth) observe=
    weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
variable (positive : 0<depth)
include agree positive

/-- The ENTIRE original returned graph/tag stock has this independent
arithmetic sigma/J/sing census for EVERY signed complete-output consumer.
Actual sorted physical outer schedules still occur inside the row dictionary;
identifying those with the literal cached M numerator is a separate clause. -/
theorem marked_tower_returned_ENTIRE_arithmetic_sigma_J_sing_full_output_original_graph
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum=
    markedTowerReturnedArithmeticWholeOutputGroupedObservation vertices header fresh marks
      different unmarked depth childW consume := by
  refine (marked_tower_returned_ENTIRE_arithmetic_ALL_profiles_full_output_original_graph
    vertices header fresh marks different unmarked depth consume).symm.trans ?_
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  let profiles := (markedTowerReturnedArithmeticProfilesListing plain proper (decide (marks header))).elements
  let weight := fun profile : MarkedTowerReturnedArithmeticProfiles plain proper (decide (marks header)) =>
    markedTowerReturnedArithmeticWholeProfileObservation vertices header fresh marks different unmarked depth profile consume
  have bounds : ∀ profile ∈ profiles,
      (Classical.choose profile.property).sigma<proper+1 ∧
      (Classical.choose profile.property).children.length<plain+proper+1 ∧
      (Classical.choose profile.property).sing<plain+1 := by
    intro profile _
    have bounded := marked_tower_returned_ENTIRE_arithmetic_loop_bounds (Classical.choose profile.property)
    exact ⟨by omega,by omega,by omega⟩
  have first := fr564_bounded_group_integer profiles (proper+1)
    (fun profile => (Classical.choose profile.property).sigma)
    (fun profile member => (bounds profile member).1) weight
  refine first.trans ?_
  unfold markedTowerReturnedArithmeticWholeOutputGroupedObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma sigmaMember
  have second := fr564_bounded_group_integer profiles (plain+proper+1)
    (fun profile => (Classical.choose profile.property).children.length)
    (fun profile member => (bounds profile member).2.1)
    (fun profile => if (Classical.choose profile.property).sigma=sigma then weight profile else 0)
  refine second.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro j jMember
  have third := fr564_bounded_group_integer profiles (plain+1)
    (fun profile => (Classical.choose profile.property).sing)
    (fun profile member => (bounds profile member).2.2)
    (fun profile => if (Classical.choose profile.property).children.length=j then
      if (Classical.choose profile.property).sigma=sigma then weight profile else 0 else 0)
  refine (Eq.trans ?_ third).trans ?_
  · apply congrArg List.sum
    apply List.map_congr_left
    intro profile _
    exact ite_cond_congr rfl
  · apply congrArg List.sum
    apply List.map_congr_left
    intro sing singMember
    have guards :
        (profiles.map (fun profile => if (Classical.choose profile.property).sing=sing then
          if (Classical.choose profile.property).children.length=j then
            if (Classical.choose profile.property).sigma=sigma then weight profile else 0 else 0 else 0)).sum=
        (profiles.map (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
          weight profile else 0)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro profile _
      by_cases hs : (Classical.choose profile.property).sing=sing <;>
        by_cases hj : (Classical.choose profile.property).children.length=j <;>
        by_cases hσ : (Classical.choose profile.property).sigma=sigma <;>
        simp only [MarkedTowerReturnedNumericDimensionSelect,hs,hj,hσ,ite_true,ite_false,and_true,and_false]
    have exactGroup := marked_tower_returned_ENTIRE_arithmetic_full_output_dimension_exact_division
      vertices header fresh marks different unmarked sigma j sing depth childW agree positive consume
    exact guards.trans exactGroup.1.symm

/-- Every complete refined output fiber, including absent keys, has the
whole arithmetic grouped count over the actual original graph population. -/
theorem marked_tower_returned_ENTIRE_arithmetic_sigma_J_sing_full_output_original_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    markedTowerReturnedArithmeticWholeOutputGroupedObservation vertices header fresh marks
      different unmarked depth childW (fun signature => if signature=wanted then 1 else 0)=
    (finiteCardinality ⟨subtypeListing
      (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
      (fun data => markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_returned_ENTIRE_arithmetic_sigma_J_sing_full_output_original_graph
    vertices header fresh marks different unmarked depth childW agree positive _).symm.trans
      (finite_listing_indicator_count_integer _ _)

/-- The actual marked/unmarked entry population retains its genuine
free-entry multiplicity through the whole arithmetic grouped census. -/
theorem marked_tower_returned_ENTIRE_arithmetic_sigma_J_sing_full_output_mixed_entry
    (entryMarked : Bool) (entryColor : entryMarked=decide (marks header))
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((if entryMarked then 1 else (vertices.elements.length-1)-selectionSize vertices.elements marks : Nat) : Int)*
      markedTowerReturnedArithmeticWholeOutputGroupedObservation vertices header fresh marks
        different unmarked depth childW consume=
    ((markedTowerRefinedMixedEntryStockListing vertices header marks fresh depth entryMarked).elements.map
      (fun data => consume (markedTowerHierarchyMixedEntryStockSignature vertices header marks fresh depth entryMarked data))).sum := by
  rw [←marked_tower_returned_ENTIRE_arithmetic_sigma_J_sing_full_output_original_graph
    vertices header fresh marks different unmarked depth childW agree positive consume]
  exact (marked_tower_hierarchy_mixed_entry_ENTIRE_signed_census vertices header marks fresh depth entryMarked
    (Ne.symm different) unmarked entryColor consume).symm

end ArithmeticWholeOriginalGraphCensus


/-- A rejected raw arithmetic row contributes zero. Accepted rows retain the
supplied complete output observation of the actual independent arithmetic word. -/
noncomputable def markedTowerReturnedArithmeticSignedRawWeight (plain marks : Nat)
    (term : MarkedTowerNumericReturnedProfileLoop plain marks → Int)
    (code : Nat×Nat×List MarkedTowerNumericChildRow) : Int :=
  if valid : MarkedTowerReturnedArithmeticLoopCandidateValid plain marks code then
    term (markedTowerReturnedArithmeticLoopFromRaw ⟨code,valid⟩) else 0

noncomputable def markedTowerReturnedArithmeticSignedDimensionWeight (plain marks sigma j sing : Nat)
    (term : MarkedTowerNumericReturnedProfileLoop plain marks → Int) : Int :=
  ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
    if MarkedTowerReturnedNumericDimensionSelect sigma j sing loop then term loop else 0)).sum

/-- The independent literal bounded child-row iteration, before J! division. -/
noncomputable def markedTowerReturnedArithmeticSignedOrderedRowWeight (plain marks sigma j sing : Nat)
    (term : MarkedTowerNumericReturnedProfileLoop plain marks → Int) : Int :=
  ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) j).map (fun rows =>
    markedTowerReturnedArithmeticSignedRawWeight plain marks term (sing,sigma,rows))).sum
public theorem fr564_selected_weight_integer {A : Type} (rows : List A) (P : A → Prop)
    (weight : {a // P a} → Int) :
    ((subtypeVertices P rows).map weight).sum=
      (rows.map (fun a => if h : P a then weight ⟨a,h⟩ else 0)).sum := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    by_cases hit : P a
    · simpa only [subtypeVertices,List.filterMap_cons,dite_eq_left hit,List.map_cons,List.sum_cons] using
        congrArg (fun total => weight ⟨a,hit⟩+total) ih
    · simpa only [subtypeVertices,List.filterMap_cons,dite_eq_right hit,List.map_cons,List.sum_cons,Int.zero_add] using ih

public theorem fr564_signed_dimension_raw_sum (plain marks sigma j sing : Nat)
    (term : MarkedTowerNumericReturnedProfileLoop plain marks → Int) :
    markedTowerReturnedArithmeticSignedDimensionWeight plain marks sigma j sing term=
      ((markedTowerReturnedArithmeticLoopCandidates plain marks).map (fun code =>
        if code.2.1=sigma ∧ code.2.2.length=j ∧ code.1=sing then
          markedTowerReturnedArithmeticSignedRawWeight plain marks term code else 0)).sum := by
  unfold markedTowerReturnedArithmeticSignedDimensionWeight
  simp only [markedTowerReturnedArithmeticLoopListing,List.map_map]
  have selected := fr564_selected_weight_integer (markedTowerReturnedArithmeticLoopCandidates plain marks)
    (MarkedTowerReturnedArithmeticLoopCandidateValid plain marks)
    (fun raw => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (markedTowerReturnedArithmeticLoopFromRaw raw) then
      term (markedTowerReturnedArithmeticLoopFromRaw raw) else 0)
  refine selected.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro code _
  by_cases valid : MarkedTowerReturnedArithmeticLoopCandidateValid plain marks code
  · simp only [dite_eq_left valid,markedTowerReturnedArithmeticSignedRawWeight,
      MarkedTowerReturnedNumericDimensionSelect,markedTowerReturnedArithmeticLoopFromRaw]
    exact ite_cond_congr rfl
  · simp only [dite_eq_right valid,markedTowerReturnedArithmeticSignedRawWeight]
    simp only [ite_self]


public theorem fr564_range_single_integer (bound target : Nat) (within : target<bound) (weight : Int) :
    ((List.range bound).map (fun a => if a=target then weight else 0)).sum=weight :=
  sum_map_single_integer List.nodup_range target (List.mem_range.mpr within) weight

theorem marked_tower_returned_ENTIRE_signed_dimension_literal_ordered_rows
    (plain marks sigma j sing : Nat) (term : MarkedTowerNumericReturnedProfileLoop plain marks → Int)
    (sigmaBound : sigma<marks+1) (arityBound : j<plain+marks+1) (singBound : sing<plain+1) :
    markedTowerReturnedArithmeticSignedDimensionWeight plain marks sigma j sing term=
      markedTowerReturnedArithmeticSignedOrderedRowWeight plain marks sigma j sing term := by
  rw [fr564_signed_dimension_raw_sum]
  simp only [markedTowerReturnedArithmeticLoopCandidates,flat_map_weight_sum_integer,List.map_map,Function.comp_def]
  have rows : ∀ s σ a,
      ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) a).map (fun word =>
        if σ=sigma ∧ word.length=j ∧ s=sing then
          markedTowerReturnedArithmeticSignedRawWeight plain marks term (s,σ,word) else 0)).sum=
      if s=sing then if σ=sigma then if a=j then
        markedTowerReturnedArithmeticSignedOrderedRowWeight plain marks sigma j sing term else 0 else 0 else 0 := by
    intro s σ a
    by_cases hs : s=sing
    · subst s
      by_cases hσ : σ=sigma
      · subst σ
        by_cases ha : a=j
        · subst a
          simp only [ite_true,eq_self]
          unfold markedTowerReturnedArithmeticSignedOrderedRowWeight
          apply congrArg List.sum
          apply List.map_congr_left
          intro word member
          simp only [fixed_word_candidates_length member,eq_self,ite_true,and_true]
        · rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_right ha]
          have weights :
              ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) a).map (fun word =>
                if sigma=sigma ∧ word.length=j ∧ sing=sing then
                  markedTowerReturnedArithmeticSignedRawWeight plain marks term (sing,sigma,word) else 0)).sum=
              ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) a).map (fun _ => (0 : Int))).sum := by
            apply congrArg List.sum
            apply List.map_congr_left
            intro word member
            exact ite_eq_right (fun hit => ha ((fixed_word_candidates_length member).symm.trans hit.2.1))
          exact weights.trans (sum_map_zero_integer _)
      · rw [ite_eq_left rfl,ite_eq_right hσ]
        exact (congrArg List.sum (List.map_congr_left (fun _ _ =>
          ite_eq_right (fun hit => hσ hit.1)))).trans (sum_map_zero_integer _)
    · rw [ite_eq_right hs]
      exact (congrArg List.sum (List.map_congr_left (fun _ _ =>
        ite_eq_right (fun hit => hs hit.2.2)))).trans (sum_map_zero_integer _)
  have outer : ∀ s,
      ((List.range (marks+1)).map (fun σ =>
        ((List.range (plain+marks+1)).map (fun a =>
          ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) a).map (fun word =>
            if σ=sigma ∧ word.length=j ∧ s=sing then
              markedTowerReturnedArithmeticSignedRawWeight plain marks term (s,σ,word) else 0)).sum)).sum)).sum=
      if s=sing then markedTowerReturnedArithmeticSignedOrderedRowWeight plain marks sigma j sing term else 0 := by
    intro s
    simp only [rows]
    by_cases hs : s=sing
    · simp only [ite_eq_left hs]
      have inner : ∀ σ,
          ((List.range (plain+marks+1)).map (fun a => if σ=sigma then if a=j then
            markedTowerReturnedArithmeticSignedOrderedRowWeight plain marks sigma j sing term else 0 else 0)).sum=
          if σ=sigma then markedTowerReturnedArithmeticSignedOrderedRowWeight plain marks sigma j sing term else 0 := by
        intro σ
        by_cases hit : σ=sigma
        · simp only [ite_eq_left hit]
          exact fr564_range_single_integer _ _ arityBound _
        · simp only [ite_eq_right hit]
          exact sum_map_zero_integer _
      simp only [inner]
      exact fr564_range_single_integer _ _ sigmaBound _
    · simp only [ite_eq_right hs]
      simp only [sum_map_zero_integer]
  simp only [outer]
  exact fr564_range_single_integer _ _ singBound _


section ArithmeticLiteralWholeOutputCensus
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)

/-- The whole FULL-output dimension numerator is the independent literal
bounded row iteration with precisely the original arithmetic guards. -/
theorem marked_tower_returned_ENTIRE_arithmetic_dimension_full_output_literal_rows
    (sigma j sing depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (sigmaBound : sigma<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (arityBound : j<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (singBound : sing<(markedTowerNumericProperColorPool vertices header marks false).elements.length+1)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerReturnedArithmeticWholeOutputDimensionDictionary
      vertices header fresh marks different unmarked sigma j sing depth childW) consume=
    markedTowerReturnedArithmeticSignedOrderedRowWeight
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing
      (fun loop => weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary
        vertices header fresh marks different unmarked loop depth childW) consume) := by
  refine Eq.trans ?_ (marked_tower_returned_ENTIRE_signed_dimension_literal_ordered_rows
    _ _ sigma j sing _ sigmaBound arityBound singBound)
  simp only [markedTowerReturnedArithmeticWholeOutputDimensionDictionary,weighted_table_coalesce_observation,
    weighted_table_ENTIRE_flat_map_observation,markedTowerReturnedArithmeticSignedDimensionWeight]
  apply congrArg List.sum
  apply List.map_congr_left
  intro loop _
  split <;> rfl

/-- Complete literal sigma/J/sing and bounded ordered-row census. Each
accepted raw row uses the independently allocated actual outer schedule. -/
noncomputable def markedTowerReturnedArithmeticLiteralRowsGroupedObservation
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (consume : MarkedTowerRefinedSourceSignature → Int) : Int :=
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (plain+proper+1)).map (fun j =>
      ((List.range (plain+1)).map (fun sing =>
        markedTowerReturnedArithmeticSignedOrderedRowWeight plain proper sigma j sing
          (fun loop => weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary
            vertices header fresh marks different unmarked loop depth childW) consume) / (Factorial j : Int))).sum)).sum)).sum

end ArithmeticLiteralWholeOutputCensus
end ReducibleFlow.Formal
