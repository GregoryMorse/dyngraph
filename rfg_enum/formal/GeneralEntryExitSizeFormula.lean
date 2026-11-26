module
public import GeneralEntryExitSubsetGrouping
public import DoublyPointedLabels

@[expose] public section

/-! Actual fixed-entry/fixed-exit relabeling, the coincident singleton,
and the whole two-anchor count sum underlying the literal _sssink recurrence. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def transportGeneralEntryExitCfg {h t : V} {j y : W} (labels : LabelIso V W)
    (entry : labels.forward h = j) (exit : labels.forward t = y) (graph : GeneralEntryExitCfg V h t) :
    GeneralEntryExitCfg W j y := by
  have valid := (oeis_baseline_simple_entry_exit_isomorphism_iff (transportedRelationIso labels graph.val)).mp graph.property
  change oeisBaselineSimpleEntryExit (transportedRelation labels graph.val) (labels.forward h) (labels.forward t) at valid
  rw [entry, exit] at valid
  exact ⟨transportedRelation labels graph.val, valid⟩

theorem general_entry_exit_cfg_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    {h t : V} {j y : W} (labels : LabelIso V W) (entry : labels.forward h = j) (exit : labels.forward t = y) :
    finiteCardinality ⟨generalEntryExitCfgListing source h t⟩ = finiteCardinality ⟨generalEntryExitCfgListing target j y⟩ :=
  cardinality_bijection _ _ (transportGeneralEntryExitCfg labels entry exit)
    (transportGeneralEntryExitCfg labels.symm (label_iso_backward_root labels entry) (label_iso_backward_root labels exit))
    (fun graph => Subtype.ext (transported_relation_roundtrip labels graph.val))
    (fun graph => Subtype.ext (transported_relation_roundtrip labels.symm graph.val))

noncomputable def GeneralEntryExitCfgNumber : Nat → Nat
  | 0 => 1
  | 1 => finiteCardinality ⟨generalEntryExitCfgListing (finListing 1) ⟨0, by omega⟩ ⟨0, by omega⟩⟩
  | n + 2 => finiteCardinality ⟨generalEntryExitCfgListing (finListing (n + 2))
      ⟨0, Nat.zero_lt_succ (n + 1)⟩ (Fin.last (n + 1))⟩

theorem general_entry_exit_cfg_singleton : GeneralEntryExitCfgNumber 1 = 1 := by
  let root : Fin 1 := ⟨0, by omega⟩
  have only : ∀ v : Fin 1, v = root := by intro v; apply Fin.ext; omega
  let forward : GeneralEntryExitCfg (Fin 1) root root → GeneralRootedCfg (Fin 1) root :=
    fun graph => ⟨graph.val, graph.property.1, graph.property.2.1⟩
  let backward : GeneralRootedCfg (Fin 1) root → GeneralEntryExitCfg (Fin 1) root root :=
    fun graph => by
      refine ⟨graph.val, graph.property.1, graph.property.2, ?_⟩
      intro v
      rw [only v]
      exact Reach.refl
  have counted := cardinality_bijection ⟨generalEntryExitCfgListing (finListing 1) root root⟩
    ⟨generalRootedCfgListing (finListing 1) root⟩ forward backward
    (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)
  rw [general_rooted_cfg_count_by_size (finListing 1) root, fin_listing_length] at counted
  exact counted.trans (a396110_native_export 1).symm

theorem general_entry_exit_cfg_count_by_size (vertices : FiniteListing V) (h t : V) (different : h ≠ t) :
    finiteCardinality ⟨generalEntryExitCfgListing vertices h t⟩ = GeneralEntryExitCfgNumber vertices.elements.length := by
  have positive := finite_listing_positive (subtypeListing vertices (fun v => v ≠ h)) ⟨t, Ne.symm different⟩
  have complement : (subtypeListing vertices (fun v => v ≠ h)).elements.length = vertices.elements.length - 1 :=
    allowed_one_length vertices h
  have enough : 2 ≤ vertices.elements.length := by omega
  cases size : vertices.elements.length with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      let target := finListing (n + 2)
      let entry : Fin (n + 2) := ⟨0, Nat.zero_lt_succ (n + 1)⟩
      let exit := Fin.last (n + 1)
      have targetDifferent : entry ≠ exit := by
        intro same
        have values := congrArg Fin.val same
        change 0 = n + 1 at values
        omega
      have sizes : vertices.elements.length = target.elements.length := size.trans (fin_listing_length _).symm
      exact general_entry_exit_cfg_count_relabel vertices target
        (doublyPointedLabelIso vertices target sizes h t entry exit)
        (doubly_pointed_labels_root vertices target sizes h t entry exit different targetDifferent)
        (doubly_pointed_labels_exit vertices target sizes h t entry exit)

theorem general_entry_exit_whole_size_sum (vertices : FiniteListing V) (h t : V) (different : h ≠ t) :
    (GeneralRootedCfgNumber vertices.elements.length : Int) =
      IntPrefixSum (vertices.elements.length - 1) (fun m =>
        (Binomial (vertices.elements.length - 2) m : Int) *
          ((GeneralEntryExitCfgNumber (m + 2) : Int) *
            (GeneralPooledCfgNumber (m + 2) (vertices.elements.length - (m + 2)) : Int))) := by
  have counted := congrArg (fun n : Nat => (n : Int)) (general_entry_exit_whole_subset_sum vertices h t)
  rw [← sum_map_nat_cast] at counted
  let weight := fun k => (GeneralEntryExitCfgNumber k : Int) *
    (GeneralPooledCfgNumber k (vertices.elements.length - k) : Int)
  have terms :
      ((generalEntryExitSubsetListing vertices h t).elements.map (fun selected =>
        ((finiteCardinality ⟨generalEntryExitCfgListing (subtypeListing vertices selected.val)
          ⟨h, selected.property.1⟩ ⟨t, selected.property.2⟩⟩ *
          GeneralPooledCfgNumber (subtypeListing vertices selected.val).elements.length
            (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length : Nat) : Int))).sum =
      ((generalEntryExitSubsetListing vertices h t).elements.map (fun selected =>
        weight (subtypeListing vertices selected.val).elements.length)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    have split := subset_and_complement_size vertices selected.val
    have complement : (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length =
        vertices.elements.length - (subtypeListing vertices selected.val).elements.length := by omega
    have selectedDifferent : (⟨h, selected.property.1⟩ : {v : V // selected.val v}) ≠ ⟨t, selected.property.2⟩ :=
      fun same => different (congrArg Subtype.val same)
    rw [Int.natCast_mul, general_entry_exit_cfg_count_by_size (subtypeListing vertices selected.val)
      ⟨h, selected.property.1⟩ ⟨t, selected.property.2⟩ selectedDifferent, complement]
  exact counted.trans (terms.trans (entry_exit_subset_integer_size_sum vertices h t different weight))

end ReducibleFlow.Formal

