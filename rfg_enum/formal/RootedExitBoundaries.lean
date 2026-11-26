module
public import RootedPointedTableFormula

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem rooted_exit_entry_reach_iff_strong {E : V → V → Prop} {h : V} (flow : Flow E h) :
    (∀ v, Reach E v h) ↔ Strong E := by
  constructor
  · intro all a b
    exact reach_trans (all a) (flow b)
  · intro strong v
    exact strong v h

theorem rooted_exit_entry_count (vertices : FiniteListing V) (h : V) :
    simpleLabeledCount vertices (RootedExit h h) = StrongRootNumber vertices.elements.length := by
  classical
  have counted := rooted_exit_count_weighted_core vertices h h
  have terms := congrArg List.sum (List.map_congr_left
    (l := (Classical.choice (core_family_finite vertices (RootedReducible h))).elements)
    (fun graph _ => show (if ∀ v, Reach graph.val v h then (1 : Int) else 0) =
      (if Strong graph.val then (1 : Int) else 0) from by
      rw [propext (rooted_exit_entry_reach_iff_strong graph.property.2.1)]))
  have cast := counted.trans (terms.trans (rooted_core_strong_weight_sum vertices h))
  exact Int.ofNat_inj.mp cast

noncomputable def RootedExitNumber : Nat → Nat
  | 0 => 0
  | 1 => simpleLabeledCount (finListing 1) (RootedExit ⟨0, by omega⟩ ⟨0, by omega⟩)
  | n + 2 => simpleLabeledCount (finListing (n + 2)) (RootedExit ⟨0, by omega⟩ ⟨1, by omega⟩)

theorem rooted_exit_number_one : RootedExitNumber 1 = 1 := by
  change simpleLabeledCount (finListing 1) (RootedExit ⟨0, by omega⟩ ⟨0, by omega⟩) = 1
  rw [rooted_exit_entry_count (finListing 1) ⟨0, by omega⟩, fin_listing_length, strong_root_number_one]

theorem rooted_exit_number_vertex_size (n : Nat) : (finListing (n + 2)).elements.length = n + 2 :=
  fin_listing_length _

theorem rooted_exit_number_table_formula (n : Nat) :
    (RootedExitNumber (n + 2) : Int) =
      (StrongRootNumber (n + 2) : Int) + IntPrefixSum (n + 1) (fun m =>
        (Binomial n m : Int) * (StrongRootNumber (m + 1) : Int) *
          IntPrefixSum (n + 2 - (m + 1) + 1) (fun k =>
            (RegionCoReachPointedAssemblyNumber (m + 1) (n + 2 - (m + 1)) k : Int))) := by
  let h : Fin (n + 2) := ⟨0, by omega⟩
  let exit : Fin (n + 2) := ⟨1, by omega⟩
  have different : h ≠ exit := by
    intro same
    have values := congrArg Fin.val same
    change 0 = 1 at values
    omega
  have counted := labeled_rooted_exit_table_formula h exit different
  rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at counted
  exact counted

theorem rooted_exit_number_evaluator_formula (n : Nat) :
    (RootedExitNumber (n + 2) : Int) =
      (StrongRootNumber (n + 2) : Int) + IntPrefixSum (n + 1) (fun m =>
        (Binomial n m : Int) * (StrongRootNumber (m + 1) : Int) *
          IntPrefixSum (n + 2 - (m + 1) + 1) (fun k =>
            coReachPointedAssemblyTable (reachableAssemblyTable RegionAcyclicAssemblyNumber)
              (m + 1) (n + 2 - (m + 1)) k)) := by
  have counted := rooted_exit_number_table_formula n
  simpa only [co_reach_pointed_assembly_table_exact] using counted

end ReducibleFlow.Formal

