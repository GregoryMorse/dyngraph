module
public import StandaloneValidHeaderSelfcorePackedDigits
public import LevelActualCoefficientBounds

@[expose] public section

/-! Packing bounds derived from the literal physical M/Is populations.
The return cannot shoot itself; M removes the actual child-mark shot. -/
namespace ReducibleFlow.Formal
open Classical

public theorem reducedInBound {V : Type} (vertices : FiniteListing V)
    (E : V → V → Prop) (x r : V) (different : x≠r) (noLoop : ¬E r r) :
    graphInDegree vertices E r-bitValue (decide (E x r))≤vertices.elements.length-2 := by
  let rest := (vertices.elements.erase x).erase r
  have rMember : r∈vertices.elements.erase x :=
    (List.mem_erase_of_ne (Ne.symm different)).mpr (vertices.complete r)
  have order : vertices.elements.Perm (x::r::rest) :=
    (List.perm_cons_erase (vertices.complete x)).trans ((List.perm_cons_erase rMember).cons x)
  have size := order.length_eq
  have filtered := (order.filter (fun v => decide (E v r))).length_eq
  change graphInDegree vertices E r=
    selectionSize (x::r::rest) (fun v => E v r) at filtered
  have tailBound := selection_size_bound rest (fun v => E v r)
  have counted : graphInDegree vertices E r=bitValue (decide (E x r))+selectionSize rest (fun v => E v r) := by
    refine filtered.trans ?_
    by_cases shot : E x r <;> simp [selectionSize,shot,noLoop,bitValue,Nat.add_comm]
  simp only [List.length_cons] at size
  rw [counted]
  omega

theorem standalone_valid_header_selfcore_M_physical_source_q_budget
    {V : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length=s+3)
    (h x r : V) (hr : h≠r) (xr : x≠r) (graph : FlatMarkedWholeIsGraph V h x r) :
    (flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r).1≤s+1 := by
  have noLoop : ¬graph.val.val.val r r := by
    intro edge
    exact hr (graph.property.1 r edge).symm
  have bound := reducedInBound vertices graph.val.val.val x r xr noLoop
  rw [size] at bound
  exact bound

theorem standalone_valid_header_selfcore_Is_physical_FULL_Q_budget
    {V : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length=s+2)
    (h x r : V) (hr : h≠r) (graph : FlatMarkedWholeIsGraph V h x r) :
    graphInDegree vertices graph.val.val.val r≤s+1 := by
  have bound := level_selection_excludes_point_bound vertices r (fun v => graph.val.val.val v r)
    (fun v edge same => by subst v; exact hr (graph.property.1 r edge).symm)
  rw [size] at bound
  exact bound

public theorem sumsBound (levels : List (Nat × Nat)) (bounded : ∀ level∈levels,level.1≤level.2) :
    (levels.map Prod.fst).sum≤(levels.map Prod.snd).sum := by
  induction levels with
  | nil => exact Nat.le_refl 0
  | cons head rest ih =>
    have first := bounded head List.mem_cons_self
    have tail := ih (fun level member => bounded level (List.mem_cons_of_mem _ member))
    simp only [List.map_cons,List.sum_cons]
    omega

theorem standalone_valid_header_selfcore_exact_composition_caller_budget
    (n rootSize : Nat) (levels : List (Nat × Nat)) (rootPositive : 0<rootSize)
    (composition : rootSize+(levels.map Prod.snd).sum=n)
    (physicalBounds : ∀ level∈levels,level.1≤level.2) :
    (levels.map Prod.fst).sum<n ∧ (levels.map Prod.fst).sum<n+1 := by
  have bound := sumsBound levels physicalBounds
  constructor <;> omega

theorem standalone_valid_header_selfcore_exact_composition_no_carry_decode
    (n rootSize : Nat) (levels : List (Nat × Nat)) (first second : List Nat) (rootPositive : 0<rootSize)
    (composition : rootSize+(levels.map Prod.snd).sum=n)
    (physicalBounds : ∀ level∈levels,level.1≤level.2)
    (same : first.length=second.length) (prefixMass : first.sum+second.sum≤(levels.map Prod.fst).sum) :
    standaloneValidHeaderSelfcoreDecode (n+1) first.length
      (standaloneValidHeaderSelfcoreDigits (n+1) first+standaloneValidHeaderSelfcoreDigits (n+1) second)=
        List.zipWith (·+·) first second := by
  have budget := (standalone_valid_header_selfcore_exact_composition_caller_budget
    n rootSize levels rootPositive composition physicalBounds).2
  exact standalone_valid_header_selfcore_packed_add_no_carry_decode (n+1) first second same (by omega)

theorem standalone_valid_header_selfcore_FS_subset_q_budget
    {V : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length=s+1)
    (selected : V → Prop) : selectionSize vertices.elements selected≤s+1 := by
  have bound := selection_size_bound vertices.elements selected
  rw [size] at bound
  exact bound

end ReducibleFlow.Formal

