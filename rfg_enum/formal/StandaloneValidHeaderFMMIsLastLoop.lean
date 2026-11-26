module
public import FlatMarkedLastConeOriginalGraphCount
public import StandaloneValidHeaderFMMShellLoop

@[expose] public section

/-! Literal Is reverse suffix-g loop, skipping the LAST cone factor.
No early-zero exit is inserted: every written source iteration executes. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderFMMIsLastFactor (c lastIndex sufg : Nat) (cell : (Nat × Nat) × Nat) : Nat :=
  let p := c + sufg
  let f := flatMarkedLimboNative cell.1.2 p * (((1 : Nat) <<< p) - (if cell.1.2 = 0 then 1 else 0))
  if cell.2 = lastIndex then f else f * (flatMarkedConeNative (1 + cell.1.1)).toNat

def standaloneValidHeaderFMMIsLastLoop : List ((Nat × Nat) × Nat) → Nat → Nat → Nat → Nat → Nat
  | [], _, _, _, w => w
  | cell :: rest, c, lastIndex, sufg, w =>
      standaloneValidHeaderFMMIsLastLoop rest c lastIndex (sufg + cell.1.2)
        (w * standaloneValidHeaderFMMIsLastFactor c lastIndex sufg cell)

def standaloneValidHeaderFMMIsLastProduct : List ((Nat × Nat) × Nat) → Nat → Nat → Nat → Nat
  | [], _, _, _ => 1
  | cell :: rest, c, lastIndex, sufg => standaloneValidHeaderFMMIsLastFactor c lastIndex sufg cell *
      standaloneValidHeaderFMMIsLastProduct rest c lastIndex (sufg + cell.1.2)

def standaloneValidHeaderFMMIsLastSource (kg : List (Nat × Nat)) (c : Nat) : Nat :=
  standaloneValidHeaderFMMIsLastLoop kg.zipIdx.reverse c (kg.length - 1) 0 1

theorem standalone_valid_header_fmm_Is_last_loop_exact (cells : List ((Nat × Nat) × Nat))
    (c lastIndex sufg w : Nat) :
    standaloneValidHeaderFMMIsLastLoop cells c lastIndex sufg w =
      w * standaloneValidHeaderFMMIsLastProduct cells c lastIndex sufg := by
  induction cells generalizing sufg w with
  | nil => simp only [standaloneValidHeaderFMMIsLastLoop,standaloneValidHeaderFMMIsLastProduct,Nat.mul_one]
  | cons cell rest ih =>
    simp only [standaloneValidHeaderFMMIsLastLoop,standaloneValidHeaderFMMIsLastProduct,ih,Nat.mul_assoc]

public theorem IsLastFactorUnskipped (c lastIndex sufg : Nat) (cell : (Nat × Nat) × Nat)
    (unskipped : cell.2 ≠ lastIndex) :
    standaloneValidHeaderFMMIsLastFactor c lastIndex sufg cell =
      flatMarkedFixedCoreShellNative (1 + cell.1.1) cell.1.2 (c + sufg) := by
  simp only [standaloneValidHeaderFMMIsLastFactor,ite_eq_right unskipped,Nat.one_shiftLeft,flatMarkedFixedCoreShellNative]
  simp only [Nat.mul_comm,Nat.mul_left_comm]

public theorem IsLastProductUnskipped (cells : List ((Nat × Nat) × Nat))
    (c lastIndex sufg : Nat) (unskipped : ∀ cell ∈ cells, cell.2 ≠ lastIndex) :
    standaloneValidHeaderFMMIsLastProduct cells c lastIndex sufg =
      standaloneValidHeaderFMMUnrefinedProduct (cells.map Prod.fst) c sufg := by
  induction cells generalizing sufg with
  | nil => rfl
  | cons cell rest ih =>
    rw [standaloneValidHeaderFMMIsLastProduct,IsLastFactorUnskipped c lastIndex sufg cell (unskipped cell (by simp)),
      ih (sufg + cell.1.2) (fun cell member => unskipped cell (by simp [member]))]
    rfl

public theorem IsLastAncestorReverse (front : List (Nat × Nat)) (k g c : Nat) :
    standaloneValidHeaderFMMUnrefinedProduct front.reverse c g = flatMarkedLastConeAncestorNative front k g c := by
  induction front with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨a,b⟩
    rw [List.reverse_cons,standalone_valid_header_fmm_unrefined_append]
    simp only [standaloneValidHeaderFMMUnrefinedProduct,List.map_reverse,List.sum_reverse,Nat.mul_one]
    have budget : c + (g + (rest.map Prod.snd).sum) = c + ((rest ++ [(k,g)]).map Prod.snd).sum := by
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
    rw [budget,ih,flatMarkedLastConeAncestorNative,Nat.mul_comm]

theorem standalone_valid_header_fmm_Is_last_reverse_suffix_native
    (front : List (Nat × Nat)) (k g c : Nat) :
    standaloneValidHeaderFMMIsLastSource (front ++ [(k,g)]) c =
      flatMarkedLastConeAncestorNative front k g c * flatMarkedLimboNative g c *
        (2 ^ c - (if g = 0 then 1 else 0)) := by
  unfold standaloneValidHeaderFMMIsLastSource
  have index : (front ++ [(k,g)]).length - 1 = front.length := by simp
  rw [index,standalone_valid_header_fmm_Is_last_loop_exact,Nat.one_mul,List.zipIdx_append,List.reverse_append]
  simp only [List.zipIdx_cons,List.zipIdx_nil,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,Nat.zero_add]
  rw [standaloneValidHeaderFMMIsLastProduct]
  have unskipped : ∀ cell ∈ front.zipIdx.reverse, cell.2 ≠ front.length := by
    intro cell member
    have bound := List.snd_lt_add_of_mem_zipIdx (List.mem_reverse.mp member)
    omega
  rw [IsLastProductUnskipped _ c front.length (0 + g) unskipped,List.map_reverse,List.zipIdx_map_fst]
  simp only [standaloneValidHeaderFMMIsLastFactor,Nat.add_zero,ite_true,Nat.zero_add,Nat.one_shiftLeft,IsLastAncestorReverse front k g c]
  simp only [Nat.mul_comm,Nat.mul_left_comm]

theorem standalone_valid_header_fmm_Is_last_literal_loop_WHOLE_original_graph_count
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (interior : 1 ≤ k)
    (shape : FlatMarkedLiteralShape vertices.elements.length (front ++ [(k,g)]) c)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : Nat → Int) :
    ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r front k g c).elements.map
      (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum =
    (((flatMarkedLabelsNative (vertices.elements.length - 3) (flatMarkedLastConeLabelGroups front k g c)).getD 0 *
      FlatStrongNumber c * standaloneValidHeaderFMMIsLastSource (front ++ [(k,g)]) c : Nat) : Int) *
      weightedTableObservation (standaloneValidHeaderFMMP2Query (1 + k) cache).1 observe := by
  rw [standalone_valid_header_fmm_last_cone_WHOLE_original_profile_graph_native_count
    vertices h x r hx hr xr front k g c interior shape cache valid observe,
    standalone_valid_header_fmm_Is_last_reverse_suffix_native]
  simp only [Int.natCast_mul]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

end ReducibleFlow.Formal

