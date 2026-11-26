module
public import StandaloneValidHeaderFMMIsLastLoop
public import FlatMarkedLastConeFirstDegreeRecursiveCount

@[expose] public section

/-! Literal M reverse suffix loop: skip BOTH endpoint cones and execute every iteration. -/
namespace ReducibleFlow.Formal
open Classical

def standaloneValidHeaderFMMMLastFactor (c lastIndex sufg : Nat) (cell : (Nat × Nat) × Nat) : Nat :=
  let p := c + sufg
  let f := flatMarkedLimboNative cell.1.2 p * (((1 : Nat) <<< p) - (if cell.1.2 = 0 then 1 else 0))
  if cell.2 = lastIndex ∨ cell.2 = 0 then f else f * (flatMarkedConeNative (1 + cell.1.1)).toNat

def standaloneValidHeaderFMMMLastLoop : List ((Nat × Nat) × Nat) → Nat → Nat → Nat → Nat → Nat
  | [], _, _, _, w => w
  | cell :: rest, c, lastIndex, sufg, w =>
      standaloneValidHeaderFMMMLastLoop rest c lastIndex (sufg + cell.1.2)
        (w * standaloneValidHeaderFMMMLastFactor c lastIndex sufg cell)

def standaloneValidHeaderFMMMLastProduct : List ((Nat × Nat) × Nat) → Nat → Nat → Nat → Nat
  | [], _, _, _ => 1
  | cell :: rest, c, lastIndex, sufg => standaloneValidHeaderFMMMLastFactor c lastIndex sufg cell *
      standaloneValidHeaderFMMMLastProduct rest c lastIndex (sufg + cell.1.2)

def standaloneValidHeaderFMMMLastSource (kg : List (Nat × Nat)) (c : Nat) : Nat :=
  standaloneValidHeaderFMMMLastLoop kg.zipIdx.reverse c (kg.length - 1) 0 1

theorem standalone_valid_header_fmm_M_last_loop_exact (cells : List ((Nat × Nat) × Nat))
    (c lastIndex sufg w : Nat) :
    standaloneValidHeaderFMMMLastLoop cells c lastIndex sufg w =
      w * standaloneValidHeaderFMMMLastProduct cells c lastIndex sufg := by
  induction cells generalizing sufg w with
  | nil => simp only [standaloneValidHeaderFMMMLastLoop,standaloneValidHeaderFMMMLastProduct,Nat.mul_one]
  | cons cell rest ih =>
    simp only [standaloneValidHeaderFMMMLastLoop,standaloneValidHeaderFMMMLastProduct,ih,Nat.mul_assoc]

public theorem MLastFactorUnskipped (c lastIndex sufg : Nat) (cell : (Nat × Nat) × Nat)
    (unskipped : ¬ (cell.2 = lastIndex ∨ cell.2 = 0)) :
    standaloneValidHeaderFMMMLastFactor c lastIndex sufg cell =
      flatMarkedFixedCoreShellNative (1 + cell.1.1) cell.1.2 (c + sufg) := by
  simp only [standaloneValidHeaderFMMMLastFactor,ite_eq_right unskipped,Nat.one_shiftLeft,flatMarkedFixedCoreShellNative]
  simp only [Nat.mul_comm,Nat.mul_left_comm]

public theorem MLastProductUnskipped (cells : List ((Nat × Nat) × Nat))
    (c lastIndex sufg : Nat) (unskipped : ∀ cell ∈ cells, ¬ (cell.2 = lastIndex ∨ cell.2 = 0)) :
    standaloneValidHeaderFMMMLastProduct cells c lastIndex sufg =
      standaloneValidHeaderFMMUnrefinedProduct (cells.map Prod.fst) c sufg := by
  induction cells generalizing sufg with
  | nil => rfl
  | cons cell rest ih =>
    rw [standaloneValidHeaderFMMMLastProduct,MLastFactorUnskipped c lastIndex sufg cell (unskipped cell (by simp)),
      ih (sufg + cell.1.2) (fun cell member => unskipped cell (by simp [member]))]
    rfl

public theorem MLastAncestorReverse (front : List (Nat × Nat)) (k g c : Nat) :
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

public theorem MLastProductAppend (first second : List ((Nat × Nat) × Nat)) (c lastIndex sufg : Nat) :
    standaloneValidHeaderFMMMLastProduct (first++second) c lastIndex sufg =
      standaloneValidHeaderFMMMLastProduct first c lastIndex sufg *
        standaloneValidHeaderFMMMLastProduct second c lastIndex (sufg+(first.map (fun cell => cell.1.2)).sum) := by
  induction first generalizing sufg with
  | nil => simp only [List.nil_append,standaloneValidHeaderFMMMLastProduct,List.map_nil,List.sum_nil,Nat.add_zero,Nat.one_mul]
  | cons cell rest ih =>
    rw [List.cons_append,standaloneValidHeaderFMMMLastProduct,ih,standaloneValidHeaderFMMMLastProduct]
    simp only [List.map_cons,List.sum_cons,Nat.add_assoc,Nat.mul_assoc]

theorem standalone_valid_header_fmm_M_last_reverse_skip_BOTH_native
    (a b : Nat) (rest : List (Nat × Nat)) (k g c : Nat) :
    standaloneValidHeaderFMMMLastSource ((a,b)::(rest++[(k,g)])) c =
      flatMarkedLimboNative b (c+((rest++[(k,g)]).map Prod.snd).sum) *
        (2^(c+((rest++[(k,g)]).map Prod.snd).sum)-if b=0 then 1 else 0) *
          flatMarkedLastConeAncestorNative rest k g c * flatMarkedLimboNative g c *
            (2^c-if g=0 then 1 else 0) := by
  unfold standaloneValidHeaderFMMMLastSource
  have index : ((a,b)::(rest++[(k,g)])).length-1 = rest.length+1 := by simp
  rw [index,standalone_valid_header_fmm_M_last_loop_exact,Nat.one_mul,List.zipIdx_cons,List.reverse_cons,MLastProductAppend]
  have shifted : (rest++[(k,g)]).zipIdx 1 = rest.zipIdx 1 ++ [((k,g),rest.length+1)] := by
    rw [List.zipIdx_append]
    simp only [List.zipIdx_cons,List.zipIdx_nil,Nat.add_comm]
  rw [shifted,List.reverse_append]
  simp only [List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append]
  rw [standaloneValidHeaderFMMMLastProduct]
  have unskipped : ∀ cell ∈ (rest.zipIdx 1).reverse, ¬ (cell.2=rest.length+1 ∨ cell.2=0) := by
    intro cell member
    have bound := List.snd_lt_add_of_mem_zipIdx (List.mem_reverse.mp member)
    have lower := List.le_snd_of_mem_zipIdx (List.mem_reverse.mp member)
    omega
  rw [MLastProductUnskipped _ c (rest.length+1) (0+g) unskipped,List.map_reverse,List.zipIdx_map_fst]
  have suffix : ((((k,g),rest.length+1)::(rest.zipIdx 1).reverse).map (fun cell => cell.1.2)).sum =
      ((rest++[(k,g)]).map Prod.snd).sum := by
    have mapped : ((rest.zipIdx 1).map (fun cell => cell.1.2)) =
        ((rest.zipIdx 1).map Prod.fst).map Prod.snd := by
      rw [List.map_map]
      rfl
    simp only [List.map_cons,List.sum_cons,List.map_reverse,List.sum_reverse]
    rw [mapped,List.zipIdx_map_fst]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact Nat.add_comm _ _
  rw [suffix]
  simp only [standaloneValidHeaderFMMMLastProduct,standaloneValidHeaderFMMMLastFactor,
    Nat.add_zero,Nat.zero_add,true_or,or_true,ite_true,Nat.one_shiftLeft,Nat.mul_one,MLastAncestorReverse rest k g c]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem standalone_valid_header_fmm_M_last_skip_BOTH_loop_WHOLE_recursive_graph_count
    (a b : Nat) (rest : List (Nat × Nat)) (k g c t : Nat) (positive : 0 < c) (interior : 1 ≤ k)
    {V Other : Type} (vertices : FiniteListing V) (h r : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups (((a,b)::rest) ++ [(k,g)]) c))
    (tagged : allocation.tag r = some (3 * ((a,b)::rest).length + 1))
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : Nat → Int) :
    ((flatMarkedRecursiveCodeListing (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).elements.map (fun code =>
      if selectionSize vertices.elements (fun v =>
          ((flatMarkedRecursiveFrameInterpreter (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).assemble code).val
            (flatMarkedRecursiveFrameInterpreter (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).mark v)=t then
        if (∀ dest, ((flatMarkedRecursiveFrameInterpreter (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).assemble code).val r dest → dest = h) ∧
          Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).assemble code).val
            (fun v => v ≠ r)) then
        observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).assemble code).val r)
        else 0
      else 0)).sum =
    ((FlatStrongNumber c * standaloneValidHeaderFMMMLastSource ((a,b)::(rest++[(k,g)])) c *
      (flatMarkedConePortalNative (1+a) t).toNat : Nat) : Int) *
        weightedTableObservation (standaloneValidHeaderFMMP2Query (1+k) cache).1 observe := by
  rw [standalone_valid_header_fmm_actual_last_cone_FIRST_degree_WHOLE_recursive_saved_native_count
    a b rest k g c t positive interior vertices h r allocation tagged cache valid observe,
    standalone_valid_header_fmm_M_last_reverse_skip_BOTH_native]
  simp only [Int.natCast_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

end ReducibleFlow.Formal

