module
public import FlatMarkedWholeDegreeShapeSum

@[expose] public section

/-! Actual skipcone0=True reverse shell loop: omit only the first original
cone factor, retaining all limbo/pool factors and complete suffix budgets. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_fmm_shell_product_append (first second : List ((Nat × Nat) × Nat))
    (c : Nat) (delta : Int) (skip : Bool) (sufg : Nat) :
    standaloneValidHeaderFMMShellProduct (first ++ second) c delta skip sufg =
      standaloneValidHeaderFMMShellProduct first c delta skip sufg *
        standaloneValidHeaderFMMShellProduct second c delta skip
          (sufg + (first.map (fun cell => cell.1.2)).sum) := by
  induction first generalizing sufg with
  | nil => simp [standaloneValidHeaderFMMShellProduct]
  | cons cell rest ih =>
    simp only [List.cons_append, standaloneValidHeaderFMMShellProduct, ih, List.map_cons, List.sum_cons]
    rw [Nat.add_assoc, Nat.mul_assoc]

theorem standalone_valid_header_fmm_shell_product_skip_nonfirst (cells : List ((Nat × Nat) × Nat))
    (nonfirst : ∀ cell ∈ cells, cell.2 ≠ 0) (c sufg : Nat) :
    standaloneValidHeaderFMMShellProduct cells c 0 true sufg =
      standaloneValidHeaderFMMUnrefinedProduct (cells.map Prod.fst) c sufg := by
  induction cells generalizing sufg with
  | nil => rfl
  | cons cell rest ih =>
    have first := nonfirst cell List.mem_cons_self
    have later := fun next member => nonfirst next (List.mem_cons.mpr (Or.inr member))
    have factor : standaloneValidHeaderFMMShellFactor c 0 true sufg cell =
        standaloneValidHeaderFMMShellFactor c 0 false sufg cell := by
      simp [standaloneValidHeaderFMMShellFactor, first]
    rw [standaloneValidHeaderFMMShellProduct, factor,
      standalone_valid_header_fmm_shell_factor_unshifted, ih later]
    rfl

theorem standalone_valid_header_fmm_first_cone_skipped_factor (c sufg k g : Nat) :
    standaloneValidHeaderFMMShellFactor c 0 true sufg ((k, g), 0) =
      flatMarkedLimboNative g (c + sufg) * (2 ^ (c + sufg) - if g = 0 then 1 else 0) := by
  have nonnegative : ¬ (c : Int) + (sufg : Int) + 0 < 0 := by omega
  simp only [standaloneValidHeaderFMMShellFactor, ite_eq_right nonnegative]
  simp [← Int.natCast_add, Nat.one_shiftLeft]

theorem standalone_valid_header_fmm_skip_first_shell_product (k g c : Nat) (rest : List (Nat × Nat)) :
    standaloneValidHeaderFMMShellSource ((k, g) :: rest) c 0 true =
      standaloneValidHeaderFMMUnrefinedProduct rest.reverse c 0 *
        flatMarkedLimboNative g (c + (rest.map Prod.snd).sum) *
          (2 ^ (c + (rest.map Prod.snd).sum) - if g = 0 then 1 else 0) := by
  unfold standaloneValidHeaderFMMShellSource
  rw [standalone_valid_header_fmm_shell_loop_exact, Nat.one_mul, List.zipIdx_cons, List.reverse_cons,
    standalone_valid_header_fmm_shell_product_append]
  have nonfirst : ∀ cell ∈ (rest.zipIdx 1).reverse, cell.2 ≠ 0 := by
    intro cell member
    have bound := List.le_snd_of_mem_zipIdx (List.mem_reverse.mp member)
    omega
  rw [standalone_valid_header_fmm_shell_product_skip_nonfirst _ nonfirst,
    List.map_reverse, List.zipIdx_map_fst]
  have gamma : (((rest.zipIdx 1).reverse).map (fun cell => cell.1.2)).sum = (rest.map Prod.snd).sum := by
    rw [List.map_reverse, List.sum_reverse]
    have rows : (rest.zipIdx 1).map (fun cell => cell.1.2) = rest.map Prod.snd := by
      change (rest.zipIdx 1).map (Prod.snd ∘ Prod.fst) = _
      rw [← List.map_map, List.zipIdx_map_fst]
    rw [rows]
  rw [gamma]
  simp only [standaloneValidHeaderFMMShellProduct, standalone_valid_header_fmm_first_cone_skipped_factor,
    Nat.zero_add, Nat.mul_one, Nat.mul_assoc]

theorem standalone_valid_header_fmm_skip_first_degree_native (k g c j : Nat) (rest : List (Nat × Nat)) :
    FlatStrongNumber c * standaloneValidHeaderFMMShellSource ((k, g) :: rest) c 0 true *
      (flatMarkedConePortalNative (1 + k) j).toNat = flatMarkedRecursiveFirstDegreeNative k g rest c j := by
  rw [standalone_valid_header_fmm_skip_first_shell_product]
  calc
    _ = (FlatStrongNumber c * standaloneValidHeaderFMMUnrefinedProduct rest.reverse c 0) *
        (flatMarkedConePortalNative (1 + k) j).toNat * flatMarkedLimboNative g (c + (rest.map Prod.snd).sum) *
          (2 ^ (c + (rest.map Prod.snd).sum) - if g = 0 then 1 else 0) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = _ := by rw [standalone_valid_header_fmm_reverse_shell_native]; rfl

end ReducibleFlow.Formal

