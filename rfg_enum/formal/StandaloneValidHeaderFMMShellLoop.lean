module
public import FlatMarkedWholeShapeSum
public import StandaloneEverywhereFlatStrong

@[expose] public section

/-! Actual _fmm_shellprod arithmetic loop, including signed pool shift,
first-cone skip, negative-pool and early-zero exits. Native cone/Y operands
have whole-family proofs; actual SSD cache/getter ports remain separate. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderFMMShellFactor (c : Nat) (delta : Int) (skipcone0 : Bool)
    (sufg : Nat) (cell : (Nat × Nat) × Nat) : Nat :=
  let p := (c : Int) + (sufg : Int) + delta
  if p < 0 then 0 else
    let cf := if skipcone0 = true ∧ cell.2 = 0 then 1 else (flatMarkedConeNative (1 + cell.1.1)).toNat
    cf * flatMarkedLimboNative cell.1.2 p.toNat *
      (((1 : Nat) <<< p.toNat) - (if cell.1.2 = 0 then 1 else 0))

def standaloneValidHeaderFMMShellLoop : List ((Nat × Nat) × Nat) → Nat → Int → Bool → Nat → Nat → Nat
  | [], _, _, _, _, w => w
  | cell :: rest, c, delta, skipcone0, sufg, w =>
      let p := (c : Int) + (sufg : Int) + delta
      if p < 0 then 0 else
        let next := w * standaloneValidHeaderFMMShellFactor c delta skipcone0 sufg cell
        if next = 0 then 0 else standaloneValidHeaderFMMShellLoop rest c delta skipcone0 (sufg + cell.1.2) next

def standaloneValidHeaderFMMShellProduct : List ((Nat × Nat) × Nat) → Nat → Int → Bool → Nat → Nat
  | [], _, _, _, _ => 1
  | cell :: rest, c, delta, skipcone0, sufg =>
      standaloneValidHeaderFMMShellFactor c delta skipcone0 sufg cell *
        standaloneValidHeaderFMMShellProduct rest c delta skipcone0 (sufg + cell.1.2)

theorem standalone_valid_header_fmm_shell_loop_exact (cells : List ((Nat × Nat) × Nat))
    (c : Nat) (delta : Int) (skipcone0 : Bool) (sufg w : Nat) :
    standaloneValidHeaderFMMShellLoop cells c delta skipcone0 sufg w =
      w * standaloneValidHeaderFMMShellProduct cells c delta skipcone0 sufg := by
  induction cells generalizing sufg w with
  | nil => simp [standaloneValidHeaderFMMShellLoop, standaloneValidHeaderFMMShellProduct]
  | cons cell rest ih =>
    by_cases negative : (c : Int) + (sufg : Int) + delta < 0
    · simp [standaloneValidHeaderFMMShellLoop, standaloneValidHeaderFMMShellProduct,
        standaloneValidHeaderFMMShellFactor, negative]
    · by_cases zero : w * standaloneValidHeaderFMMShellFactor c delta skipcone0 sufg cell = 0
      · simp only [standaloneValidHeaderFMMShellLoop, ite_eq_right negative,
          standaloneValidHeaderFMMShellProduct, ← Nat.mul_assoc, zero, Nat.zero_mul, ite_true]
      · simp only [standaloneValidHeaderFMMShellLoop, ite_eq_right negative, ite_eq_right zero,
          standaloneValidHeaderFMMShellProduct, ih, Nat.mul_assoc]

def standaloneValidHeaderFMMShellSource (kg : List (Nat × Nat)) (c : Nat) (delta : Int) (skipcone0 : Bool := false) : Nat :=
  standaloneValidHeaderFMMShellLoop kg.zipIdx.reverse c delta skipcone0 0 1

theorem standalone_valid_header_fmm_shell_factor_unshifted (c sufg : Nat) (cell : (Nat × Nat) × Nat) :
    standaloneValidHeaderFMMShellFactor c 0 false sufg cell =
      flatMarkedFixedCoreShellNative (1 + cell.1.1) cell.1.2 (c + sufg) := by
  have nonnegative : ¬ (c : Int) + (sufg : Int) + 0 < 0 := by omega
  simp only [standaloneValidHeaderFMMShellFactor, ite_eq_right nonnegative]
  simp [← Int.natCast_add,
    flatMarkedFixedCoreShellNative, Nat.one_shiftLeft]

def standaloneValidHeaderFMMUnrefinedProduct : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, _ => 1
  | (k, g) :: rest, c, sufg => flatMarkedFixedCoreShellNative (1 + k) g (c + sufg) *
      standaloneValidHeaderFMMUnrefinedProduct rest c (sufg + g)

theorem standalone_valid_header_fmm_shell_product_unshifted (cells : List ((Nat × Nat) × Nat)) (c sufg : Nat) :
    standaloneValidHeaderFMMShellProduct cells c 0 false sufg =
      standaloneValidHeaderFMMUnrefinedProduct (cells.map Prod.fst) c sufg := by
  induction cells generalizing sufg with
  | nil => rfl
  | cons cell rest ih =>
    rcases cell with ⟨⟨k, g⟩, i⟩
    simp only [standaloneValidHeaderFMMShellProduct, standalone_valid_header_fmm_shell_factor_unshifted,
      List.map_cons, standaloneValidHeaderFMMUnrefinedProduct, ih]

theorem standalone_valid_header_fmm_unrefined_append (first second : List (Nat × Nat)) (c sufg : Nat) :
    standaloneValidHeaderFMMUnrefinedProduct (first ++ second) c sufg =
      standaloneValidHeaderFMMUnrefinedProduct first c sufg *
        standaloneValidHeaderFMMUnrefinedProduct second c (sufg + (first.map Prod.snd).sum) := by
  induction first generalizing sufg with
  | nil => simp [standaloneValidHeaderFMMUnrefinedProduct]
  | cons pair rest ih =>
    rcases pair with ⟨k, g⟩
    simp only [List.cons_append, standaloneValidHeaderFMMUnrefinedProduct, ih, List.map_cons, List.sum_cons]
    have budget : sufg + g + (rest.map Prod.snd).sum = sufg + (g + (rest.map Prod.snd).sum) := Nat.add_assoc _ _ _
    rw [budget, Nat.mul_assoc]

theorem standalone_valid_header_fmm_reverse_shell_native (kg : List (Nat × Nat)) (c : Nat) :
    FlatStrongNumber c * standaloneValidHeaderFMMUnrefinedProduct kg.reverse c 0 =
      flatMarkedRecursiveNativeProduct kg c := by
  induction kg with
  | nil => simp [standaloneValidHeaderFMMUnrefinedProduct, flatMarkedRecursiveNativeProduct]
  | cons pair rest ih =>
    rcases pair with ⟨k, g⟩
    rw [List.reverse_cons, standalone_valid_header_fmm_unrefined_append]
    simp only [standaloneValidHeaderFMMUnrefinedProduct, List.map_reverse, List.sum_reverse,
      Nat.zero_add, Nat.mul_one, flatMarkedRecursiveNativeProduct]
    rw [← Nat.mul_assoc, ih]

theorem standalone_valid_header_fmm_shell_source_native (kg : List (Nat × Nat)) (c : Nat) :
    FlatStrongNumber c * standaloneValidHeaderFMMShellSource kg c 0 false =
      flatMarkedRecursiveNativeProduct kg c := by
  unfold standaloneValidHeaderFMMShellSource
  rw [standalone_valid_header_fmm_shell_loop_exact, Nat.one_mul,
    standalone_valid_header_fmm_shell_product_unshifted, List.map_reverse, List.zipIdx_map_fst]
  exact standalone_valid_header_fmm_reverse_shell_native kg c

/-- Written FL outer loop with the accepted literal shape/label ports and actual
flat-strong query. Cone/Y operands are native; their local source cache/getters
must still be bound before whole PROGRAM certification. -/
def standaloneValidHeaderFMMMarkedOuter (n : Nat) : Nat :=
  ((flatMarkedShapes n).map (fun shape =>
    (flatMarkedLabelsNative (n - 2) (flatMarkedLabelGroups shape.1 shape.2)).getD 0 *
      (standaloneEverywhereFlatStrongQuery shape.2 []).1.toNat *
      standaloneValidHeaderFMMShellSource shape.1 shape.2 0 false)).sum

theorem standalone_valid_header_fmm_marked_outer_native (n : Nat) :
    standaloneValidHeaderFMMMarkedOuter n = flatMarkedWholeShapeNative n := by
  unfold standaloneValidHeaderFMMMarkedOuter flatMarkedWholeShapeNative
  apply congrArg List.sum
  apply List.map_congr_left
  intro shape member
  have legal := (flat_marked_shapes_mem_iff n shape.1 shape.2).mp member
  rw [standalone_everywhere_flat_strong_source_count shape.2 legal.2.1]
  have labels : flatMarkedLabelsNative (n - 2) (flatMarkedLabelGroups shape.1 shape.2) =
      some (numericSequentialMultinomial (n - 2) (flatMarkedLabelGroups shape.1 shape.2)) := by
    unfold flatMarkedLabelsNative
    rw [flat_marked_labels_loop_exact _ _ _ (flat_marked_label_groups_budget _ _ _ legal), Nat.one_mul]
  rw [labels]
  simp only [Option.getD_some, Nat.mul_assoc, standalone_valid_header_fmm_shell_source_native]

theorem standalone_valid_header_fmm_marked_outer_WHOLE_original_count
    {V : Type u} (vertices : FiniteListing V) {h x : V} (different : x ≠ h) :
    finiteCardinality ⟨flatMarkedWholeValidGraphListing vertices h x⟩ =
      standaloneValidHeaderFMMMarkedOuter vertices.elements.length := by
  rw [standalone_valid_header_fmm_marked_outer_native]
  exact flat_marked_WHOLE_original_native_shape_sum vertices different

theorem standalone_valid_header_fmm_marked_outer_zero : standaloneValidHeaderFMMMarkedOuter 0 = 0 := by
  rw [standalone_valid_header_fmm_marked_outer_native, flat_marked_whole_shape_native_zero]

theorem standalone_valid_header_fmm_marked_outer_one : standaloneValidHeaderFMMMarkedOuter 1 = 0 := by
  rw [standalone_valid_header_fmm_marked_outer_native, flat_marked_whole_shape_native_one]

end ReducibleFlow.Formal

