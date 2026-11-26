module
public import FlatMarkedActualShellProfiles
public import PiCounting

@[expose] public section

/-! Literal remaining-population, depth-first FMM shape iterator. -/
namespace ReducibleFlow.Formal

/-- Tails include their terminal empty profile; the outer iterator removes
that initial empty output, just as the source starts with kg=[]. -/
def flatMarkedShapeTails (n : Nat) : List (List (Nat × Nat) × Nat) :=
  match n with
  | 0 => []
  | rem + 1 => ([], rem + 1) :: ((List.range rem).flatMap (fun k =>
      (List.range (rem - k)).flatMap (fun g =>
        (flatMarkedShapeTails (rem - k - g)).map (fun shape => ((k, g) :: shape.1, shape.2)))))
termination_by n

def flatMarkedShapes (n : Nat) : List (List (Nat × Nat) × Nat) :=
  (flatMarkedShapeTails n).filter (fun shape => !shape.1.isEmpty)

theorem flat_marked_shape_tails_mem_iff (n : Nat) (kg : List (Nat × Nat)) (c : Nat) :
    (kg, c) ∈ flatMarkedShapeTails n ↔
      0 < c ∧ n = c + (kg.map (fun pair => 1 + pair.1 + pair.2)).sum := by
  induction n using Nat.strongRecOn generalizing kg c with
  | ind n ih =>
    cases n with
    | zero =>
      rw [flatMarkedShapeTails]
      simp only [List.not_mem_nil, false_iff]
      omega
    | succ rem =>
      rw [flatMarkedShapeTails]
      simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro (base | ⟨k, kBound, g, gBound, shape, member, same⟩)
        · have empty : kg = [] := congrArg Prod.fst base
          have size : c = rem + 1 := congrArg Prod.snd base
          simp [empty, size]
        · rcases shape with ⟨rest, finalSize⟩
          cases same
          obtain ⟨positive, size⟩ := (ih (rem - k - g) (by omega) rest finalSize).mp member
          refine ⟨positive, ?_⟩
          simp only [List.map_cons, List.sum_cons]
          omega
      · rintro ⟨positive, size⟩
        cases kg with
        | nil =>
          left
          simp only [List.map_nil, List.sum_nil, Nat.add_zero] at size
          exact Prod.ext rfl size.symm
        | cons pair rest =>
          rcases pair with ⟨k, g⟩
          simp only [List.map_cons, List.sum_cons] at size
          have kBound : k < rem := by omega
          have gBound : g < rem - k := by omega
          have tailSize : rem - k - g = c + (rest.map (fun pair => 1 + pair.1 + pair.2)).sum := by omega
          exact Or.inr ⟨k, kBound, g, gBound, (rest, c),
            (ih (rem - k - g) (by omega) rest c).mpr ⟨positive, tailSize⟩, rfl⟩

theorem flat_marked_shape_tails_nodup (n : Nat) : (flatMarkedShapeTails n).Nodup := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [flatMarkedShapeTails]; exact List.nodup_nil
    | succ rem =>
      rw [flatMarkedShapeTails]
      apply List.nodup_cons.mpr
      constructor
      · intro member
        obtain ⟨k, _, row⟩ := List.mem_flatMap.mp member
        obtain ⟨g, _, row⟩ := List.mem_flatMap.mp row
        obtain ⟨shape, _, same⟩ := List.mem_map.mp row
        have impossible := congrArg Prod.fst same
        cases impossible
      · apply flatMap_nodup_on List.nodup_range
        · intro k
          apply flatMap_nodup_on List.nodup_range
          · intro g
            apply nodup_map_on (ih (rem - k - g) (by omega))
            intro a _ b _ same
            apply Prod.ext
            · exact (List.cons.inj (congrArg Prod.fst same)).2
            · have endEq := congrArg (fun pair : List (Nat × Nat) × Nat => pair.2) same
              exact endEq
          · intro g _ otherG _ different a memberA b memberB same
            obtain ⟨shapeA, _, eqA⟩ := List.mem_map.mp memberA
            obtain ⟨shapeB, _, eqB⟩ := List.mem_map.mp memberB
            have head := (List.cons.inj (congrArg Prod.fst (eqA.trans (same.trans eqB.symm)))).1
            exact different (congrArg Prod.snd head)
        · intro k _ otherK _ different a memberA b memberB same
          obtain ⟨g, _, rowA⟩ := List.mem_flatMap.mp memberA
          obtain ⟨otherG, _, rowB⟩ := List.mem_flatMap.mp memberB
          obtain ⟨shapeA, _, eqA⟩ := List.mem_map.mp rowA
          obtain ⟨shapeB, _, eqB⟩ := List.mem_map.mp rowB
          have head := (List.cons.inj (congrArg Prod.fst (eqA.trans (same.trans eqB.symm)))).1
          exact different (congrArg Prod.fst head)

theorem flat_marked_shapes_mem_iff (n : Nat) (kg : List (Nat × Nat)) (c : Nat) :
    (kg, c) ∈ flatMarkedShapes n ↔ FlatMarkedLiteralShape n kg c := by
  rw [flatMarkedShapes, List.mem_filter, flat_marked_shape_tails_mem_iff]
  cases kg <;> simp [FlatMarkedLiteralShape]

theorem flat_marked_shapes_nodup (n : Nat) : (flatMarkedShapes n).Nodup :=
  (flat_marked_shape_tails_nodup n).sublist List.filter_sublist

theorem flat_marked_actual_profile_in_shapes {V : Type u} (vertices : FiniteListing V)
    {h x : V} (graph : FlatStrongGraph V h) (different : x ≠ h) (valid : T1T2Collapse graph.val x) :
    ∃ kg c, (kg, c) ∈ flatMarkedShapes vertices.elements.length ∧
      FlatMarkedActualShellProfile V vertices h graph x c kg ∧
      flatMarkedPermittedPoolSize vertices graph.val h x = c + (kg.map Prod.snd).sum ∧
      ∀ otherC otherKg, FlatMarkedActualShellProfile V vertices h graph x otherC otherKg →
        otherC = c ∧ otherKg = kg := by
  obtain ⟨c, kg, profile, shape, pool⟩ := flat_marked_actual_complete_literal_shape vertices graph different valid
  exact ⟨kg, c, (flat_marked_shapes_mem_iff _ kg c).mpr shape, profile, pool,
    fun _ _ other => flat_marked_actual_shell_profile_unique other profile⟩

theorem flat_marked_shapes_ordered_step (rem : Nat) :
    flatMarkedShapes (rem + 1) = (List.range rem).flatMap (fun k =>
      (List.range (rem - k)).flatMap (fun g =>
        (flatMarkedShapeTails (rem - k - g)).map (fun shape => ((k, g) :: shape.1, shape.2)))) := by
  have all : ∀ xs : List (List (Nat × Nat) × Nat), xs.filter (fun _ => true) = xs := by
    intro xs
    induction xs <;> simp_all
  rw [flatMarkedShapes, flatMarkedShapeTails]
  simp [List.filter_flatMap, List.filter_map, Function.comp_def, all]

/-- Literal recursive source control flow: emit a copied nonempty prefix,
then append one pair, recurse on the remainder, and restore the prefix. -/
def flatMarkedShapeSourceRec (n : Nat) (prefixKg : List (Nat × Nat)) : List (List (Nat × Nat) × Nat) :=
  match n with
  | 0 => []
  | rem + 1 => (if prefixKg.isEmpty then [] else [(prefixKg, rem + 1)]) ++
      ((List.range rem).flatMap (fun k => (List.range (rem - k)).flatMap (fun g =>
        flatMarkedShapeSourceRec (rem - k - g) (prefixKg ++ [(k, g)]))))
termination_by n

theorem flat_marked_shape_source_rec_exact (n : Nat) (prefixKg : List (Nat × Nat)) :
    flatMarkedShapeSourceRec n prefixKg =
      if prefixKg = [] then flatMarkedShapes n else
        (flatMarkedShapeTails n).map (fun shape => (prefixKg ++ shape.1, shape.2)) := by
  induction n using Nat.strongRecOn generalizing prefixKg with
  | ind n ih =>
    cases n with
    | zero => simp [flatMarkedShapeSourceRec, flatMarkedShapes, flatMarkedShapeTails]
    | succ rem =>
      have rows : ∀ k g, flatMarkedShapeSourceRec (rem - k - g) (prefixKg ++ [(k, g)]) =
          (flatMarkedShapeTails (rem - k - g)).map (fun shape => (prefixKg ++ [(k, g)] ++ shape.1, shape.2)) := by
        intro k g
        rw [ih (rem - k - g) (by omega) (prefixKg ++ [(k, g)])]
        simp
      rw [flatMarkedShapeSourceRec]
      simp only [rows]
      cases prefixKg with
      | nil =>
        rw [ite_eq_left rfl, flat_marked_shapes_ordered_step]
        simp
      | cons pair rest =>
        rw [ite_eq_right (by intro same; cases same), flatMarkedShapeTails]
        simp [List.map_flatMap, List.map_map, Function.comp_def, List.append_assoc]

theorem flat_marked_shapes_source_port (n : Nat) :
    flatMarkedShapeSourceRec n [] = flatMarkedShapes n := by
  simpa using flat_marked_shape_source_rec_exact n []

end ReducibleFlow.Formal

