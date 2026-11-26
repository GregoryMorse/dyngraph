module

public import Init

public section

/-! Exact short-circuit traces for the nested all/any loop. Each retained
pair represents one actual predicate call. Traces preserve list ordering
and multiplicity, including the first unsuccessful row. -/

set_option autoImplicit false
namespace LNF
universe u v
variable {V : Type u} {W : Type v}

@[expose] def anyTestTrace (test : V → W → Bool) (node : V) : List W → List (V × W) × Bool
  | [] => ([], false)
  | seed :: rest =>
    if test node seed then ([(node, seed)], true)
    else
      let tail := anyTestTrace test node rest
      ((node, seed) :: tail.1, tail.2)

@[expose] def allAnyTrace (test : V → W → Bool) : List V → List W → List (V × W) × Bool
  | [], _ => ([], true)
  | node :: rest, seeds =>
    let row := anyTestTrace test node seeds
    if row.2 then
      let tail := allAnyTrace test rest seeds
      (row.1 ++ tail.1, tail.2)
    else (row.1, false)

def testGrid (nodes : List V) (seeds : List W) : List (V × W) :=
  nodes.flatMap (fun node => seeds.map (fun seed => (node, seed)))

theorem anyTestTrace_result (test : V → W → Bool) (node : V) (seeds : List W) :
    (anyTestTrace test node seeds).2 = seeds.any (test node) := by
  induction seeds with
  | nil => rfl
  | cons seed rest ih =>
    rw [anyTestTrace, List.any_cons]
    by_cases passed : test node seed = true
    · simp only [passed, ite_true, Bool.true_or]
    · have failed := Bool.eq_false_iff.mpr passed
      simpa only [failed, Bool.false_eq_true, ite_false, Bool.false_or] using ih

theorem allAnyTrace_result (test : V → W → Bool) (nodes : List V) (seeds : List W) :
    (allAnyTrace test nodes seeds).2 = nodes.all (fun node => seeds.any (test node)) := by
  induction nodes with
  | nil => rfl
  | cons node rest ih =>
    rw [allAnyTrace, List.all_cons]
    dsimp only
    rw [anyTestTrace_result]
    by_cases passed : seeds.any (test node) = true
    · simpa only [passed, ite_true, Bool.true_and] using ih
    · have failed := Bool.eq_false_iff.mpr passed
      simp only [failed, Bool.false_eq_true, ite_false, Bool.false_and]

theorem anyTestTrace_sublist (test : V → W → Bool) (node : V) (seeds : List W) :
    (anyTestTrace test node seeds).1.Sublist (seeds.map (fun seed => (node, seed))) := by
  induction seeds with
  | nil => exact List.Sublist.refl []
  | cons seed rest ih =>
    rw [anyTestTrace, List.map_cons]
    by_cases passed : test node seed = true
    · simp only [if_pos passed]
      exact List.Sublist.cons_cons (node, seed) (List.nil_sublist _)
    · simp only [if_neg passed]
      exact List.Sublist.cons_cons (node, seed) ih

theorem allAnyTrace_sublist_grid (test : V → W → Bool) (nodes : List V) (seeds : List W) :
    (allAnyTrace test nodes seeds).1.Sublist (testGrid nodes seeds) := by
  induction nodes with
  | nil => exact List.Sublist.refl []
  | cons node rest ih =>
    rw [allAnyTrace, testGrid, List.flatMap_cons]
    dsimp only
    by_cases passed : (anyTestTrace test node seeds).2 = true
    · simp only [if_pos passed]
      exact (anyTestTrace_sublist test node seeds).append ih
    · simp only [if_neg passed]
      simpa only [List.append_nil, testGrid] using
        (anyTestTrace_sublist test node seeds).append (List.nil_sublist (testGrid rest seeds))

theorem testGrid_length (nodes : List V) (seeds : List W) :
    (testGrid nodes seeds).length = nodes.length * seeds.length := by
  induction nodes with
  | nil => simp only [testGrid, List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons node rest ih =>
    rw [testGrid, List.flatMap_cons, List.length_append, List.length_map]
    change seeds.length + (testGrid rest seeds).length = (rest.length + 1) * seeds.length
    rw [ih, Nat.add_mul, Nat.one_mul]
    omega

theorem allAnyTrace_pair_count_le (test : V → W → Bool) (nodes : List V) (seeds : List W) :
    (allAnyTrace test nodes seeds).1.length ≤ nodes.length * seeds.length := by
  have bound := (allAnyTrace_sublist_grid test nodes seeds).length_le
  rwa [testGrid_length] at bound

end LNF
