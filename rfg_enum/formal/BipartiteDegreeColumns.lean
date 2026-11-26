module
public import IntegerSourceSubsetWeights

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {R : Type u} {T : Type w}

open Classical

theorem bipartite_integer_product_ones (labels : List R) :
    (labels.map (fun _ => (1 : Int))).prod = 1 := by
  induction labels with
  | nil => rfl
  | cons r labels ih => simp only [List.map_cons, List.prod_cons, ih, Int.one_mul]

theorem bipartite_integer_product_exchange (rows : List R) (targets : List T) (weight : R → T → Int) :
    (rows.map (fun r => (targets.map (weight r)).prod)).prod =
      (targets.map (fun t => (rows.map (fun r => weight r t)).prod)).prod := by
  induction rows with
  | nil => simp only [List.map_nil, List.prod_nil, bipartite_integer_product_ones]
  | cons r rows ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [product_map_mul_integer, ih]

theorem bipartite_integer_selected_power (labels : List T) (selected : T → Prop) (weight : Int) :
    (labels.map (fun t => if selected t then weight else 1)).prod = weight ^ selectionSize labels selected := by
  induction labels with
  | nil => simp [selectionSize]
  | cons t labels ih =>
    by_cases hit : selected t <;> simp [selectionSize, hit, ih, Int.pow_succ, Int.mul_comm]

noncomputable def bipartiteColumnWeight (rows : FiniteListing R) (edges : R → T → Prop)
    (weights : R → Int) (t : T) : Int :=
  sourceSubsetIntegerWeight rows.elements weights (fun r => edges r t)

theorem bipartite_degree_column_weight (rows : FiniteListing R) (targets : FiniteListing T)
    (edges : R → T → Prop) (weights : R → Int) :
    bipartiteDegreeWeight rows targets edges weights =
      (targets.elements.map (bipartiteColumnWeight rows edges weights)).prod := by
  unfold bipartiteDegreeWeight bipartiteOutDegree
  have factors : (fun r => weights r ^ selectionSize targets.elements (edges r)) =
      (fun r => (targets.elements.map (fun t => if edges r t then weights r else 1)).prod) :=
    funext (fun r => (bipartite_integer_selected_power targets.elements (edges r) (weights r)).symm)
  rw [factors, bipartite_integer_product_exchange]
  rfl

end ReducibleFlow.Formal

