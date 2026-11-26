module
public import InverseForestBijection
public import EdgeSlots
public import WeightedRelabeling

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w} {V : Type u}

theorem product_map_ones (labels : List A) : (labels.map (fun _ => (1 : Nat))).prod = 1 := by
  induction labels with
  | nil => rfl
  | cons _ labels ih => simp only [List.map_cons, List.prod_cons, ih, Nat.one_mul]

theorem product_map_mul (labels : List A) (first second : A → Nat) :
    (labels.map (fun a => first a * second a)).prod =
      (labels.map first).prod * (labels.map second).prod := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem product_map_exchange (first : List A) (second : List B) (weight : A → B → Nat) :
    (first.map (fun a => (second.map (weight a)).prod)).prod =
      (second.map (fun b => (first.map (fun a => weight a b)).prod)).prod := by
  induction first with
  | nil => simp only [List.map_nil, List.prod_nil, product_map_ones]
  | cons a first ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [product_map_mul, ih]

theorem product_map_single [DecidableEq A] {labels : List A} (nodup : labels.Nodup)
    (a : A) (member : a ∈ labels) (weight : Nat) :
    (labels.map (fun b => if b = a then weight else 1)).prod = weight := by
  induction labels with
  | nil => cases member
  | cons b labels ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
      by_cases same : b = a
      · subst b
        have neutral : (labels.map (fun b => if b = a then weight else 1)) = labels.map (fun _ => 1) := by
          apply List.map_congr_left
          intro b hb
          have different : b ≠ a := fun same => fresh (same ▸ hb)
          exact if_neg different
        simp only [List.map_cons, List.prod_cons, ↓reduceIte, neutral, product_map_ones, Nat.mul_one]
      · have remaining : a ∈ labels := (List.mem_cons.mp member).resolve_left (Ne.symm same)
        simp only [List.map_cons, List.prod_cons, if_neg same, Nat.one_mul]
        exact ih tail remaining

theorem product_map_indicator_power [DecidableEq B] (labels : List A) (tag : A → B) (b : B) (weight : Nat) :
    (labels.map (fun a => if tag a = b then weight else 1)).prod =
      weight ^ (labels.filter (fun a => decide (tag a = b))).length := by
  induction labels with
  | nil => simp
  | cons a labels ih =>
      by_cases same : tag a = b
      · simp [same, ih, Nat.pow_succ, Nat.mul_comm]
      · simp [same, ih]

theorem product_group_by_tag [DecidableEq B] (population : List A) (tags : FiniteListing B)
    (tag : A → B) (weight : B → Nat) :
    (population.map (fun a => weight (tag a))).prod =
      (tags.elements.map (fun b => weight b ^
        (population.filter (fun a => decide (tag a = b))).length)).prod := by
  have pointwise : ∀ a, weight (tag a) =
      (tags.elements.map (fun b => if tag a = b then weight b else 1)).prod := by
    intro a
    have same : (tags.elements.map (fun b => if tag a = b then weight b else 1)) =
        tags.elements.map (fun b => if b = tag a then weight (tag a) else 1) := by
      apply List.map_congr_left
      intro b _
      by_cases equal : tag a = b
      · subst b
        simp
      · simp [equal, Ne.symm equal]
    rw [same]
    exact (product_map_single tags.nodup _ (tags.complete _) _).symm
  calc
    (population.map (fun a => weight (tag a))).prod =
        (population.map (fun a => (tags.elements.map (fun b => if tag a = b then weight b else 1)).prod)).prod :=
      congrArg List.prod (List.map_congr_left (fun a _ => pointwise a))
    _ = (tags.elements.map (fun b => (population.map (fun a => if tag a = b then weight b else 1)).prod)).prod :=
      product_map_exchange _ _ _
    _ = _ := congrArg List.prod (List.map_congr_left (fun _ _ => product_map_indicator_power _ _ _ _))

noncomputable def graphOutDegree (vertices : FiniteListing V) (E : V → V → Prop) (v : V) : Nat := by
  classical
  exact ((edgeListing vertices E).elements.filter (fun edge => decide (edge.val.1 = v))).length

/-- The paper's product of source capacities raised to actual outdegrees. -/
noncomputable def graphMassWeight (vertices : FiniteListing V) (capacity : V → Nat) (E : V → V → Prop) : Nat :=
  (vertices.elements.map (fun v => capacity v ^ graphOutDegree vertices E v)).prod

noncomputable def graphEdgeWeight (vertices : FiniteListing V) (capacity : V → Nat) (E : V → V → Prop) : Nat :=
  ((edgeListing vertices E).elements.map (fun edge => capacity edge.val.1)).prod

theorem graph_mass_weight_edges (vertices : FiniteListing V) (capacity : V → Nat) (E : V → V → Prop) :
    graphMassWeight vertices capacity E = graphEdgeWeight vertices capacity E := by
  classical
  exact (product_group_by_tag (edgeListing vertices E).elements vertices (fun edge => edge.val.1) capacity).symm

end ReducibleFlow.Formal

