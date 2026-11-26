module
public import BlockMassKernel

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : A → Type w}

theorem list_product_zero_member_integer {values : List Int} (zero : 0 ∈ values) : values.prod = 0 := by
  induction values with
  | nil => cases zero
  | cons n values ih =>
    rcases List.mem_cons.mp zero with same | tail
    · subst n; simp
    · simp only [List.prod_cons, ih tail, Int.mul_zero]

theorem product_map_mul_integer (labels : List A) (first second : A → Int) :
    (labels.map (fun a => first a * second a)).prod =
      (labels.map first).prod * (labels.map second).prod := by
  induction labels with
  | nil => simp
  | cons a labels ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [Int.mul_assoc, Int.mul_left_comm (second a), ← Int.mul_assoc]

theorem product_map_nat_cast (labels : List A) (weight : A → Nat) :
    (labels.map (fun a => (weight a : Int))).prod = ((labels.map weight).prod : Int) := by
  induction labels with
  | nil => rfl
  | cons a labels ih => simp only [List.map_cons, List.prod_cons, ih, Int.natCast_mul]

theorem flat_map_weight_sum_integer {C : Type w} (labels : List A)
    (rows : A → List C) (weight : C → Int) :
    ((labels.flatMap rows).map weight).sum =
      (labels.map (fun a => ((rows a).map weight).sum)).sum := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem pi_set_weight_product_integer [DecidableEq A] (weight : ∀ a, B a → Int)
    (g : ∀ a, B a) (a : A) (b : B a) {labels : List A} (fresh : a ∉ labels) :
    ((a :: labels).map (fun x => weight x (piSet g a b x))).prod =
      weight a b * (labels.map (fun x => weight x (g x))).prod := by
  rw [List.map_cons, List.prod_cons, pi_set_at]
  apply congrArg (fun p => weight a b * p)
  apply congrArg List.prod
  apply List.map_congr_left
  intro x member
  have different : x ≠ a := fun same => fresh (same ▸ member)
  rw [pi_set_other g a b x different]

theorem weighted_pi_candidates_integer [DecidableEq A] (values : ∀ a, List (B a))
    (defaultValue : ∀ a, B a) (weight : ∀ a, B a → Int)
    {labels : List A} (nodup : labels.Nodup) :
    ((piCandidates values defaultValue labels).map
      (fun g => (labels.map (fun a => weight a (g a))).prod)).sum =
      (labels.map (fun a => ((values a).map (weight a)).sum)).prod := by
  induction labels with
  | nil => simp [piCandidates]
  | cons a labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    rw [piCandidates, flat_map_weight_sum_integer]
    have rows : ∀ g : (∀ a, B a),
        (((values a).map (fun b => piSet g a b)).map
          (fun f => ((a :: labels).map (fun x => weight x (f x))).prod)).sum =
          ((values a).map (weight a)).sum * (labels.map (fun x => weight x (g x))).prod := by
      intro g
      rw [List.map_map]
      have factors : (fun b : B a => ((a :: labels).map (fun x => weight x (piSet g a b x))).prod) =
          (fun b => weight a b * (labels.map (fun x => weight x (g x))).prod) :=
        funext (fun b => pi_set_weight_product_integer weight g a b fresh)
      change ((values a).map (fun b => ((a :: labels).map (fun x => weight x (piSet g a b x))).prod)).sum = _
      rw [factors, sum_map_mul_right_integer]
    rw [show ((piCandidates values defaultValue labels).map (fun g =>
        (((values a).map (fun b => piSet g a b)).map
          (fun f => ((a :: labels).map (fun x => weight x (f x))).prod)).sum)).sum =
        ((piCandidates values defaultValue labels).map (fun g =>
          ((values a).map (weight a)).sum * (labels.map (fun x => weight x (g x))).prod)).sum
        from congrArg List.sum (List.map_congr_left (fun g _ => rows g)),
      sum_map_mul_left_integer, ih tail]
    rfl

theorem weighted_pi_sum_integer (domain : FiniteListing A) (fibers : ∀ a, FiniteListing (B a))
    (defaultValue : ∀ a, B a) (weight : ∀ a, B a → Int) :
    ((piListing domain fibers defaultValue).elements.map
      (fun f => (domain.elements.map (fun a => weight a (f a))).prod)).sum =
      (domain.elements.map (fun a => ((fibers a).elements.map (weight a)).sum)).prod := by
  classical
  exact weighted_pi_candidates_integer _ _ _ domain.nodup

theorem weighted_pi_sum_general_integer (domain : FiniteListing A) (fibers : ∀ a, FiniteListing (B a))
    (weight : ∀ a, B a → Int) :
    ((generalPiListing domain fibers).elements.map
      (fun f => (domain.elements.map (fun a => weight a (f a))).prod)).sum =
      (domain.elements.map (fun a => ((fibers a).elements.map (weight a)).sum)).prod := by
  classical
  by_cases populated : ∀ a, Nonempty (B a)
  · simp only [generalPiListing, dif_pos populated]
    exact weighted_pi_sum_integer domain fibers _ weight
  · simp only [generalPiListing, dif_neg populated, List.map_nil, List.sum_nil]
    have missing : ∃ a, ¬ Nonempty (B a) := Classical.byContradiction (fun absent =>
      populated (fun a => Classical.byContradiction (fun empty => absent ⟨a, empty⟩)))
    obtain ⟨a, empty⟩ := missing
    have emptyFiber : (fibers a).elements = [] := by
      cases same : (fibers a).elements with
      | nil => rfl
      | cons b rest => exact False.elim (empty ⟨b⟩)
    apply Eq.symm
    apply list_product_zero_member_integer
    exact List.mem_map.mpr ⟨a, domain.complete a, by rw [emptyFiber]; rfl⟩

end ReducibleFlow.Formal

