module
public import PrueferWordSums
public import FinitePiBoundary

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : A → Type w}

theorem pi_set_weight_product [DecidableEq A] (weight : ∀ a, B a → Nat)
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

theorem weighted_pi_candidates [DecidableEq A] (values : ∀ a, List (B a))
    (defaultValue : ∀ a, B a) (weight : ∀ a, B a → Nat)
    {labels : List A} (nodup : labels.Nodup) :
    ((piCandidates values defaultValue labels).map
      (fun g => (labels.map (fun a => weight a (g a))).prod)).sum =
      (labels.map (fun a => ((values a).map (weight a)).sum)).prod := by
  induction labels with
  | nil => simp [piCandidates]
  | cons a labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    rw [piCandidates, flat_map_weight_sum]
    have rows : ∀ g : (∀ a, B a),
        (((values a).map (fun b => piSet g a b)).map
          (fun f => ((a :: labels).map (fun x => weight x (f x))).prod)).sum =
          ((values a).map (weight a)).sum * (labels.map (fun x => weight x (g x))).prod := by
      intro g
      rw [List.map_map]
      have factors : (fun b : B a => ((a :: labels).map (fun x => weight x (piSet g a b x))).prod) =
          (fun b => weight a b * (labels.map (fun x => weight x (g x))).prod) :=
        funext (fun b => pi_set_weight_product weight g a b fresh)
      change ((values a).map (fun b => ((a :: labels).map (fun x => weight x (piSet g a b x))).prod)).sum = _
      rw [factors, sum_map_mul_right_nat]
    rw [show ((piCandidates values defaultValue labels).map (fun g =>
        (((values a).map (fun b => piSet g a b)).map
          (fun f => ((a :: labels).map (fun x => weight x (f x))).prod)).sum)).sum =
        ((piCandidates values defaultValue labels).map (fun g =>
          ((values a).map (weight a)).sum * (labels.map (fun x => weight x (g x))).prod)).sum
        from congrArg List.sum (List.map_congr_left (fun g _ => rows g)),
      sum_map_mul_left_nat, ih tail]
    rfl

theorem weighted_pi_sum (domain : FiniteListing A) (fibers : ∀ a, FiniteListing (B a))
    (defaultValue : ∀ a, B a) (weight : ∀ a, B a → Nat) :
    ((piListing domain fibers defaultValue).elements.map
      (fun f => (domain.elements.map (fun a => weight a (f a))).prod)).sum =
      (domain.elements.map (fun a => ((fibers a).elements.map (weight a)).sum)).prod := by
  classical
  exact weighted_pi_candidates _ _ _ domain.nodup

theorem weighted_pi_sum_general (domain : FiniteListing A) (fibers : ∀ a, FiniteListing (B a))
    (weight : ∀ a, B a → Nat) :
    ((generalPiListing domain fibers).elements.map
      (fun f => (domain.elements.map (fun a => weight a (f a))).prod)).sum =
      (domain.elements.map (fun a => ((fibers a).elements.map (weight a)).sum)).prod := by
  classical
  by_cases populated : ∀ a, Nonempty (B a)
  · simp only [generalPiListing, dif_pos populated]
    exact weighted_pi_sum domain fibers _ weight
  · simp only [generalPiListing, dif_neg populated, List.map_nil, List.sum_nil]
    have missing : ∃ a, ¬ Nonempty (B a) := Classical.byContradiction (fun absent =>
      populated (fun a => Classical.byContradiction (fun empty => absent ⟨a, empty⟩)))
    obtain ⟨a, empty⟩ := missing
    have emptyFiber : (fibers a).elements = [] := by
      cases same : (fibers a).elements with
      | nil => rfl
      | cons b rest => exact False.elim (empty ⟨b⟩)
    apply Eq.symm
    apply list_product_zero_member
    exact List.mem_map.mpr ⟨a, domain.complete a, by rw [emptyFiber]; rfl⟩

end ReducibleFlow.Formal

