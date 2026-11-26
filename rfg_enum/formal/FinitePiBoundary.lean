module
public import DAGLayers

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : A → Type w}

noncomputable def generalPiListing (domain : FiniteListing A)
    (fibers : ∀ a, FiniteListing (B a)) : FiniteListing (∀ a, B a) := by
  classical
  by_cases populated : ∀ a, Nonempty (B a)
  · exact piListing domain fibers (fun a => Classical.choice (populated a))
  · exact ⟨[], List.nodup_nil, fun f => False.elim (populated (fun a => ⟨f a⟩))⟩

theorem list_product_zero_member {values : List Nat} (zero : 0 ∈ values) : values.prod = 0 := by
  induction values with
  | nil => cases zero
  | cons n values ih =>
    rcases List.mem_cons.mp zero with same | tail
    · subst n
      simp
    · simp only [List.prod_cons, ih tail, Nat.mul_zero]

/-- Product counting remains valid when a fiber is empty; a default
choice is not a hypothesis of the combinatorial rule. -/
theorem cardinality_pi_general (domain : FiniteListing A)
    (fibers : ∀ a, Nonempty (FiniteListing (B a)))
    (finite : Nonempty (FiniteListing (∀ a, B a))) :
    finiteCardinality finite = (domain.elements.map (fun a => finiteCardinality (fibers a))).prod := by
  classical
  by_cases populated : ∀ a, Nonempty (B a)
  · exact cardinality_pi domain fibers (fun a => Classical.choice (populated a)) finite
  · have missing : ∃ a, ¬ Nonempty (B a) := Classical.byContradiction (fun absent =>
      populated (fun a => Classical.byContradiction (fun empty => absent ⟨a, empty⟩)))
    obtain ⟨a, empty⟩ := missing
    have noChoice : ∀ f : (∀ a, B a), False := fun f => empty ⟨f a⟩
    have zeroFiber : finiteCardinality (fibers a) = 0 := cardinality_empty _ (fun b => empty ⟨b⟩)
    rw [cardinality_empty finite noChoice]
    exact (list_product_zero_member (List.mem_map.mpr ⟨a, domain.complete a, zeroFiber⟩)).symm

theorem cover_tag_bits_count_general {C : Type w} (listing : FiniteListing A)
    (classes : FiniteListing C) (tag : A → C) (required : C → Prop) [DecidablePred required] :
    finiteCardinality ⟨coverTagBitsListing listing tag required⟩ =
      (classes.elements.map (fun c =>
        if required c then 2 ^ (tagFiberListing listing tag c).elements.length - 1
        else 2 ^ (tagFiberListing listing tag c).elements.length)).prod := by
  let fibers := tagBitsListing listing tag required
  let choices := generalPiListing classes fibers
  rw [cardinality_bijection _ ⟨choices⟩ splitTagBits joinTagBits
    join_split_tag_bits split_join_tag_bits,
    cardinality_pi_general classes (fun c => ⟨fibers c⟩) ⟨choices⟩]
  exact congrArg List.prod (List.map_congr_left (fun c _ => tag_bits_count listing tag required c))

end ReducibleFlow.Formal

