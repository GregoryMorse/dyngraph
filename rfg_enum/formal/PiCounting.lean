module
public import FunctionCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : A → Type w}

theorem flatMap_nodup_on {C : Type w} {xs : List A} {rows : A → List C}
    (nodup : xs.Nodup) (rowNodup : ∀ a, (rows a).Nodup)
    (disjoint : ∀ a, a ∈ xs → ∀ b, b ∈ xs → a ≠ b →
      ∀ x, x ∈ rows a → ∀ y, y ∈ rows b → x ≠ y) :
    (xs.flatMap rows).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    apply List.nodup_append.mpr
    refine ⟨rowNodup a, ih tail (fun b hb c hc =>
      disjoint b (List.mem_cons.mpr (Or.inr hb)) c (List.mem_cons.mpr (Or.inr hc))), ?_⟩
    intro x hx y hy same
    obtain ⟨b, hb, row⟩ := List.mem_flatMap.mp hy
    exact disjoint a (List.mem_cons_self) b (List.mem_cons.mpr (Or.inr hb))
      (fun equal => fresh (equal ▸ hb)) x hx y row same

def piSet [DecidableEq A] (g : ∀ a, B a) (a : A) (b : B a) (x : A) : B x :=
  if same : x = a then same.symm ▸ b else g x

theorem pi_set_at [DecidableEq A] (g : ∀ a, B a) (a : A) (b : B a) : piSet g a b a = b := by
  simp [piSet]

theorem pi_set_other [DecidableEq A] (g : ∀ a, B a) (a : A) (b : B a) (x : A)
    (different : x ≠ a) : piSet g a b x = g x := by
  simp [piSet, different]

def piCandidates [DecidableEq A] (values : ∀ a, List (B a)) (defaultValue : ∀ a, B a) :
    List A → List (∀ a, B a)
  | [] => [defaultValue]
  | a :: xs => (piCandidates values defaultValue xs).flatMap
      (fun g => (values a).map (fun b => piSet g a b))

theorem piCandidates_cover [DecidableEq A] (values : ∀ a, List (B a))
    (defaultValue : ∀ a, B a) (complete : ∀ a b, b ∈ values a) (xs : List A) (f : ∀ a, B a) :
    ∃ g, g ∈ piCandidates values defaultValue xs ∧ ∀ a, a ∈ xs → g a = f a := by
  induction xs with
  | nil => exact ⟨defaultValue, by simp [piCandidates], by simp⟩
  | cons a xs ih =>
    obtain ⟨g, member, agrees⟩ := ih
    refine ⟨piSet g a (f a), List.mem_flatMap.mpr ⟨g, member,
      List.mem_map.mpr ⟨f a, complete a (f a), rfl⟩⟩, ?_⟩
    intro x hx
    by_cases same : x = a
    · subst x
      exact pi_set_at _ _ _
    · exact (pi_set_other _ _ _ _ same).trans
        (agrees x ((List.mem_cons.mp hx).resolve_left same))

theorem piCandidates_outside [DecidableEq A] {values : ∀ a, List (B a)}
    {defaultValue : ∀ a, B a} {xs : List A} {g : ∀ a, B a}
    (member : g ∈ piCandidates values defaultValue xs) {x : A} (outside : x ∉ xs) :
    g x = defaultValue x := by
  induction xs generalizing g with
  | nil =>
    have same := List.mem_singleton.mp member
    exact congrFun same x
  | cons a xs ih =>
    obtain ⟨previous, previousMem, row⟩ := List.mem_flatMap.mp member
    obtain ⟨b, _, equality⟩ := List.mem_map.mp row
    subst g
    have different : x ≠ a := fun same => outside (List.mem_cons.mpr (Or.inl same))
    exact (pi_set_other previous a b x different).trans
      (ih previousMem (fun hx => outside (List.mem_cons.mpr (Or.inr hx))))

theorem piCandidates_nodup [DecidableEq A] (values : ∀ a, List (B a)) (defaultValue : ∀ a, B a)
    {xs : List A} (nodup : xs.Nodup) (rowNodup : ∀ a, (values a).Nodup) :
    (piCandidates values defaultValue xs).Nodup := by
  induction xs with
  | nil => simp [piCandidates]
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    apply flatMap_nodup_on (ih tail)
    · intro g
      apply nodup_map_on (rowNodup a)
      intro b _ c _ same
      have atA := congrFun same a
      simpa only [pi_set_at] using atA
    · intro g hg k hk distinct x hx y hy same
      obtain ⟨b, _, bEq⟩ := List.mem_map.mp hx
      obtain ⟨c, _, cEq⟩ := List.mem_map.mp hy
      have updatedEq : piSet g a b = piSet k a c := bEq.trans (same.trans cEq.symm)
      apply distinct
      funext v
      by_cases sameVertex : v = a
      · subst v
        exact (piCandidates_outside hg fresh).trans (piCandidates_outside hk fresh).symm
      · have atV := congrFun updatedEq v
        simpa only [pi_set_other g a b v sameVertex, pi_set_other k a c v sameVertex] using atV

theorem flatMap_constant_row_length {C : Type w} (xs : List A) (rows : A → List C) (size : Nat)
    (sizes : ∀ a, (rows a).length = size) : (xs.flatMap rows).length = xs.length * size := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, sizes, ih, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

theorem piCandidates_length [DecidableEq A] (values : ∀ a, List (B a))
    (defaultValue : ∀ a, B a) (xs : List A) :
    (piCandidates values defaultValue xs).length = (xs.map (fun a => (values a).length)).prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [piCandidates, flatMap_constant_row_length _
      (fun g => (values a).map (fun b => piSet g a b)) (values a).length
      (fun g => List.length_map (fun b => piSet g a b)), ih]
    simp only [List.map_cons, List.prod_cons, Nat.mul_comm]

noncomputable def piListing (domain : FiniteListing A) (fibers : ∀ a, FiniteListing (B a))
    (defaultValue : ∀ a, B a) : FiniteListing (∀ a, B a) := by
  classical
  exact {
    elements := piCandidates (fun a => (fibers a).elements) defaultValue domain.elements
    nodup := piCandidates_nodup _ _ domain.nodup (fun a => (fibers a).nodup)
    complete := by
      intro f
      obtain ⟨g, member, agrees⟩ := piCandidates_cover (fun a => (fibers a).elements)
        defaultValue (fun a => (fibers a).complete) domain.elements f
      have same : g = f := funext (fun a => agrees a (domain.complete a))
      exact same ▸ member }

theorem cardinality_pi (domain : FiniteListing A) (fibers : ∀ a, Nonempty (FiniteListing (B a)))
    (defaultValue : ∀ a, B a) (finite : Nonempty (FiniteListing (∀ a, B a))) :
    finiteCardinality finite = (domain.elements.map (fun a => finiteCardinality (fibers a))).prod := by
  classical
  rw [cardinality_from_listing finite (piListing domain (fun a => Classical.choice (fibers a)) defaultValue)]
  exact piCandidates_length _ _ _

end ReducibleFlow.Formal

