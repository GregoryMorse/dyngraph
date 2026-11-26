module
public import ProductCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : A → Type w}

def listSigma (xs : List A) (values : ∀ a, List (B a)) : List (Sigma B) :=
  xs.flatMap (fun a => (values a).map (fun b => ⟨a, b⟩))

theorem mem_listSigma {xs : List A} {values : ∀ a, List (B a)} {a : A} {b : B a} :
    Sigma.mk a b ∈ listSigma xs values ↔ a ∈ xs ∧ b ∈ values a := by
  constructor
  · intro member
    obtain ⟨x, hx, row⟩ := List.mem_flatMap.mp member
    obtain ⟨y, hy, same⟩ := List.mem_map.mp row
    cases same
    exact ⟨hx, hy⟩
  · intro ⟨ha, hb⟩
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

theorem listSigma_nodup {xs : List A} {values : ∀ a, List (B a)}
    (nodup : xs.Nodup) (rows : ∀ a, (values a).Nodup) : (listSigma xs values).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    change ((values a).map (fun b => Sigma.mk a b) ++ listSigma xs values).Nodup
    apply List.nodup_append.mpr
    refine ⟨nodup_map_on (rows a) (fun b _ c _ same => ?_), ih tail, ?_⟩
    · cases same
      rfl
    · intro x hx y hy same
      obtain ⟨b, _, xEq⟩ := List.mem_map.mp hx
      have firstEq : a = y.fst := congrArg Sigma.fst (xEq.trans same)
      have member : y.fst ∈ xs := (mem_listSigma.mp hy).1
      exact fresh (firstEq.symm ▸ member)

theorem listSigma_length (xs : List A) (values : ∀ a, List (B a)) :
    (listSigma xs values).length = (xs.map (fun a => (values a).length)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change ((values a).map (fun b => Sigma.mk a b) ++ listSigma xs values).length = _
    simp only [List.length_append, List.length_map, ih, List.map_cons, List.sum_cons]

def sigmaListing (first : FiniteListing A) (second : ∀ a, FiniteListing (B a)) :
    FiniteListing (Sigma B) where
  elements := listSigma first.elements (fun a => (second a).elements)
  nodup := listSigma_nodup first.nodup (fun a => (second a).nodup)
  complete := fun value => mem_listSigma.mpr
    ⟨first.complete value.fst, (second value.fst).complete value.snd⟩

theorem cardinality_sigma (first : FiniteListing A)
    (fibers : ∀ a, Nonempty (FiniteListing (B a)))
    (finite : Nonempty (FiniteListing (Sigma B))) :
    finiteCardinality finite = (first.elements.map (fun a => finiteCardinality (fibers a))).sum := by
  rw [cardinality_from_listing finite (sigmaListing first (fun a => Classical.choice (fibers a)))]
  exact listSigma_length _ _

end ReducibleFlow.Formal

