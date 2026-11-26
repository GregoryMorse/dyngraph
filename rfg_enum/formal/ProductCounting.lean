module
public import FiniteCounting

@[expose] public section

/-! Product and subset cardinalities, used by the free-edge factors. -/
namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

theorem nodup_map_on {xs : List A} {f : A → B} (nodup : xs.Nodup)
    (injective : ∀ a, a ∈ xs → ∀ b, b ∈ xs → f a = f b → a = b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
      apply List.nodup_cons.mpr
      constructor
      · intro mem
        obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
        have ba := injective b (by simp [hb]) a (by simp) eq
        subst b
        exact fresh hb
      · exact ih tail (fun x hx y hy => injective x (by simp [hx]) y (by simp [hy]))

def listProduct (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap (fun a => ys.map (fun b => (a, b)))

theorem mem_listProduct {xs : List A} {ys : List B} {a : A} {b : B} :
    (a, b) ∈ listProduct xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  constructor
  · intro mem
    obtain ⟨x, hx, localMem⟩ := List.mem_flatMap.mp mem
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp localMem
    cases eq
    exact ⟨hx, hy⟩
  · intro ⟨ha, hb⟩
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

theorem listProduct_nodup {xs : List A} {ys : List B} (xNodup : xs.Nodup)
    (yNodup : ys.Nodup) : (listProduct xs ys).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp xNodup
      change ((ys.map (fun b => (a, b))) ++ listProduct xs ys).Nodup
      apply List.nodup_append.mpr
      refine ⟨nodup_map_on yNodup (fun _ _ _ _ eq => congrArg Prod.snd eq), ih tail, ?_⟩
      intro x hx y hy eq
      obtain ⟨b, _, eqX⟩ := List.mem_map.mp hx
      have firstEq : a = y.1 := congrArg Prod.fst (eqX.trans eq)
      have member : y.1 ∈ xs := (mem_listProduct.mp hy).1
      exact fresh (firstEq.symm ▸ member)

theorem listProduct_length (xs : List A) (ys : List B) :
    (listProduct xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [listProduct]
  | cons a xs ih =>
      change ((ys.map (fun b => (a, b))) ++ listProduct xs ys).length =
        (a :: xs).length * ys.length
      simp only [List.length_append, List.length_map, ih, List.length_cons, Nat.add_mul,
        Nat.one_mul]
      omega

def productListing (first : FiniteListing A) (second : FiniteListing B) : FiniteListing (A × B) :=
  ⟨listProduct first.elements second.elements, listProduct_nodup first.nodup second.nodup,
    fun pair => mem_listProduct.mpr ⟨first.complete pair.1, second.complete pair.2⟩⟩

theorem cardinality_product (aFinite : Nonempty (FiniteListing A))
    (bFinite : Nonempty (FiniteListing B)) (abFinite : Nonempty (FiniteListing (A × B))) :
    finiteCardinality abFinite = finiteCardinality aFinite * finiteCardinality bFinite := by
  rw [cardinality_from_listing abFinite (productListing (Classical.choice aFinite)
    (Classical.choice bFinite))]
  exact listProduct_length _ _

theorem predicateCandidates_supported {xs : List A} {P : A → Prop}
    (member : P ∈ predicateCandidates xs) : ∀ v, P v → v ∈ xs := by
  induction xs generalizing P with
  | nil =>
      simp only [predicateCandidates, List.mem_singleton] at member
      subst P
      exact fun _ h => False.elim h
  | cons a xs ih =>
      rcases List.mem_append.mp member with branch | branch
      · obtain ⟨Q, hQ, eq⟩ := List.mem_map.mp branch
        subst P
        intro v hv
        rcases hv with eq | old
        · exact List.mem_cons.mpr (Or.inl eq)
        · exact List.mem_cons.mpr (Or.inr (ih hQ v old))
      · obtain ⟨Q, hQ, eq⟩ := List.mem_map.mp branch
        subst P
        exact fun v hv => List.mem_cons.mpr (Or.inr (ih hQ v hv.2))

theorem predicateCandidates_nodup {xs : List A} (nodup : xs.Nodup) :
    (predicateCandidates xs).Nodup := by
  classical
  induction xs with
  | nil => simp [predicateCandidates]
  | cons a xs ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
      have falseAt : ∀ P, P ∈ predicateCandidates xs → ¬ P a :=
        fun _ hp h => fresh (predicateCandidates_supported hp a h)
      have insertInjective : ∀ P, P ∈ predicateCandidates xs → ∀ Q,
          Q ∈ predicateCandidates xs → (fun v => v = a ∨ P v) = (fun v => v = a ∨ Q v) → P = Q := by
        intro P hp Q hq eq
        funext v
        apply propext
        by_cases va : v = a
        · subst v
          exact ⟨fun h => False.elim (falseAt P hp h), fun h => False.elim (falseAt Q hq h)⟩
        · have same := congrFun eq v
          simpa only [va, false_or] using Iff.of_eq same
      have eraseInjective : ∀ P, P ∈ predicateCandidates xs → ∀ Q,
          Q ∈ predicateCandidates xs → (fun v => v ≠ a ∧ P v) = (fun v => v ≠ a ∧ Q v) → P = Q := by
        intro P hp Q hq eq
        funext v
        apply propext
        by_cases va : v = a
        · subst v
          exact ⟨fun h => False.elim (falseAt P hp h), fun h => False.elim (falseAt Q hq h)⟩
        · have same := congrFun eq v
          exact ⟨fun h => ((Iff.of_eq same).mp ⟨va, h⟩).2,
            fun h => ((Iff.of_eq same).mpr ⟨va, h⟩).2⟩
      apply List.nodup_append.mpr
      refine ⟨nodup_map_on (ih tail) insertInjective, nodup_map_on (ih tail) eraseInjective, ?_⟩
      intro P hp Q hq eq
      obtain ⟨P0, _, pEq⟩ := List.mem_map.mp hp
      obtain ⟨Q0, _, qEq⟩ := List.mem_map.mp hq
      have equalAt := congrFun (pEq.trans (eq.trans qEq.symm)) a
      have contradiction : (a = a ∨ P0 a) ↔ (a ≠ a ∧ Q0 a) := Iff.of_eq equalAt
      exact (contradiction.mp (Or.inl rfl)).1 rfl

theorem predicateCandidates_length (xs : List A) :
    (predicateCandidates xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [predicateCandidates, ih, Nat.pow_succ, Nat.mul_two]

theorem cardinality_predicates (listing : FiniteListing A)
    (finite : Nonempty (FiniteListing (A → Prop))) :
    finiteCardinality finite = 2 ^ listing.elements.length := by
  let exactListing : FiniteListing (A → Prop) :=
    ⟨predicateCandidates listing.elements, predicateCandidates_nodup listing.nodup,
      fun P => predicateCandidates_complete listing.elements P (fun a _ => listing.complete a)⟩
  rw [cardinality_from_listing finite exactListing]
  exact predicateCandidates_length _

end ReducibleFlow.Formal

