module
public import LoopEncoding
public import Init.Data.List.Perm

@[expose] public section

/-! Finite cardinality infrastructure for graph families. Listings are
duplicate-free and complete. They are proof witnesses, not a claim that
exponential enumeration is the production counting algorithm. -/
namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

noncomputable def uniqueList (xs : List A) : List A := by
  classical
  exact xs.foldr (fun a tail => if a ∈ tail then tail else a :: tail) []

theorem uniqueList_cons [DecidableEq A] (a : A) (xs : List A) :
    uniqueList (a :: xs) = if a ∈ uniqueList xs then uniqueList xs else a :: uniqueList xs := by
  classical
  unfold uniqueList
  simp only [List.foldr_cons]
  split <;> simp_all

theorem mem_uniqueList {a : A} {xs : List A} : a ∈ uniqueList xs ↔ a ∈ xs := by
  classical
  induction xs generalizing a with
  | nil => simp [uniqueList]
  | cons x xs ih =>
      rw [uniqueList_cons]
      split <;> simp_all

theorem uniqueList_nodup (xs : List A) : (uniqueList xs).Nodup := by
  classical
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
      rw [uniqueList_cons]
      split
      · exact ih
      · exact List.nodup_cons.mpr ⟨by assumption, ih⟩

noncomputable def listingFromCover (xs : List A) (complete : ∀ a, a ∈ xs) : FiniteListing A :=
  ⟨uniqueList xs, uniqueList_nodup xs, fun a => mem_uniqueList.mpr (complete a)⟩

theorem listing_length_independent (first second : FiniteListing A) :
    first.elements.length = second.elements.length := by
  have perm := (List.perm_ext_iff_of_nodup first.nodup second.nodup).mpr
    (fun a => ⟨fun _ => second.complete a, fun _ => first.complete a⟩)
  exact perm.length_eq

theorem bijection_listing_length (first : FiniteListing A) (second : FiniteListing B)
    (f : A → B) (g : B → A) (left : ∀ a, g (f a) = a) (right : ∀ b, f (g b) = b) :
    first.elements.length = second.elements.length := by
  have injective : ∀ a b, f a = f b → a = b := by
    intro a b eq
    have new := congrArg g eq
    simpa only [left] using new
  have nodup : (first.elements.map f).Nodup :=
    List.Pairwise.map f (fun a b ne eq => ne (injective a b eq)) first.nodup
  have perm := (List.perm_ext_iff_of_nodup nodup second.nodup).mpr (by
    intro b
    constructor
    · intro _
      exact second.complete b
    · intro _
      exact List.mem_map.mpr ⟨g b, first.complete (g b), right b⟩)
  simpa only [List.length_map] using perm.length_eq

noncomputable def subtypeListing (listing : FiniteListing A) (P : A → Prop) :
    FiniteListing {a // P a} :=
  listingFromCover (subtypeVertices P listing.elements)
    (subtypeVertices_complete listing.elements (fun a _ => listing.complete a))

noncomputable def quotientListing (listing : FiniteListing A) (setoid : Setoid A) :
    FiniteListing (Quotient setoid) :=
  listingFromCover (listing.elements.map (Quotient.mk setoid)) (by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h a => exact List.mem_map.mpr ⟨a, listing.complete a, rfl⟩)

def predicateCandidates : List A → List (A → Prop)
  | [] => [fun _ => False]
  | a :: xs =>
      (predicateCandidates xs).map (fun P v => v = a ∨ P v) ++
      (predicateCandidates xs).map (fun P v => v ≠ a ∧ P v)

theorem predicateCandidates_complete (xs : List A) (P : A → Prop)
    (supported : ∀ a, P a → a ∈ xs) : P ∈ predicateCandidates xs := by
  classical
  induction xs generalizing P with
  | nil =>
      have equality : P = fun _ => False := by
        funext a
        apply propext
        exact ⟨fun h => by simpa using supported a h, False.elim⟩
      simp [predicateCandidates, equality]
  | cons a xs ih =>
      let Q : A → Prop := fun v => P v ∧ v ≠ a
      have qSupported : ∀ v, Q v → v ∈ xs := by
        intro v hv
        rcases List.mem_cons.mp (supported v hv.1) with eq | mem
        · exact False.elim (hv.2 eq)
        · exact mem
      have qMem := ih Q qSupported
      simp only [predicateCandidates, List.mem_append]
      by_cases pa : P a
      · left
        apply List.mem_map.mpr
        refine ⟨Q, qMem, ?_⟩
        funext v
        apply propext
        constructor
        · intro h
          rcases h with eq | old
          · simpa only [eq] using pa
          · exact old.1
        · intro h
          by_cases eq : v = a
          · exact Or.inl eq
          · exact Or.inr ⟨h, eq⟩
      · right
        apply List.mem_map.mpr
        refine ⟨Q, qMem, ?_⟩
        funext v
        apply propext
        constructor
        · intro h
          exact h.2.1
        · intro h
          have ne : v ≠ a := by
            intro eq
            subst v
            exact pa h
          exact ⟨ne, h, ne⟩

noncomputable def predicateListing (vertices : List A) (complete : ∀ a, a ∈ vertices) :
    FiniteListing (A → Prop) :=
  listingFromCover (predicateCandidates vertices)
    (fun P => predicateCandidates_complete vertices P (fun a _ => complete a))

noncomputable def relationListing (vertices : List A) (complete : ∀ a, a ∈ vertices) :
    FiniteListing (A → A → Prop) := by
  let pairs := vertices.flatMap (fun a => vertices.map (fun b => (a, b)))
  have allPairs : ∀ pair : A × A, pair ∈ pairs := by
    intro pair
    exact List.mem_flatMap.mpr ⟨pair.1, complete pair.1,
      List.mem_map.mpr ⟨pair.2, complete pair.2, rfl⟩⟩
  let predicates := predicateListing pairs allPairs
  exact listingFromCover (predicates.elements.map (fun P a b => P (a, b))) (by
    intro E
    exact List.mem_map.mpr ⟨fun pair => E pair.1 pair.2,
      predicates.complete _, rfl⟩)

noncomputable def finiteCardinality (finite : Nonempty (FiniteListing A)) : Nat :=
  (Classical.choice finite).elements.length

theorem cardinality_from_listing (finite : Nonempty (FiniteListing A)) (listing : FiniteListing A) :
    finiteCardinality finite = listing.elements.length :=
  listing_length_independent _ listing

theorem cardinality_bijection (aFinite : Nonempty (FiniteListing A))
    (bFinite : Nonempty (FiniteListing B)) (f : A → B) (g : B → A)
    (left : ∀ a, g (f a) = a) (right : ∀ b, f (g b) = b) :
    finiteCardinality aFinite = finiteCardinality bFinite :=
  bijection_listing_length _ _ f g left right

theorem simple_orbits_finite (vertices : List A) (complete : ∀ a, a ∈ vertices) (root : A) :
    Nonempty (FiniteListing (SimpleReducibleOrbits root)) :=
  ⟨quotientListing (subtypeListing (relationListing vertices complete) _)
    (rootedFamilySetoid root _)⟩

theorem source_orbits_finite (vertices : List A) (complete : ∀ a, a ∈ vertices) (root : A) :
    Nonempty (FiniteListing (LoopySourceOrbits root)) :=
  ⟨quotientListing (subtypeListing (relationListing vertices complete) _)
    (rootedFamilySetoid root _)⟩

theorem loop_encoding_unlabeled_counts (vertices : List A) (complete : ∀ a, a ∈ vertices)
    (root : A) :
    finiteCardinality (simple_orbits_finite vertices complete root) =
      finiteCardinality (source_orbits_finite vertices complete root) :=
  cardinality_bijection _ _ (encodeOrbit vertices complete root)
    (decodeOrbit vertices complete root) (orbit_decode_encode vertices complete root)
    (orbit_encode_decode vertices complete root)

end ReducibleFlow.Formal

