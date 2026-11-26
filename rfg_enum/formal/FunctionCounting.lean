module
public import ProductCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

/-- Exhaustive functions on a finite domain, used only to witness finiteness. -/
def functionCandidates [DecidableEq A] (values : List B) (defaultValue : B) :
    List A → List (A → B)
  | [] => [fun _ => defaultValue]
  | a :: xs => (functionCandidates values defaultValue xs).flatMap
      (fun g => values.map (fun b x => if x = a then b else g x))

theorem functionCandidates_cover [DecidableEq A] (values : List B) (defaultValue : B)
    (valuesComplete : ∀ b, b ∈ values) (xs : List A) (f : A → B) :
    ∃ g, g ∈ functionCandidates values defaultValue xs ∧ ∀ a, a ∈ xs → g a = f a := by
  induction xs with
  | nil => exact ⟨fun _ => defaultValue, by simp [functionCandidates], by simp⟩
  | cons a xs ih =>
    obtain ⟨g, member, agrees⟩ := ih
    refine ⟨fun x => if x = a then f a else g x, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨g, member,
        List.mem_map.mpr ⟨f a, valuesComplete (f a), rfl⟩⟩
    · intro x hx
      by_cases same : x = a
      · simp [same]
      · have tailMember := (List.mem_cons.mp hx).resolve_left same
        simpa only [if_neg same] using agrees x tailMember

noncomputable def functionListing (domain : FiniteListing A) (codomain : FiniteListing B)
    (defaultValue : B) : FiniteListing (A → B) := by
  classical
  exact listingFromCover (functionCandidates codomain.elements defaultValue domain.elements) (by
    intro f
    obtain ⟨g, member, agrees⟩ := functionCandidates_cover codomain.elements defaultValue
      codomain.complete domain.elements f
    have same : g = f := funext (fun a => agrees a (domain.complete a))
    exact same ▸ member)

noncomputable def optionListing (listing : FiniteListing A) : FiniteListing (Option A) :=
  listingFromCover (none :: listing.elements.map some) (by
    intro value
    cases value with
    | none => exact List.mem_cons_self
    | some a => exact List.mem_cons.mpr (Or.inr
        (List.mem_map.mpr ⟨a, listing.complete a, rfl⟩)))

end ReducibleFlow.Formal

