module
public import ProductCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

theorem cardinality_injection (first : Nonempty (FiniteListing A))
    (second : Nonempty (FiniteListing B)) (f : A → B)
    (injective : ∀ a b, f a = f b → a = b) :
    finiteCardinality first ≤ finiteCardinality second := by
  let domain := Classical.choice first
  let codomain := Classical.choice second
  have imageNodup : (domain.elements.map f).Nodup :=
    nodup_map_on domain.nodup (fun a _ b _ => injective a b)
  have bound := imageNodup.length_le_of_subset (fun b _ => codomain.complete b)
  change domain.elements.length ≤ codomain.elements.length
  simpa only [List.length_map] using bound

end ReducibleFlow.Formal

