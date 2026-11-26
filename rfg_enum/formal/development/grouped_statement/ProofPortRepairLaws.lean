module
/- Kernel-checked irrelevance and lexical-fidelity facts for statement ports. -/
public import UEEModels
public import TransferModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u

/-- Replacing only Setoid's equivalence proof cannot change its relation
or any computational use of that setoid. -/
theorem proof_port_setoid_irrelevance {V : Type u} (relation : V → V → Prop)
    (first second : Equivalence relation) :
    ({ r := relation, iseqv := first } : Setoid V)={ r := relation, iseqv := second } := rfl

/-- A Fin's value is unchanged when its bound proof alone is replaced. -/
theorem proof_port_fin_irrelevance {bound : Nat} (value : Nat) (first second : value<bound) :
    (⟨value,first⟩ : Fin bound)=⟨value,second⟩ := rfl

/-- A subtype's value is unchanged when its membership proof alone is replaced. -/
theorem proof_port_subtype_irrelevance {V : Type u} {predicate : V → Prop}
    (value : V) (first second : predicate value) :
    (⟨value,first⟩ : {v // predicate v})=⟨value,second⟩ := rfl

/-- Native arrow+identifier spelling is disambiguated from Mathlib's
OrderHom notation; the intended logical predicate is definitionally identical. -/
theorem proof_port_unique_entry_formula {V : Type} (E : V → V → Prop) :
    (Strong E ∧ ∀ root t, t≠root → ∃ edge : V×V,
      (¬DeletedSCC E root t edge.fst ∧ DeletedSCC E root t edge.snd ∧ E edge.fst edge.snd) ∧
        ∀ other : V×V, (¬DeletedSCC E root t other.fst ∧ DeletedSCC E root t other.snd ∧ E other.fst other.snd) → other=edge) ↔
      ElectionOriginalUniqueEntryEdge E := Iff.rfl

end ReducibleFlow.Statement
