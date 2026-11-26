module
public import SourceHeaderElections
public import GraphRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def componentRelation (E : V → V → Prop) (C : Component E) := inducedRelation E (fun v => componentOf E v = C)

theorem component_relation_strong (E : V → V → Prop) (C : Component E) : Strong (componentRelation E C) := by
  intro a b
  have same : SameSCC E a.val b.val := component_eq_iff.mp (a.property.trans b.property.symm)
  have confined := scc_class_strong (sameSCC_refl E a.val) same
  apply (reach_induced_iff a b).mpr
  have predicates : SameSCC E a.val = (fun v => componentOf E v = C) := by
    funext v
    apply propext
    exact component_eq_iff.symm.trans ⟨fun equal => equal.symm.trans a.property,
      fun member => a.property.trans member.symm⟩
  rw [predicates] at confined
  exact confined

def electionComponentFiberIso (E : V → V → Prop) (election : HeaderElection E)
    (C : Component E) (t : V) (representative : componentOf E t = C) :
    GraphIso (componentRelation E C)
      (inducedRelation (electionRelation E election) (SameSCC (electionRelation E election) (some t))) where
  forward v := ⟨some v.val, (election_real_scc_iff E election t v.val).mpr
    (component_eq_iff.mp (representative.trans v.property.symm))⟩
  backward v := match v with
    | ⟨none, member⟩ => False.elim (election_real_not_root_scc E election t member)
    | ⟨some a, member⟩ => ⟨a, (component_eq_iff.mpr ((election_real_scc_iff E election t a).mp member)).symm.trans representative⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse := by
    rintro ⟨v, member⟩
    cases v with
    | none => exact False.elim (election_real_not_root_scc E election t member)
    | some v => exact Subtype.ext rfl
  edge_iff _ _ := Iff.rfl

theorem finite_graph_iso_collapse_iff (source : FiniteListing V) (target : FiniteListing W)
    {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F) (root : V) (flow : Flow E root) :
    T1T2Collapse E root ↔ T1T2Collapse F (iso.forward root) :=
  (finite_collapse_iff_hu source.elements source.complete flow).trans
    ((iso_hu_iff iso).trans (finite_collapse_iff_hu target.elements target.complete (iso_flow iso flow)).symm)

theorem election_component_collapse_iff (vertices : FiniteListing V) (E : V → V → Prop)
    (election : HeaderElection E) (C : Component E) (t : V) (representative : componentOf E t = C)
    (h : {v : V // componentOf E v = C}) :
    T1T2Collapse (componentRelation E C) h ↔
      T1T2Collapse (inducedRelation (electionRelation E election) (SameSCC (electionRelation E election) (some t)))
        ((electionComponentFiberIso E election C t representative).forward h) :=
  finite_graph_iso_collapse_iff (subtypeListing vertices (fun v => componentOf E v = C))
    (subtypeListing (optionListing vertices) (SameSCC (electionRelation E election) (some t)))
    (electionComponentFiberIso E election C t representative) h (component_relation_strong E C h)

theorem election_root_scc_singleton (E : V → V → Prop) (election : HeaderElection E)
    (v : {v : Option V // SameSCC (electionRelation E election) none v}) : v.val = none := by
  rcases v with ⟨v, member⟩
  cases v with
  | none => rfl
  | some a => exact False.elim (election_real_not_root_scc E election a (sameSCC_symm member))

theorem election_virtual_root_region (E : V → V → Prop) (election : HeaderElection E) :
    SCCRegion (electionRelation E election) none none none where
  member := sameSCC_refl _ none
  root_header _ := rfl
  entry _ v _ member _ := election_root_scc_singleton E election ⟨v, member⟩
  reducible := singleton_collapse (fun v => Subtype.ext (election_root_scc_singleton E election v))

end ReducibleFlow.Formal

