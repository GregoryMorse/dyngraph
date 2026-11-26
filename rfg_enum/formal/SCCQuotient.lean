module
public import HierarchyPayloads

@[expose] public section

/-! The canonical SCC quotient and its acyclic condensation. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def sccSetoid (E : V → V → Prop) : Setoid V where
  r := SameSCC E
  iseqv := ⟨sameSCC_refl E, sameSCC_symm, sameSCC_trans⟩

def Component (E : V → V → Prop) := Quotient (sccSetoid E)

def componentOf (E : V → V → Prop) (v : V) : Component E :=
  Quotient.mk (sccSetoid E) v

theorem component_eq_iff {E : V → V → Prop} {a b : V} :
    componentOf E a = componentOf E b ↔ SameSCC E a b :=
  ⟨Quotient.exact, fun h => @Quotient.sound V (sccSetoid E) a b h⟩

def Condensation (E : V → V → Prop) (C D : Component E) : Prop :=
  C ≠ D ∧ ∃ a b, componentOf E a = C ∧ componentOf E b = D ∧ E a b

theorem condensation_reach_lift {E : V → V → Prop} {C D : Component E}
    (path : Reach (Condensation E) C D) :
    ∀ a b, componentOf E a = C → componentOf E b = D → Reach E a b := by
  induction path with
  | refl =>
      intro a b ha hb
      exact (component_eq_iff.mp (ha.trans hb.symm)).1
  | @tail P Q _ edge ih =>
      intro a b ha hb
      obtain ⟨x, y, hx, hy, xy⟩ := edge.2
      exact reach_trans (Reach.tail (ih a x ha hx) xy)
        (component_eq_iff.mp (hy.trans hb.symm)).1

theorem condensation_acyclic (E : V → V → Prop) : Acyclic (Condensation E) := by
  intro C D edge back
  obtain ⟨a, b, ha, hb, ab⟩ := edge.2
  have ba := condensation_reach_lift back b a hb ha
  have eq := component_eq_iff.mpr ⟨reach_edge ab, ba⟩
  exact edge.1 (ha.symm.trans (eq.trans hb))

theorem reach_projects_condensation {E : V → V → Prop} {a b : V}
    (path : Reach E a b) :
    Reach (Condensation E) (componentOf E a) (componentOf E b) := by
  classical
  induction path with
  | refl => exact .refl
  | @tail x y _ edge ih =>
      by_cases eq : componentOf E x = componentOf E y
      · simpa only [eq] using ih
      · exact .tail ih ⟨eq, x, y, rfl, rfl, edge⟩

theorem flow_condensation {E : V → V → Prop} {root : V}
    (flow : Flow E root) : Flow (Condensation E) (componentOf E root) := by
  intro C
  induction C using Quotient.inductionOn with
  | h v => exact reach_projects_condensation (flow v)

theorem condensation_flow_lift {E : V → V → Prop} {root : V}
    (flow : Flow (Condensation E) (componentOf E root)) : Flow E root := by
  intro v
  exact condensation_reach_lift (flow (componentOf E v)) root v rfl rfl

theorem root_component_no_entry {E : V → V → Prop} {root a b : V}
    (flow : Flow E root) (outside : ¬ SameSCC E root a)
    (member : SameSCC E root b) : ¬ E a b := by
  intro edge
  exact outside ⟨flow a, reach_trans (reach_edge edge) member.2⟩

theorem scc_class_strong {E : V → V → Prop} {t a b : V}
    (ha : SameSCC E t a) (hb : SameSCC E t b) :
    Reach (inside E (SameSCC E t)) a b :=
  reach_inside_scc (reach_trans ha.2 hb.1) ha.1 hb.2

/-- Removing a vertex outside an SCC leaves exactly the same full class. -/
theorem scc_delete_outside {E : V → V → Prop} {root t : V}
    (outside : ¬ SameSCC E t root) : DeletedSCC E root t = SameSCC E t := by
  have avoids : ∀ v, SameSCC E t v → v ≠ root := by
    intro v hv eq
    subst v
    exact outside hv
  funext v
  apply propext
  constructor
  · intro hv
    exact ⟨reach_mono (fun _ _ edge => edge.2.2) hv.2.1,
      reach_mono (fun _ _ edge => edge.2.2) hv.2.2⟩
  · intro hv
    have toV := scc_class_strong (sameSCC_refl E t) hv
    have toT := scc_class_strong hv (sameSCC_refl E t)
    have lift : ∀ a b, inside E (SameSCC E t) a b → deleteVertex E root a b :=
      fun a b edge => ⟨avoids a edge.1, avoids b edge.2.1, edge.2.2⟩
    exact ⟨avoids v hv, reach_mono lift toV, reach_mono lift toT⟩

end ReducibleFlow.Formal

