module
public import RegionAssembly

@[expose] public section

/-! Relabeling isomorphisms and naturality of the region decomposition. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

structure GraphIso (E : V → V → Prop) (F : W → W → Prop) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w
  edge_iff : ∀ a b, E a b ↔ F (forward a) (forward b)

theorem iso_injective {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {a b : V} (eq : iso.forward a = iso.forward b) : a = b := by
  have same := congrArg iso.backward eq
  simpa only [iso.left_inverse] using same

def GraphIso.symm {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) : GraphIso F E where
  forward := iso.backward
  backward := iso.forward
  left_inverse := iso.right_inverse
  right_inverse := iso.left_inverse
  edge_iff := by
    intro a b
    have h := (iso.edge_iff (iso.backward a) (iso.backward b)).symm
    simpa only [iso.right_inverse] using h

def GraphIso.refl (E : V → V → Prop) : GraphIso E E where
  forward := id
  backward := id
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl
  edge_iff := fun _ _ => Iff.rfl

def GraphIso.trans {U : Type u} {E : V → V → Prop} {F : W → W → Prop}
    {G : U → U → Prop} (first : GraphIso E F) (second : GraphIso F G) : GraphIso E G where
  forward := fun v => second.forward (first.forward v)
  backward := fun w => first.backward (second.backward w)
  left_inverse := by
    intro v
    rw [second.left_inverse, first.left_inverse]
  right_inverse := by
    intro w
    rw [first.right_inverse, second.right_inverse]
  edge_iff := fun a b => (first.edge_iff a b).trans (second.edge_iff _ _)

theorem iso_reach_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {a b : V} :
    Reach E a b ↔ Reach F (iso.forward a) (iso.forward b) := by
  constructor
  · exact reach_map iso.forward (fun a b edge => (iso.edge_iff a b).mp edge)
  · intro path
    have old := reach_map iso.backward
      (fun a b edge => (iso.symm.edge_iff a b).mp edge) path
    simpa only [iso.left_inverse] using old

def GraphIso.deleted {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (x : V) :
    GraphIso (deleteVertex E x) (deleteVertex F (iso.forward x)) where
  forward := iso.forward
  backward := iso.backward
  left_inverse := iso.left_inverse
  right_inverse := iso.right_inverse
  edge_iff := by
    intro a b
    constructor
    · intro edge
      exact ⟨fun eq => edge.1 (iso_injective iso eq),
        fun eq => edge.2.1 (iso_injective iso eq), (iso.edge_iff a b).mp edge.2.2⟩
    · intro edge
      exact ⟨fun eq => edge.1 (congrArg iso.forward eq),
        fun eq => edge.2.1 (congrArg iso.forward eq), (iso.edge_iff a b).mpr edge.2.2⟩

theorem iso_dominates_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {root x v : V} :
    Dominates E root x v ↔ Dominates F (iso.forward root) (iso.forward x) (iso.forward v) := by
  constructor
  · intro dom
    rcases dom with eq | eq | absent
    · exact Or.inl (congrArg iso.forward eq)
    · exact Or.inr (Or.inl (congrArg iso.forward eq))
    · exact Or.inr (Or.inr (fun path => absent ((iso_reach_iff (iso.deleted x)).mpr path)))
  · intro dom
    rcases dom with eq | eq | absent
    · exact Or.inl (iso_injective iso eq)
    · exact Or.inr (Or.inl (iso_injective iso eq))
    · exact Or.inr (Or.inr (fun path => absent ((iso_reach_iff (iso.deleted x)).mp path)))

theorem iso_scc_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {a b : V} :
    SameSCC E a b ↔ SameSCC F (iso.forward a) (iso.forward b) :=
  ⟨fun h => ⟨(iso_reach_iff iso).mp h.1, (iso_reach_iff iso).mp h.2⟩,
    fun h => ⟨(iso_reach_iff iso).mpr h.1, (iso_reach_iff iso).mpr h.2⟩⟩

theorem iso_flow {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {root : V} (flow : Flow E root) : Flow F (iso.forward root) := by
  intro w
  have h := (iso_reach_iff iso).mp (flow (iso.backward w))
  simpa only [iso.right_inverse] using h

theorem iso_hu {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {root : V} (hu : HUreducible E root) :
    HUreducible F (iso.forward root) := by
  obtain ⟨A, subset, acyclic, back⟩ := hu
  let B : W → W → Prop := fun a b => A (iso.backward a) (iso.backward b)
  refine ⟨B, ?_, ?_, ?_⟩
  · intro a b edge
    exact (iso.symm.edge_iff a b).mpr (subset _ _ edge)
  · intro a b edge path
    exact acyclic _ _ edge (reach_map iso.backward (fun _ _ h => h) path)
  · intro a b edge missing
    have dom := (iso_dominates_iff iso).mp
      (back _ _ ((iso.symm.edge_iff a b).mp edge) missing)
    simpa only [GraphIso.symm, iso.right_inverse] using dom

theorem iso_hu_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {root : V} :
    HUreducible E root ↔ HUreducible F (iso.forward root) := by
  refine ⟨iso_hu iso, ?_⟩
  intro hu
  have old := iso_hu iso.symm hu
  simpa only [GraphIso.symm, iso.left_inverse] using old

def GraphIso.insideSCC {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (t : V) :
    GraphIso (inside E (SameSCC E t))
      (inside F (SameSCC F (iso.forward t))) where
  forward := iso.forward
  backward := iso.backward
  left_inverse := iso.left_inverse
  right_inverse := iso.right_inverse
  edge_iff := by
    intro a b
    constructor
    · intro edge
      exact ⟨(iso_scc_iff iso).mp edge.1, (iso_scc_iff iso).mp edge.2.1,
        (iso.edge_iff a b).mp edge.2.2⟩
    · intro edge
      exact ⟨(iso_scc_iff iso).mpr edge.1, (iso_scc_iff iso).mpr edge.2.1,
        (iso.edge_iff a b).mpr edge.2.2⟩

theorem iso_region {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (vertices : List W) (complete : ∀ w, w ∈ vertices)
    {root t h : V} (region : SCCRegion E root t h) :
    SCCRegion F (iso.forward root) (iso.forward t) (iso.forward h) := by
  have member := (iso_scc_iff iso).mp region.member
  have localHu := iso_hu (iso.insideSCC t)
    (hu_from_induced ⟨h, region.member⟩ (collapse_hu region.reducible))
  refine ⟨member, ?_, ?_, ?_⟩
  · intro rootIn
    exact congrArg iso.forward (region.root_header ((iso_scc_iff iso).mpr rootIn))
  · intro a b outside insideSCC edge
    have oldOutside : ¬ SameSCC E t (iso.backward a) := by
      intro same
      have new := (iso_scc_iff iso).mp same
      simp only [iso.right_inverse] at new
      exact outside new
    have oldInside : SameSCC E t (iso.backward b) := by
      apply (iso_scc_iff iso).mpr
      simpa only [iso.right_inverse] using insideSCC
    have target := congrArg iso.forward
      (region.entry _ _ oldOutside oldInside ((iso.symm.edge_iff a b).mp edge))
    simpa only [iso.right_inverse] using target
  · exact region_standalone_collapse vertices (fun v _ => complete v)
      ⟨iso.forward h, member⟩ (fun v hv => scc_class_strong member hv) localHu

end ReducibleFlow.Formal

