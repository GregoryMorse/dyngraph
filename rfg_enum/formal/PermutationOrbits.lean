module
public import GraphIso
public import LabelIso

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def GraphIso.labels {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) : LabelIso V W where
  forward := iso.forward
  backward := iso.backward
  left_inverse := iso.left_inverse
  right_inverse := iso.right_inverse

/-- Both directions of a permutation step generate its actual orbits. -/
def PermutationStep (permutation : LabelIso V V) (a b : V) : Prop :=
  b = permutation.forward a ∨ a = permutation.forward b

def SamePermutationOrbit (permutation : LabelIso V V) (a b : V) : Prop :=
  Reach (PermutationStep permutation) a b

theorem permutation_step_symmetric (permutation : LabelIso V V) {a b : V}
    (step : PermutationStep permutation a b) : PermutationStep permutation b a :=
  step.symm

theorem same_permutation_orbit_refl (permutation : LabelIso V V) (a : V) :
    SamePermutationOrbit permutation a a := Reach.refl

theorem same_permutation_orbit_symm {permutation : LabelIso V V} {a b : V}
    (same : SamePermutationOrbit permutation a b) : SamePermutationOrbit permutation b a :=
  reach_mono (fun _ _ step => permutation_step_symmetric permutation step) (reach_reverse same)

theorem same_permutation_orbit_trans {permutation : LabelIso V V} {a b c : V}
    (first : SamePermutationOrbit permutation a b)
    (second : SamePermutationOrbit permutation b c) : SamePermutationOrbit permutation a c :=
  reach_trans first second

def permutationOrbitSetoid (permutation : LabelIso V V) : Setoid V where
  r := SamePermutationOrbit permutation
  iseqv := ⟨same_permutation_orbit_refl permutation,
    same_permutation_orbit_symm, same_permutation_orbit_trans⟩

def PermutationOrbit (permutation : LabelIso V V) := Quotient (permutationOrbitSetoid permutation)

def permutationOrbitOf (permutation : LabelIso V V) (v : V) : PermutationOrbit permutation :=
  Quotient.mk (permutationOrbitSetoid permutation) v

theorem permutation_orbit_eq_iff {permutation : LabelIso V V} {a b : V} :
    permutationOrbitOf permutation a = permutationOrbitOf permutation b ↔
      SamePermutationOrbit permutation a b :=
  ⟨Quotient.exact, fun same => @Quotient.sound V (permutationOrbitSetoid permutation) a b same⟩

theorem permutation_orbit_forward (permutation : LabelIso V V) (a : V) :
    permutationOrbitOf permutation (permutation.forward a) = permutationOrbitOf permutation a :=
  permutation_orbit_eq_iff.mpr (reach_edge (Or.inr rfl))

/-- The quotient keeps all edges, including a loop if one really exists
inside an orbit. Acyclicity will rule those out, not the definition. -/
def PermutationOrbitRelation (E : V → V → Prop) (permutation : LabelIso V V)
    (C D : PermutationOrbit permutation) : Prop :=
  ∃ a b, permutationOrbitOf permutation a = C ∧ permutationOrbitOf permutation b = D ∧ E a b

theorem reach_projects_permutation_orbits {E : V → V → Prop}
    (permutation : LabelIso V V) {a b : V} (path : Reach E a b) :
    Reach (PermutationOrbitRelation E permutation)
      (permutationOrbitOf permutation a) (permutationOrbitOf permutation b) :=
  reach_map (permutationOrbitOf permutation) (fun a b edge => ⟨a, b, rfl, rfl, edge⟩) path

theorem orbit_acyclic_implies_acyclic {E : V → V → Prop} (permutation : LabelIso V V)
    (acyclic : Acyclic (PermutationOrbitRelation E permutation)) : Acyclic E := by
  intro a b edge back
  exact acyclic _ _ ⟨a, b, rfl, rfl, edge⟩ (reach_projects_permutation_orbits permutation back)

theorem automorphism_reachable_forward {E : V → V → Prop} {root a : V}
    (iso : GraphIso E E) (fixed : iso.forward root = root) (path : Reach E root a) :
    Reach E root (iso.forward a) := by
  have transported := (iso_reach_iff iso).mp path
  simpa only [fixed] using transported

theorem automorphism_reachable_backward {E : V → V → Prop} {root a : V}
    (iso : GraphIso E E) (fixed : iso.forward root = root) (path : Reach E root a) :
    Reach E root (iso.backward a) := by
  have backwardFixed : iso.backward root = root := by
    have same := congrArg iso.backward fixed
    exact same.symm.trans (iso.left_inverse root)
  exact automorphism_reachable_forward iso.symm backwardFixed path

theorem automorphism_orbit_reachable {E : V → V → Prop} {root a b : V}
    (iso : GraphIso E E) (fixed : iso.forward root = root)
    (same : SamePermutationOrbit iso.labels a b) (path : Reach E root a) : Reach E root b := by
  induction same with
  | refl => exact path
  | @tail p q before step ih =>
    rcases step with next | previous
    · subst q
      exact automorphism_reachable_forward iso fixed ih
    · have target : iso.backward p = q :=
        (congrArg iso.backward previous).trans (iso.left_inverse q)
      exact target ▸ automorphism_reachable_backward iso fixed ih

theorem permutation_orbit_root_reach_iff {E : V → V → Prop} {root target : V}
    (iso : GraphIso E E) (fixed : iso.forward root = root) :
    Reach (PermutationOrbitRelation E iso.labels)
      (permutationOrbitOf iso.labels root) (permutationOrbitOf iso.labels target) ↔
        Reach E root target := by
  constructor
  · intro path
    have lifting : ∀ C, Reach (PermutationOrbitRelation E iso.labels)
        (permutationOrbitOf iso.labels root) C →
          ∀ v, permutationOrbitOf iso.labels v = C → Reach E root v := by
      intro C orbitPath
      induction orbitPath with
      | refl =>
        intro v same
        exact automorphism_orbit_reachable iso fixed
          (permutation_orbit_eq_iff.mp same.symm) Reach.refl
      | @tail P Q before edge ih =>
        intro v same
        obtain ⟨a, b, first, second, ab⟩ := edge
        exact automorphism_orbit_reachable iso fixed
          (permutation_orbit_eq_iff.mp (second.trans same.symm))
          (Reach.tail (ih a first) ab)
    exact lifting _ path target rfl
  · exact reach_projects_permutation_orbits iso.labels

end ReducibleFlow.Formal

