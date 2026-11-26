module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
section
universe u
variable {V : Type u}
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v


def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


def Dominates (E : V → V → Prop) (root x target : V) : Prop :=
  x = root ∨ x = target ∨ ¬ Reach (deleteVertex E x) root target


def DominatorCone (E : V → V → Prop) (h x v : V) : Prop := Dominates E h x v

theorem dominator_cones_laminar {E : V → V → Prop} {h x z v : V}
    (flow : Flow E h) (left : DominatorCone E h x v)
    (right : DominatorCone E h z v) :
    (∀ w, DominatorCone E h x w → DominatorCone E h z w) ∨
      (∀ w, DominatorCone E h z w → DominatorCone E h x w) := by sorry

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

theorem flat_cone_no_shot_root {E : V → V → Prop} {h x a : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h)
    (member : DominatorCone E h x a) : ¬ E a x := by sorry

def ConeFocus (E : V → V → Prop) (h x e : V) : Prop :=
  x ≠ h ∧ ¬ DominatorCone E h x e ∧
    (∃ a, DominatorCone E h x a ∧ E a e) ∧
      ∀ a d, DominatorCone E h x a → ¬ DominatorCone E h x d → E a d → d = e

theorem nested_cone_focus_target {E : V → V → Prop} {h x z a d e : V}
    (nested : ∀ w, DominatorCone E h x w → DominatorCone E h z w)
    (focus : ConeFocus E h z e) (source : DominatorCone E h x a)
    (outside : ¬ DominatorCone E h z d) (edge : E a d) : d = e := by sorry

def inducedRelation (E : V → V → Prop) (S : V → Prop)
    (a b : {v : V // S v}) : Prop := E a.val b.val

theorem return_vertex_not_focus {E : V → V → Prop} {h r x : V}
    (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r))) :
    ¬ ConeFocus E h x r := by sorry

def dropLoop (E : V → V → Prop) (x a b : V) : Prop :=
  E a b ∧ ¬ (a = x ∧ b = x)

end

section
universe u w
variable {V : Type u} {W : Type w}
abbrev Survivors (v : V) := {x : V // x ≠ v}

noncomputable def mergeMap (u v : V) (different : u ≠ v) : V → Survivors v := by
  classical
  exact fun x => if h : x = v then ⟨u, different⟩ else ⟨x, h⟩

def contractRelation (E : V → V → Prop) (u v : V) (different : u ≠ v)
    (a b : Survivors v) : Prop :=
  ∃ x y, E x y ∧ mergeMap u v different x = a ∧ mergeMap u v different y = b

end

section
universe u
variable {V : Type u}
inductive T1T2Collapse : {V : Type u} → (V → V → Prop) → V → Prop where
  | terminal {V : Type u} {E : V → V → Prop} {root : V}
      (single : ∀ v, v = root) (empty : ∀ a b, ¬ E a b) : T1T2Collapse E root
  | loop {V : Type u} {E : V → V → Prop} {root x : V}
      (edge : E x x) (rest : T1T2Collapse (dropLoop E x) root) : T1T2Collapse E root
  | merge {V : Type u} {E : V → V → Prop} {root u v : V}
      (edge : E u v) (different : u ≠ v) (notRoot : root ≠ v)
      (unique : ∀ x, E x v → x = u)
      (rest : T1T2Collapse (contractRelation E u v different) ⟨root, notRoot⟩) :
      T1T2Collapse E root

theorem return_shot_in_valid_cone {E : V → V → Prop} {h r x a : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (different : x ≠ h) (valid : T1T2Collapse E x)
    (member : DominatorCone E h x a) (edge : E a r) :
    DominatorCone E h x r := by sorry

def StrictDominates (E : V → V → Prop) (h a b : V) : Prop :=
  Dominates E h a b ∧ a ≠ b

structure DominatorParents (E : V → V → Prop) (h : V) where
  parent : V → V
  root : parent h = h
  strict : ∀ v, v ≠ h → StrictDominates E h (parent v) v
  nearest : ∀ v, v ≠ h → ∀ a, a ≠ v → Dominates E h a v → Dominates E h a (parent v)

def DominatorChild {E : V → V → Prop} {h : V} (parents : DominatorParents E h) (p c : V) : Prop :=
  c ≠ h ∧ parents.parent c = p

theorem return_shooting_child_unique {E : V → V → Prop} {h r p c d a b : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (parents : DominatorParents E h)
    (first : DominatorChild parents p c) (second : DominatorChild parents p d)
    (firstValid : T1T2Collapse E c) (secondValid : T1T2Collapse E d)
    (firstMember : DominatorCone E h c a) (secondMember : DominatorCone E h d b)
    (firstShot : E a r) (secondShot : E b r) : c = d := by sorry

theorem return_shooting_cones_comparable {E : V → V → Prop} {h r c d a b : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (firstNe : c ≠ h) (secondNe : d ≠ h)
    (firstValid : T1T2Collapse E c) (secondValid : T1T2Collapse E d)
    (firstMember : DominatorCone E h c a) (secondMember : DominatorCone E h d b)
    (firstShot : E a r) (secondShot : E b r) :
    Dominates E h c d ∨ Dominates E h d c := by sorry

def SameSCC (E : V → V → Prop) (a b : V) : Prop :=
  Reach E a b ∧ Reach E b a

def DeletedSCC (E : V → V → Prop) (root t v : V) : Prop :=
  v ≠ root ∧ SameSCC (deleteVertex E root) t v

theorem flat_escape_target_scc {E : V → V → Prop} {h x a d : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h)
    (inside : DominatorCone E h x a) (outside : ¬ DominatorCone E h x d) (edge : E a d) :
    DeletedSCC E x h d := by sorry

theorem cone_focus_unique {E : V → V → Prop} {h x e f : V}
    (first : ConeFocus E h x e) (second : ConeFocus E h x f) : e = f := by sorry

theorem flat_focus_header_iff {E : V → V → Prop} {h x : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h) :
    T1T2Collapse E x ↔ ∃ e, ConeFocus E h x e ∧ (e = h ∨ T1T2Collapse E e) := by sorry

theorem flat_focus_orbit_iff {E : V → V → Prop} {h x : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) :
    T1T2Collapse E x ↔ Reach (ConeFocus E h) x h := by sorry

def ConeAvoidCoverage (E : V → V → Prop) (root : V) (cones : V → Prop) : Prop :=
  Flow E root ∧ ∀ i, cones i → ∀ v, v ≠ i → Reach (deleteVertex E i) root v

def NoConeSingletonPredecessor (E : V → V → Prop) (cones : V → Prop) : Prop :=
  ∀ i, cones i → ∀ v, ¬ (E i v ∧ ∀ u, E u v → u = i)

theorem dag_cone_coverage_iff {E : V → V → Prop} {root : V} {cones : V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (acyclic : Acyclic E) :
    ConeAvoidCoverage E root cones ↔ Flow E root ∧ NoConeSingletonPredecessor E cones := by sorry

inductive Path (E : V → V → Prop) : V → List V → V → Prop where
  | nil {a} : Path E a [] a
  | cons {a b c xs} : E a b → Path E b xs c →
      a ∉ xs ++ [c] → Path E a (a :: xs) c

end

section
universe u w
variable {A : Type u} {B : Type w}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
section
universe u
variable {V : Type u}
theorem focus_parents_exist {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E h) :
    Nonempty (DominatorParents E h) := by sorry

theorem focus_longest_path_layers (vertices : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) {root : V} (flow : Flow E root) :
    ∃ rank : V → Nat, rank root = 0 ∧ (∀ a b, E a b → rank a < rank b) ∧
      (∀ v, v ≠ root → ∃ u, E u v ∧ rank v = rank u + 1) ∧
      (∀ v, (∀ xs, Path E root xs v → xs.length ≤ rank v) ∧
        ∃ xs, Path E root xs v ∧ xs.length = rank v) ∧
      ∀ other : V → Nat, (∀ v xs, Path E root xs v → xs.length ≤ other v) →
        (∀ v, ∃ xs, Path E root xs v ∧ xs.length = other v) → other = rank := by sorry

end

end ReducibleFlow.Statement
