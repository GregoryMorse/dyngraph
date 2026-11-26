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

def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

abbrev DAGraph (V : Type u) := {E : V → V → Prop // Acyclic E}

def Sink (E : V → V → Prop) (sink : V) : Prop := ∀ v, ¬ E sink v

end

section
universe u w
variable {V : Type u} {W : Type w}
def Source (E : V → V → Prop) (root : V) : Prop := ∀ v, ¬ E v root

end

section
universe u
variable {V : Type u}
def CoverPredicate (required : V → Prop) := {chosen : V → Prop // ∀ v, required v → chosen v}

abbrev FlatMarkedConeData (V : Type u) (portal : V) :=
  Sigma (fun dag : {dag : DAGraph V // ∀ a, Source dag.val a ↔ a = portal} =>
    CoverPredicate (Sink dag.val.val))

end

section
universe u w
variable {A : Type u} {B : Type w}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

end

section
universe u w
variable {V : Type u} {W : Type w}
def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

end

section
universe u
variable {V : Type u}
def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


def FlatStrongGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Acyclic (deleteVertex E h) ∧ Loopless E}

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

end

section
universe u w q
variable {R : Type u} {T : Type w} {F : Type w} {M : Type q}
def RequiredColumns (R : Type u) (T : Type w) (required : T → Prop) :=
  {edges : R → T → Prop // ∀ t, required t → ∃ r, edges r t}

end

section
universe u w
variable {V : Type u} {P : Type w}
abbrev FlatMarkedLimboData (V : Type u) (P : Type w) :=
  Sigma (fun dag : DAGraph V => CoverPredicate (Sink dag.val) × RequiredColumns P V (Source dag.val))

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
section
universe u
def flatMasterGroups (profile : List (Nat × Nat)) (core : Nat) : List Nat :=
  List.casesOn profile [core-1] (fun first rest =>
    [first.1,first.2] ++ rest.flatMap (fun pair => [1,pair.1,pair.2]) ++ [core-1])


end

section

def coverageTargets (rows mandatory free : Nat) : Int :=
  ∑ v ∈ Finset.range (mandatory+1), (-1 : Int)^(mandatory-v) *
    (mandatory.choose v : Int) * ((2^(v+free)-1)^rows : Nat)


def dagTable : Nat → Nat → Nat → Int
  | 0, sources, sinks => if sources=0 ∧ sinks=0 then 1 else 0
  | n+1, sources, sinks => if sources=0 ∨ n+1<sources ∨ n+1<sinks then 0 else
      ((n+1).choose sources : Int) *
      ∑ isolated ∈ Finset.range (sources+1),
      ∑ lowerSources ∈ Finset.range (n+1-sources+1),
      ∑ lowerSinks ∈ Finset.range (n+1-sources+1),
        dagTable (n+1-sources) lowerSources lowerSinks *
          ((sources.choose isolated : Int) *
            coverageTargets (sources-isolated) lowerSources (n+1-sources-lowerSources) *
            (if isolated+lowerSinks=sinks then 1 else 0))
termination_by n => n
decreasing_by all_goals omega


def sourceDegreeChoice (n sources degree : Nat) : Nat :=
  if sources ≤ degree then (n-sources).choose (degree-sources) else 0

def singleSourceTable (n degree sinks : Nat) : Int :=
  Nat.casesOn n 0 (fun prior => Nat.casesOn prior
    (if degree=0 ∧ sinks=1 then 1 else 0) (fun m =>
      ∑ sources ∈ Finset.range (m+2), dagTable (m+1) sources sinks *
        (sourceDegreeChoice (m+1) sources degree : Int)))


end

section
universe u
def flatMasterCone (n : Nat) : Nat :=
  (∑ degree ∈ Finset.range (n+1), ∑ sinks ∈ Finset.range (n+1),
    singleSourceTable n degree sinks * (2^(n-sinks) : Nat)).toNat


abbrev FlatMasterGraphs (V : Type u) (entry second : V) :=
  {graph : FlatStrongGraph V entry // T1T2Collapse graph.val second}


def flatMasterMultinomial : Nat → List Nat → Nat
  | _, [] => 1
  | total, first::rest => total.choose first * flatMasterMultinomial (total-first) rest


def flatMasterLimbo (size pool : Nat) : Nat :=
  ∑ sources ∈ Finset.range (size+1), ∑ sinks ∈ Finset.range (size+1),
    (dagTable size sources sinks).toNat * 2^(size-sinks) *
      (2^pool-1)^sources * 2^(pool*(size-sources))


end

section

def flatStrongFormula (n : Nat) : Int :=
  ∑ sources ∈ Finset.range (n+1), ∑ sinks ∈ Finset.range (n+1),
    dagTable n sources sinks * (2^(n-sources) : Nat) * (2^(n-sinks) : Nat)


end

section
universe u
def flatMasterCore : Nat → Nat
  | 0 => 0
  | n+1 => (flatStrongFormula n).toNat


def flatMasterTails : Nat → List (List (Nat × Nat) × Nat)
  | 0 => []
  | remaining+1 => ([],remaining+1) :: (List.range remaining).flatMap (fun cone =>
      (List.range (remaining-cone)).flatMap (fun limbo =>
        (flatMasterTails (remaining-cone-limbo)).map
          (fun rest => ((cone,limbo)::rest.1,rest.2))))
termination_by remaining => remaining


def flatMasterProfiles (size : Nat) : List (List (Nat × Nat) × Nat) :=
  (flatMasterTails size).filter (fun profile => !profile.1.isEmpty)


def flatMasterShell (cone limbo pool : Nat) : Nat :=
  flatMasterCone cone * flatMasterLimbo limbo pool *
    (2^pool - if limbo=0 then 1 else 0)


def flatMasterProduct (core : Nat) : List (Nat × Nat) → Nat
  | [] => flatMasterCore core
  | (cone,limbo)::rest => flatMasterProduct core rest *
      flatMasterShell (1+cone) limbo (core+(rest.map Prod.snd).sum)


def flatMaster (size : Nat) : Nat :=
  ((flatMasterProfiles size).map (fun profile =>
    flatMasterMultinomial (size-2) (flatMasterGroups profile.1 profile.2) *
      flatMasterProduct profile.2 profile.1)).sum


structure FlatMasterSpecification : Prop where
  profiles : ∀ size profile core, (profile,core) ∈ flatMasterProfiles size ↔
    profile ≠ [] ∧ 0<core ∧ size=core+(profile.map (fun pair => 1+pair.1+pair.2)).sum
  unique : ∀ size, (flatMasterProfiles size).Nodup
  allocation : ∀ size profile core, (profile,core) ∈ flatMasterProfiles size →
    flatMasterMultinomial (size-2) (flatMasterGroups profile core) *
      ((flatMasterGroups profile core).map Nat.factorial).prod = (size-2).factorial
  count : ∀ (V : Type u) (vertices : FiniteListing V) (entry second : V), second ≠ entry →
    Nat.card (FlatMasterGraphs V entry second) = flatMaster vertices.elements.length
  limbo : ∀ size pool, Nat.card (FlatMarkedLimboData (Fin size) (Fin pool)) = flatMasterLimbo size pool
  cone : ∀ size, Nat.card (FlatMarkedConeData (Sum Unit (Fin size)) (.inl ())) = flatMasterCone (size+1)
  empty : flatMaster 0 = 0 ∧ flatMaster 1 = 0

theorem flat_master_package : FlatMasterSpecification.{u} := by sorry

end

end ReducibleFlow.Statement
