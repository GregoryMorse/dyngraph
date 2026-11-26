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
universe u w
variable {A : Type u} {B : Type w}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

end

section
variable {A B L R : Type}
inductive ElectionSPNetworkExpression where
  | unit
  | edge (state : Fin 3)
  | series (first second : ElectionSPNetworkExpression)
  | parallel (first second : ElectionSPNetworkExpression)
  | add (forward backward : Bool) (body : ElectionSPNetworkExpression)
  | exchange (body : ElectionSPNetworkExpression)

def ElectionSPNetworkInterior : ElectionSPNetworkExpression → Type
  | .unit | .edge _ => Fin 0
  | .parallel first second => Sum (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second)
  | .series first second => Sum (Fin 1) (Sum (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second))
  | .add _ _ body | .exchange body => ElectionSPNetworkInterior body

abbrev ElectionSPNetworkCarrier (expression : ElectionSPNetworkExpression) :=
  Sum (Fin 2) (ElectionSPNetworkInterior expression)

end

section
variable {V C : Type}
def electionOriginalPoleClosure (edges : V → V → Prop) (first second : V)
    (forward backward : Bool) (a b : V) : Prop :=
  edges a b ∨ (forward=true ∧ a=first ∧ b=second) ∨ (backward=true ∧ a=second ∧ b=first)

end

section
variable {L R L' R' : Type}
abbrev ElectionMSOSeriesCarrier (L R : Type) := Sum (Fin 3) (Sum L R)

end

section
variable {A B L R : Type}
def electionSPSeedBoolRelation (state : Option (Fin 3)) : Sum (Fin 2) (Fin 0) → Sum (Fin 2) (Fin 0) → Bool
  | Sum.inl first,Sum.inl second => match state with
    | none => false
    | some mode => decide ((first.val=0 ∧ second.val=1 ∧ (mode.val=0 ∨ mode.val=2)) ∨
        (first.val=1 ∧ second.val=0 ∧ (mode.val=1 ∨ mode.val=2)))
  | Sum.inr absent,_ => Fin.elim0 absent
  | _,Sum.inr absent => Fin.elim0 absent

end

section
universe u w
variable {V : Type u} {W : Type w}
structure LabelIso (V : Type u) (W : Type w) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w

def transportedRelation (iso : LabelIso V W) (E : V → V → Prop) (a b : W) : Prop :=
  E (iso.backward a) (iso.backward b)

end

section
variable {L R L' R' : Type}
def electionMSOSeriesLeftProjection : ElectionMSOSeriesCarrier L R → Sum (Fin 2) L
  | .inl pole => if pole.val=0 then .inl 0 else .inl 1
  | .inr (.inl vertex) => .inr vertex
  | .inr (.inr _) => .inl 1

def electionMSOSeriesOuterPole (pole : Fin 2) : Fin 3 := if pole.val=0 then 0 else 2

def electionMSOSeriesLeftEmbedding : Sum (Fin 2) L → ElectionMSOSeriesCarrier L R
  | .inl pole => if pole.val=0 then .inl 0 else .inl 1
  | .inr vertex => .inr (.inl vertex)

end

section
variable {A B L R : Type}
def electionSPPoleSwapCoordinate : Sum (Fin 2) A → Sum (Fin 2) A
  | Sum.inl pole => if pole.val=0 then Sum.inl 1 else Sum.inl 0
  | Sum.inr value => Sum.inr value

theorem election_sp_states_ENTIRE_swap_coordinate_twice (vertex : Sum (Fin 2) A) :
    electionSPPoleSwapCoordinate (electionSPPoleSwapCoordinate vertex)=vertex := by sorry

def electionSPPoleSwapLabels (A : Type) : LabelIso (Sum (Fin 2) A) (Sum (Fin 2) A) :=
  ⟨electionSPPoleSwapCoordinate,electionSPPoleSwapCoordinate,
    election_sp_states_ENTIRE_swap_coordinate_twice,election_sp_states_ENTIRE_swap_coordinate_twice⟩


end

section
variable {L R L' R' : Type}
def electionMSOSeriesRightEmbedding : Sum (Fin 2) R → ElectionMSOSeriesCarrier L R
  | .inl pole => if pole.val=0 then .inl 1 else .inl 2
  | .inr vertex => .inr (.inr vertex)

def electionMSOSeriesUnion
    (left : Sum (Fin 2) L → Sum (Fin 2) L → Prop)
    (right : Sum (Fin 2) R → Sum (Fin 2) R → Prop)
    (first second : ElectionMSOSeriesCarrier L R) : Prop :=
  (∃ a b,electionMSOSeriesLeftEmbedding a=first ∧ electionMSOSeriesLeftEmbedding b=second ∧ left a b) ∨
  (∃ a b,electionMSOSeriesRightEmbedding a=first ∧ electionMSOSeriesRightEmbedding b=second ∧ right a b)

end

section
variable {V W L R L' R' : Type}
abbrev ElectionMSOParallelCarrier (poles : Nat) (L R : Type) := Sum (Fin poles) (Sum L R)

def electionMSOParallelLeftEmbedding (poles : Nat) : Sum (Fin poles) L → ElectionMSOParallelCarrier poles L R
  | .inl pole => .inl pole
  | .inr vertex => .inr (.inl vertex)

def electionMSOParallelRightEmbedding (poles : Nat) : Sum (Fin poles) R → ElectionMSOParallelCarrier poles L R
  | .inl pole => .inl pole
  | .inr vertex => .inr (.inr vertex)

def electionMSOParallelUnion (poles : Nat)
    (left : Sum (Fin poles) L → Sum (Fin poles) L → Prop)
    (right : Sum (Fin poles) R → Sum (Fin poles) R → Prop)
    (first second : ElectionMSOParallelCarrier poles L R) : Prop :=
  (∃ a b,electionMSOParallelLeftEmbedding poles a=first ∧ electionMSOParallelLeftEmbedding poles b=second ∧ left a b) ∨
  (∃ a b,electionMSOParallelRightEmbedding poles a=first ∧ electionMSOParallelRightEmbedding poles b=second ∧ right a b)

end

section
variable {U : Type}
def electionPhysicalParallelInteriorLabels {W : Type} (labels : LabelIso U W) :
    LabelIso (Sum (Fin 2) U) (Sum (Fin 2) W) where
  forward vertex := match vertex with
    | Sum.inl pole => Sum.inl pole
    | Sum.inr value => Sum.inr (labels.forward value)
  backward vertex := match vertex with
    | Sum.inl pole => Sum.inl pole
    | Sum.inr value => Sum.inr (labels.backward value)
  left_inverse vertex := by cases vertex <;> simp only [labels.left_inverse]
  right_inverse vertex := by cases vertex <;> simp only [labels.right_inverse]


end

section
universe u w z
variable {V : Type u} {W : Type w} {U : Type z}
def LabelIso.trans (first : LabelIso V W) (second : LabelIso W U) : LabelIso V U where
  forward := fun v => second.forward (first.forward v)
  backward := fun v => first.backward (second.backward v)
  left_inverse := by
    intro v
    rw [second.left_inverse, first.left_inverse]
  right_inverse := by
    intro v
    rw [first.right_inverse, second.right_inverse]

end

section
universe u
variable {V : Type u}
def UndirectedSupport (E : V → V → Prop) (a b : V) : Prop :=
  a ≠ b ∧ (E a b ∨ E b a)

def inside (E : V → V → Prop) (S : V → Prop) (a b : V) : Prop :=
  S a ∧ S b ∧ E a b


inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

inductive K4Label where
  | zero | one | two | three
  deriving DecidableEq


structure K4MinorModel (H : V → V → Prop) where
  branch : K4Label → V → Prop
  nonempty : ∀ i, ∃ v, branch i v
  connected : ∀ i a b, branch i a → branch i b → Reach (inside H (branch i)) a b
  disjoint : ∀ i j, i ≠ j → ∀ v, branch i v → branch j v → False
  adjacent : ∀ i j, i ≠ j → ∃ a b, branch i a ∧ branch j b ∧ H a b

def NoK4Minor (H : V → V → Prop) : Prop := ¬ Nonempty (K4MinorModel H)

end

section
universe u w
variable {V : Type u} {W : Type w}
def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

end

section
universe u
variable {V : Type u}
def inducedRelation (E : V → V → Prop) (S : V → Prop)
    (a b : {v : V // S v}) : Prop := E a.val b.val

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def RobustSupport (E : V → V → Prop) (B : V → Prop) : Prop :=
  (∃ v, B v) ∧ Strong (inducedRelation (UndirectedSupport E) B) ∧
    ∀ x, B x → Strong (inducedRelation (UndirectedSupport E) (fun v => B v ∧ v ≠ x))

end

section
variable {U : Type}
def ElectionPhysicalTwoTerminalDomain (edges : Sum (Fin 2) U → Sum (Fin 2) U → Prop) : Prop :=
  Loopless edges ∧
  RobustSupport (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) true true) (fun _ => True) ∧
  NoK4Minor (UndirectedSupport (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) true true))

abbrev ElectionSPFixedPoleFlags (exchange : Bool) :=
  {flags : Bool × Bool // (if exchange then flags.snd else flags.fst)=flags.fst ∧
    (if exchange then flags.fst else flags.snd)=flags.snd}

end

section
universe u
variable {V : Type u}
def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


end

section
variable {U : Type}
def ElectionPhysicalTerminalSeparator (edges : Sum (Fin 2) U → Sum (Fin 2) U → Prop) (joint : U) : Prop :=
  ¬ Reach (deleteVertex (UndirectedSupport edges) (Sum.inr joint)) (Sum.inl 0) (Sum.inl 1)

abbrev ElectionSPTerminalIrreducibleFactor (U : Type) :=
  {E : Sum (Fin 2) U → Sum (Fin 2) U → Prop // ElectionPhysicalTwoTerminalDomain E ∧
    Strong (UndirectedSupport E) ∧ ∀ joint,¬ElectionPhysicalTerminalSeparator E joint}

def electionPhysicalParallelInterior (edges : Sum (Fin 2) U → Sum (Fin 2) U → Prop) (a b : U) : Prop :=
  edges (Sum.inr a) (Sum.inr b) ∨ edges (Sum.inr b) (Sum.inr a)

end

section
universe u
variable {V : Type u}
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
variable {V C : Type}
def ElectionOriginalProperBlockCondition (edges : V → V → Prop) : Prop :=
  ((∀ vertex,¬edges vertex vertex) ∧ Strong edges ∧ RobustSupport edges (fun _ => True) ∧
    ∀ root,T1T2Collapse edges root) ∧ ∃ a b : V,a≠b

end

section
variable {L R L' R' : Type}
theorem election_mso_series_ENTIRE_three_boundary_cases (pole : Fin 3) : pole=0 ∨ pole=1 ∨ pole=2 := by sorry

theorem election_mso_series_ENTIRE_two_pole_cases (pole : Fin 2) : pole=0 ∨ pole=1 := by sorry

end

section
variable {A B L R : Type}
def electionSPSeriesNormalization (L R : Type) :
    LabelIso (ElectionMSOSeriesCarrier L R) (Sum (Fin 2) (Sum (Fin 1) (Sum L R))) where
  forward vertex := match vertex with
    | Sum.inl pole => if pole.val=0 then Sum.inl 0 else if pole.val=1 then Sum.inr (Sum.inl 0) else Sum.inl 1
    | Sum.inr (Sum.inl value) => Sum.inr (Sum.inr (Sum.inl value))
    | Sum.inr (Sum.inr value) => Sum.inr (Sum.inr (Sum.inr value))
  backward vertex := match vertex with
    | Sum.inl pole => if pole.val=0 then Sum.inl 0 else Sum.inl 2
    | Sum.inr (Sum.inl _) => Sum.inl 1
    | Sum.inr (Sum.inr (Sum.inl value)) => Sum.inr (Sum.inl value)
    | Sum.inr (Sum.inr (Sum.inr value)) => Sum.inr (Sum.inr value)
  left_inverse vertex := by
    rcases vertex with pole | (value | value)
    · rcases election_mso_series_ENTIRE_three_boundary_cases pole with rfl | rfl | rfl <;> rfl
    · rfl
    · rfl
  right_inverse vertex := by
    rcases vertex with pole | (joint | (value | value))
    · rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> rfl
    · have same : joint=(0 : Fin 1) := Fin.ext (by omega)
      subst joint
      rfl
    · rfl
    · rfl

noncomputable def electionSPNetworkGraph : (expression : ElectionSPNetworkExpression) →
    ElectionSPNetworkCarrier expression → ElectionSPNetworkCarrier expression → Prop
  | .unit => fun first second => electionSPSeedBoolRelation none first second=true
  | .edge state => fun first second => electionSPSeedBoolRelation (some state) first second=true
  | .parallel first second => electionMSOParallelUnion 2 (electionSPNetworkGraph first) (electionSPNetworkGraph second)
  | .series first second => transportedRelation
      (electionSPSeriesNormalization (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second))
      (electionMSOSeriesUnion (electionSPNetworkGraph first) (electionSPNetworkGraph second))
  | .add forward backward body => electionOriginalPoleClosure (electionSPNetworkGraph body) (Sum.inl 0) (Sum.inl 1) forward backward
  | .exchange body => transportedRelation (electionSPPoleSwapLabels (ElectionSPNetworkInterior body)) (electionSPNetworkGraph body)

end

section
variable {U W L R I : Type}
structure ElectionSPPhysicalRepresentation (edges : Sum (Fin 2) U → Sum (Fin 2) U → Prop) where
  expression : ElectionSPNetworkExpression
  labels : LabelIso U (ElectionSPNetworkInterior expression)
  edge_iff : ∀ a b, edges a b ↔ electionSPNetworkGraph expression
    ((electionPhysicalParallelInteriorLabels labels).forward a)
    ((electionPhysicalParallelInteriorLabels labels).forward b)

end

section

theorem network_interior_unit : ElectionSPNetworkInterior .unit = Fin 0 := by sorry

theorem network_interior_edge (mode : Fin 3) : ElectionSPNetworkInterior (.edge mode) = Fin 0 := by sorry

theorem network_interior_series (left right : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.series left right) =
      Sum (Fin 1) (Sum (ElectionSPNetworkInterior left) (ElectionSPNetworkInterior right)) := by sorry

theorem network_interior_parallel (left right : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.parallel left right) =
      Sum (ElectionSPNetworkInterior left) (ElectionSPNetworkInterior right) := by sorry

theorem network_interior_add (forward backward : Bool) (body : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.add forward backward body) = ElectionSPNetworkInterior body := by sorry

theorem network_interior_exchange (body : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.exchange body) = ElectionSPNetworkInterior body := by sorry

theorem network_graph_unit : electionSPNetworkGraph .unit =
    (fun a b => electionSPSeedBoolRelation none a b = true) := by sorry

theorem network_graph_edge (mode : Fin 3) : electionSPNetworkGraph (.edge mode) =
    (fun a b => electionSPSeedBoolRelation (some mode) a b = true) := by sorry

theorem network_graph_series (left right : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.series left right) = transportedRelation
      (electionSPSeriesNormalization (ElectionSPNetworkInterior left) (ElectionSPNetworkInterior right))
      (electionMSOSeriesUnion (electionSPNetworkGraph left) (electionSPNetworkGraph right)) := by sorry

theorem network_graph_parallel (left right : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.parallel left right) =
      electionMSOParallelUnion 2 (electionSPNetworkGraph left) (electionSPNetworkGraph right) := by sorry

theorem network_graph_add (forward backward : Bool) (body : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.add forward backward body) =
      electionOriginalPoleClosure (electionSPNetworkGraph body) (.inl 0) (.inl 1) forward backward := by sorry

theorem network_graph_exchange (body : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.exchange body) = transportedRelation
      (electionSPPoleSwapLabels (ElectionSPNetworkInterior body)) (electionSPNetworkGraph body) := by sorry

theorem network_series_left_pole (L R : Type) (pole : Fin 2) :
    @electionMSOSeriesLeftEmbedding L R (.inl pole) = if pole.val=0 then .inl 0 else .inl 1 := by sorry

theorem network_series_left_value (L R : Type) (value : L) :
    @electionMSOSeriesLeftEmbedding L R (.inr value) = .inr (.inl value) := by sorry

theorem network_series_right_pole (L R : Type) (pole : Fin 2) :
    @electionMSOSeriesRightEmbedding L R (.inl pole) = if pole.val=0 then .inl 1 else .inl 2 := by sorry

theorem network_series_right_value (L R : Type) (value : R) :
    @electionMSOSeriesRightEmbedding L R (.inr value) = .inr (.inr value) := by sorry

theorem network_swap_pole (A : Type) (pole : Fin 2) :
    @electionSPPoleSwapCoordinate A (.inl pole) = if pole.val=0 then .inl 1 else .inl 0 := by sorry

theorem network_swap_value (A : Type) (value : A) :
    electionSPPoleSwapCoordinate (.inr value) = .inr value := by sorry

theorem network_normalize_zero (L R : Type) :
    (electionSPSeriesNormalization L R).forward (.inl 0) = .inl 0 := by sorry

theorem network_normalize_one (L R : Type) :
    (electionSPSeriesNormalization L R).forward (.inl 1) = .inr (.inl 0) := by sorry

theorem network_normalize_two (L R : Type) :
    (electionSPSeriesNormalization L R).forward (.inl 2) = .inl 1 := by sorry

theorem network_normalize_left (L R : Type) (value : L) :
    (electionSPSeriesNormalization L R).forward (.inr (.inl value)) = .inr (.inr (.inl value)) := by sorry

theorem network_normalize_right (L R : Type) (value : R) :
    (electionSPSeriesNormalization L R).forward (.inr (.inr value)) = .inr (.inr (.inr value)) := by sorry

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
section

structure NetworkRecognizer where
  State : Type
  states : FiniteListing State
  equality : DecidableEq State
  unit : State
  edge : Fin 3 → State
  series : State → State → State
  parallel : State → State → State
  add : Bool → Bool → State → State
  exchange : State → State
  accept : State → Bool


def NetworkRecognizer.evaluate (machine : NetworkRecognizer) :
    ElectionSPNetworkExpression → machine.State
  | .unit => machine.unit
  | .edge state => machine.edge state
  | .series first second => machine.series (machine.evaluate first) (machine.evaluate second)
  | .parallel first second => machine.parallel (machine.evaluate first) (machine.evaluate second)
  | .add forward backward body => machine.add forward backward (machine.evaluate body)
  | .exchange body => machine.exchange (machine.evaluate body)


structure NetworkAlgebraLaws (machine : NetworkRecognizer) : Prop where
  reachable : ∀ state, ∃ expression, machine.evaluate expression = state
  parallel_comm : ∀ a b, machine.parallel a b = machine.parallel b a
  parallel_assoc : ∀ a b c,
    machine.parallel (machine.parallel a b) c = machine.parallel a (machine.parallel b c)
  parallel_unit_left : ∀ a, machine.parallel machine.unit a = a
  parallel_unit_right : ∀ a, machine.parallel a machine.unit = a
  series_assoc : ∀ a b c,
    machine.series (machine.series a b) c = machine.series a (machine.series b c)
  exchange_involution : ∀ a, machine.exchange (machine.exchange a) = a
  exchange_parallel : ∀ a b, machine.exchange (machine.parallel a b) =
    machine.parallel (machine.exchange a) (machine.exchange b)
  exchange_series : ∀ a b, machine.exchange (machine.series a b) =
    machine.series (machine.exchange b) (machine.exchange a)


def NetworkSeriesCondition {V : Type} (edges : Sum (Fin 2) V → Sum (Fin 2) V → Prop) : Prop :=
  let first : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
  let last : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
  ElectionPhysicalTwoTerminalDomain edges ∧ Nonempty V ∧ Strong (electionPhysicalParallelInterior edges) ∧
    ¬edges (Sum.inl first) (Sum.inl last) ∧ ¬edges (Sum.inl last) (Sum.inl first)


def NetworkRealizes (machine : NetworkRecognizer) {V : Type}
    (edges : Sum (Fin 2) V → Sum (Fin 2) V → Prop) (state : machine.State) : Prop :=
  ∃ model : ElectionSPPhysicalRepresentation edges, machine.evaluate model.expression = state


def networkPoleAction {V : Type} (exchange : Bool) (action : LabelIso V V) :
    LabelIso (Sum (Fin 2) V) (Sum (Fin 2) V) :=
  Bool.casesOn exchange (electionPhysicalParallelInteriorLabels action)
    ((electionSPPoleSwapLabels V).trans (electionPhysicalParallelInteriorLabels action))


abbrev NetworkFixedFactors {V : Type} (Family : Type)
    (edges : Family → Sum (Fin 2) V → Sum (Fin 2) V → Prop)
    (action : LabelIso V V) (exchange : Bool) :=
  {graph : Family // transportedRelation (networkPoleAction exchange action) (edges graph) = edges graph}


def networkPhysicalSet (machine : NetworkRecognizer) {V : Type}
    (action : LabelIso V V) (exchange : Bool) (state : machine.State) : Nat :=
  let first : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
  let last : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
  Nat.card {graph : {graph : NetworkFixedFactors
      {G : Sum (Fin 2) V → Sum (Fin 2) V → Prop // ElectionPhysicalTwoTerminalDomain G}
      Subtype.val action exchange //
        ¬graph.val.val (Sum.inl first) (Sum.inl last) ∧ ¬graph.val.val (Sum.inl last) (Sum.inl first)} //
    NetworkRealizes machine graph.val.val.val state}


end

section
universe u v
def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

end

section

def networkPhysicalGamma (machine : NetworkRecognizer) {V : Type}
    (action : LabelIso V V) (exchange : Bool) (state : machine.State) : Nat :=
  Nat.card {graph : NetworkFixedFactors (ElectionSPTerminalIrreducibleFactor V)
      Subtype.val action exchange //
    NetworkRealizes machine graph.val.val state}


def networkPhysicalSeries (machine : NetworkRecognizer) {V : Type}
    (action : LabelIso V V) (exchange : Bool) (state : machine.State) : Nat :=
  Nat.card {graph : NetworkFixedFactors
      {G : Sum (Fin 2) V → Sum (Fin 2) V → Prop // NetworkSeriesCondition G}
      Subtype.val action exchange //
    NetworkRealizes machine graph.val.val state}


structure NetworkAlgebraSemantics (machine : NetworkRecognizer) : Prop where
  accept : ∀ expression, machine.accept (machine.evaluate expression) = true ↔
    ElectionOriginalProperBlockCondition (electionSPNetworkGraph expression)
  closures : ∀ expression forward backward,
    machine.accept (machine.add forward backward (machine.evaluate expression)) = true ↔
      ElectionOriginalProperBlockCondition
        (electionSPNetworkGraph (.add forward backward expression))


theorem network_state_finite (machine : NetworkRecognizer) : Finite machine.State := by sorry

def networkClosureTotal (machine : NetworkRecognizer) (exchange : Bool)
    (sets : machine.State → Nat) (target : machine.State) : Nat :=
  letI := network_state_finite machine
  populationSum (fun flags : ElectionSPFixedPoleFlags exchange => populationSum
    (fun state : {state : machine.State // machine.add flags.val.1 flags.val.2 state = target} =>
      sets state.val))


def networkGammaCell (machine : NetworkRecognizer) (mass : Nat) (exchange : Bool)
    (series sets : machine.State → Nat) (target : machine.State) : Nat := by
  classical
  exact networkClosureTotal machine exchange sets target - series target -
    (if mass = 0 ∧ machine.unit = target then 1 else 0)


structure NetworkPhysicalSpecification (machine : NetworkRecognizer) : Prop where
  coverage : ∀ (V : Type) [Finite V] (edges : Sum (Fin 2) V → Sum (Fin 2) V → Prop),
    ElectionPhysicalTwoTerminalDomain edges → Nonempty (ElectionSPPhysicalRepresentation edges)
  consistent : ∀ (V : Type) (edges : Sum (Fin 2) V → Sum (Fin 2) V → Prop)
      (first second : ElectionSPPhysicalRepresentation edges),
    machine.evaluate first.expression = machine.evaluate second.expression
  gamma : ∀ (V : Type) [Finite V] (action : LabelIso V V) exchange (state : machine.State),
    networkGammaCell machine (Nat.card V) exchange
      (networkPhysicalSeries machine action exchange)
      (networkPhysicalSet machine action exchange) state =
      networkPhysicalGamma machine action exchange state


def FinitePhysicalCountingAlgebra : Prop := ∃ machine : NetworkRecognizer,
  NetworkAlgebraLaws machine ∧ NetworkAlgebraSemantics machine ∧ NetworkPhysicalSpecification machine

theorem finite_physical_counting_algebra_package : FinitePhysicalCountingAlgebra := by sorry

end

end ReducibleFlow.Statement
