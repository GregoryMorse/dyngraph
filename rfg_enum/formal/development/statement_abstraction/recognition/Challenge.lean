module
public import Init.Data.Rat.Lemmas
public import Init.Data.List.Sort.Basic
/-! Independent finite-state recognition fragment only. Not the whole-paper Challenge. -/
@[expose] public section
noncomputable section
set_option maxErrors 1000
namespace ReducibleFlow.Formal
section PublicationInitialUniverses
universe u w
variable {V : Type u}
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c
/-- Strong connectivity includes every ordered pair of vertices. -/

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b
/-- Edges remaining after deletion of a vertex. -/

def dropLoop (E : V → V → Prop) (x a b : V) : Prop := E a b ∧ ¬ (a = x ∧ b = x)

abbrev Survivors (v : V) := {x : V // x ≠ v}

noncomputable def mergeMap (u v : V) (different : u ≠ v) : V → Survivors v := by
  classical
  exact fun x => if h : x = v then ⟨u, different⟩ else ⟨x, h⟩

def contractRelation (E : V → V → Prop) (u v : V) (different : u ≠ v) (a b : Survivors v) : Prop := ∃ x y, E x y ∧ mergeMap u v different x = a ∧ mergeMap u v different y = b
/-- T1 deletes an existing loop; T2 merges an actual unique predecessor edge.
The vertex removed by T2 cannot be the root. The terminal graph is the
edgeless singleton, not an arbitrary acyclic graph. -/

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

structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

end PublicationInitialUniverses
section PublicationInitialUniverses
universe u w
variable {V : Type u}
variable {V : Type u}
def inducedRelation (E : V → V → Prop) (S : V → Prop) (a b : {v : V // S v}) : Prop := E a.val b.val

end PublicationInitialUniverses
section PublicationInitialUniverses
universe u w
variable {V : Type u}
variable {V : Type u}
universe v
variable {Q : Type v}
structure LabelIso (V : Type u) (W : Type w) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w

end PublicationInitialUniverses
section PublicationInitialUniverses
universe u w
variable {V : Type u}
variable {V : Type u}
universe v
variable {Q : Type v}
variable {W : Type w}
def UndirectedSupport (E : V → V → Prop) (a b : V) : Prop :=
  a ≠ b ∧ (E a b ∨ E b a)

def RobustSupport (E : V → V → Prop) (B : V → Prop) : Prop :=
  (∃ v, B v) ∧ Strong (inducedRelation (UndirectedSupport E) B) ∧
    ∀ x, B x → Strong (inducedRelation (UndirectedSupport E) (fun v => B v ∧ v ≠ x))

end PublicationInitialUniverses
section PublicationInitialUniverses
universe u w
variable {V : Type u}
variable {V : Type u}
universe v
variable {Q : Type v}
variable {W : Type w}
open Classical
variable {W : Type w}
section PublicationEquivariantBurnside
set_option autoImplicit false
universe p z q c d e f r s t
open Classical
section
variable {V : Type u} {W : Type w}
def transportedRelation (iso : LabelIso V W) (E : V → V → Prop) (a b : W) : Prop :=
  E (iso.backward a) (iso.backward b)

end
end PublicationEquivariantBurnside
section PublicationFinalAllValid
set_option autoImplicit false
universe p z q c d e f r s t
open Classical
section
variable {A B L R : Type}
inductive ElectionSPNetworkExpression where
  | unit
  | edge (state : Fin 3)
  | series (first second : ElectionSPNetworkExpression)
  | parallel (first second : ElectionSPNetworkExpression)
  | add (forward backward : Bool) (body : ElectionSPNetworkExpression)
  | exchange (body : ElectionSPNetworkExpression)

def electionSPSeedBoolRelation (state : Option (Fin 3)) : Sum (Fin 2) (Fin 0) → Sum (Fin 2) (Fin 0) → Bool
  | Sum.inl first,Sum.inl second => match state with
    | none => false
    | some mode => decide ((first.val=0 ∧ second.val=1 ∧ (mode.val=0 ∨ mode.val=2)) ∨
        (first.val=1 ∧ second.val=0 ∧ (mode.val=1 ∨ mode.val=2)))
  | Sum.inr absent,_ => Fin.elim0 absent
  | _,Sum.inr absent => Fin.elim0 absent

def ElectionSPNetworkInterior : ElectionSPNetworkExpression → Type
  | .unit | .edge _ => Fin 0
  | .parallel first second => Sum (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second)
  | .series first second => Sum (Fin 1) (Sum (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second))
  | .add _ _ body | .exchange body => ElectionSPNetworkInterior body

abbrev ElectionSPNetworkCarrier (expression : ElectionSPNetworkExpression) :=
  Sum (Fin 2) (ElectionSPNetworkInterior expression)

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
variable {L R L' R' : Type}
abbrev ElectionMSOSeriesCarrier (L R : Type) := Sum (Fin 3) (Sum L R)

def electionMSOSeriesLeftEmbedding : Sum (Fin 2) L → ElectionMSOSeriesCarrier L R
  | .inl pole => if pole.val=0 then .inl 0 else .inl 1
  | .inr vertex => .inr (.inl vertex)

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
variable {V C : Type}
def electionOriginalPoleClosure (edges : V → V → Prop) (first second : V)
    (forward backward : Bool) (a b : V) : Prop :=
  edges a b ∨ (forward=true ∧ a=first ∧ b=second) ∨ (backward=true ∧ a=second ∧ b=first)

end
section
variable {A B L R : Type}
def electionSPPoleSwapCoordinate : Sum (Fin 2) A → Sum (Fin 2) A
  | Sum.inl pole => if pole.val=0 then Sum.inl 1 else Sum.inl 0
  | Sum.inr value => Sum.inr value

theorem election_sp_states_ENTIRE_swap_coordinate_twice (vertex : Sum (Fin 2) A) : electionSPPoleSwapCoordinate (electionSPPoleSwapCoordinate vertex)=vertex := by sorry

def electionSPPoleSwapLabels (A : Type) : LabelIso (Sum (Fin 2) A) (Sum (Fin 2) A) :=
  ⟨electionSPPoleSwapCoordinate,electionSPPoleSwapCoordinate,
    election_sp_states_ENTIRE_swap_coordinate_twice,election_sp_states_ENTIRE_swap_coordinate_twice⟩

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
variable {V C : Type}
def ElectionOriginalProperBlockCondition (edges : V → V → Prop) : Prop :=
  ((∀ vertex,¬edges vertex vertex) ∧ Strong edges ∧ RobustSupport edges (fun _ => True) ∧
    ∀ root,T1T2Collapse edges root) ∧ ∃ a b : V,a≠b

end
end PublicationFinalAllValid
end PublicationInitialUniverses
section PublicationInitialUniverses
universe u w v
variable {V : Type u} {Q : Type v} {W : Type w}
open Classical
section PublicationFinalLayerDP
set_option autoImplicit false
universe p z q c d e f r s t
open Classical
theorem publication_final_network_interior_unit : ElectionSPNetworkInterior .unit = Fin 0 := by sorry

theorem publication_final_network_interior_edge (state : Fin 3) : ElectionSPNetworkInterior (.edge state) = Fin 0 := by sorry

theorem publication_final_network_interior_parallel (first second : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.parallel first second) = Sum
    (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second) := by sorry

theorem publication_final_network_interior_series (first second : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.series first second) = Sum (Fin 1) (Sum
    (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second)) := by sorry

theorem publication_final_network_interior_add (forward backward : Bool) (body : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.add forward backward body) =
    ElectionSPNetworkInterior body := by sorry

theorem publication_final_network_interior_exchange (body : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.exchange body) = ElectionSPNetworkInterior body := by sorry

theorem publication_final_network_graph_unit : electionSPNetworkGraph .unit = (fun first second => electionSPSeedBoolRelation none first second=true) := by sorry

theorem publication_final_network_graph_edge (state : Fin 3) : electionSPNetworkGraph (.edge state) = (fun first second => electionSPSeedBoolRelation (some state) first
    second=true) := by sorry

theorem publication_final_network_graph_parallel (first second : ElectionSPNetworkExpression) : electionSPNetworkGraph (.parallel first second) = electionMSOParallelUnion 2
    (electionSPNetworkGraph first) (electionSPNetworkGraph second) := by sorry

theorem publication_final_network_graph_series (first second : ElectionSPNetworkExpression) : electionSPNetworkGraph (.series first second) = transportedRelation
    (electionSPSeriesNormalization (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second)) (electionMSOSeriesUnion (electionSPNetworkGraph first)
    (electionSPNetworkGraph second)) := by sorry

theorem publication_final_network_graph_add (forward backward : Bool) (body : ElectionSPNetworkExpression) : electionSPNetworkGraph (.add forward backward body) =
    electionOriginalPoleClosure (electionSPNetworkGraph body) (.inl 0) (.inl 1) forward backward := by sorry

theorem publication_final_network_graph_exchange (body : ElectionSPNetworkExpression) : electionSPNetworkGraph (.exchange body) = transportedRelation (electionSPPoleSwapLabels
    (ElectionSPNetworkInterior body)) (electionSPNetworkGraph body) := by sorry

section
variable {L R : Type}
theorem publication_final_mso_left_pole (pole : Fin 2) : @electionMSOSeriesLeftEmbedding L R (.inl pole) = if pole.val=0 then .inl 0 else .inl 1 := by sorry

theorem publication_final_mso_left_value (value : L) : @electionMSOSeriesLeftEmbedding L R (.inr value) = .inr (.inl value) := by sorry

theorem publication_final_mso_right_pole (pole : Fin 2) : @electionMSOSeriesRightEmbedding L R (.inl pole) = if pole.val=0 then .inl 1 else .inl 2 := by sorry

theorem publication_final_mso_right_value (value : R) : @electionMSOSeriesRightEmbedding L R (.inr value) = .inr (.inr value) := by sorry

end
section
variable {A : Type}
theorem publication_final_pole_swap_pole (pole : Fin 2) : @electionSPPoleSwapCoordinate A (Sum.inl pole) = if pole.val=0 then Sum.inl 1 else Sum.inl 0 := by sorry

theorem publication_final_pole_swap_value (value : A) : electionSPPoleSwapCoordinate (Sum.inr value) = Sum.inr value := by sorry

end
theorem publication_final_series_normalization_pole_zero (L R : Type) : (electionSPSeriesNormalization L R).forward (Sum.inl 0) = Sum.inl 0 := by sorry

theorem publication_final_series_normalization_pole_one (L R : Type) : (electionSPSeriesNormalization L R).forward (Sum.inl 1) = Sum.inr (Sum.inl 0) := by sorry

theorem publication_final_series_normalization_pole_two (L R : Type) : (electionSPSeriesNormalization L R).forward (Sum.inl 2) = Sum.inl 1 := by sorry

theorem publication_final_series_normalization_left (L R : Type) (value : L) : (electionSPSeriesNormalization L R).forward (Sum.inr (Sum.inl value)) = Sum.inr (Sum.inr (Sum.inl
    value)) := by sorry

theorem publication_final_series_normalization_right (L R : Type) (value : R) : (electionSPSeriesNormalization L R).forward (Sum.inr (Sum.inr value)) = Sum.inr (Sum.inr (Sum.inr
    value)) := by sorry

end PublicationFinalLayerDP
end PublicationInitialUniverses
end ReducibleFlow.Formal
end
end
@[expose] public section
namespace ReducibleFlow.Publication
open ReducibleFlow.Formal

/-- A literal finite-state recognizer for two-pole network expressions.
The finite, duplicate-free state listing and decision procedure are data.
The expression evaluation below is structural recursion, not an oracle. -/
structure FiniteNetworkRecognizer where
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

def FiniteNetworkRecognizer.evaluate (machine : FiniteNetworkRecognizer) :
    ElectionSPNetworkExpression → machine.State
  | .unit => machine.unit
  | .edge state => machine.edge state
  | .series first second => machine.series (machine.evaluate first) (machine.evaluate second)
  | .parallel first second => machine.parallel (machine.evaluate first) (machine.evaluate second)
  | .add forward backward body => machine.add forward backward (machine.evaluate body)
  | .exchange body => machine.exchange (machine.evaluate body)

theorem finite_network_recognizer_exists :
    ∃ machine : FiniteNetworkRecognizer,
      ∀ expression : ElectionSPNetworkExpression,
        machine.accept (machine.evaluate expression) = true ↔
          ElectionOriginalProperBlockCondition (electionSPNetworkGraph expression) := by sorry
end ReducibleFlow.Publication
