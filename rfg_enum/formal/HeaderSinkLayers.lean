module
public import HeaderReachableLayers
public import AcyclicRegionAssemblies
public import LoopFactors

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}

def sumSwapLabels (A : Type u) (B : Type w) : LabelIso (Sum A B) (Sum B A) where
  forward := Sum.swap
  backward := Sum.swap
  left_inverse := by intro value; cases value <;> rfl
  right_inverse := by intro value; cases value <;> rfl

def rightSinkRequired : Sum I J → Prop
  | .inl _ => False
  | .inr _ => True

def MarkedHeaderSinks {V : Type u} {C : Type v} (owner : V → C)
    (edges : V → C → Prop) (marked : C → Prop) : Prop :=
  ∀ head, marked head → Sink (headerCondensation owner edges) head

theorem marked_header_sinks_tail_iff {V : Type u} {C : Type v} (owner : V → C)
    (edges : V → C → Prop) (marked : C → Prop) :
    MarkedHeaderSinks owner edges marked ↔
      ∀ tail head, marked (owner tail) → ¬ edges tail head := by
  constructor
  · intro sinks tail head mark edge
    exact sinks (owner tail) mark head ⟨tail, rfl, edge⟩
  · intro noExit head mark target ⟨tail, same, edge⟩
    exact noExit tail target (same.symm ▸ mark) edge

def sinkHeaderLayerEdges (core : A → I → Prop) (cross : A → J → Prop) :
    Sum A B → Sum I J → Prop
  | .inl tail, .inl head => core tail head
  | .inl tail, .inr head => cross tail head
  | .inr _, _ => False

theorem sink_header_layer_proper_iff (leftOwner : A → I) (rightOwner : B → J)
    (core : A → I → Prop) (cross : A → J → Prop) :
    ProperHeaderEdges (Sum.map leftOwner rightOwner) (sinkHeaderLayerEdges core cross) ↔
      ProperHeaderEdges leftOwner core := by
  constructor
  · intro proper tail head edge same
    exact proper (.inl tail) (.inl head) edge (congrArg Sum.inl same)
  · intro proper tail head edge same
    cases tail with
    | inl tail =>
      cases head with
      | inl head => exact proper tail head edge (Sum.inl.inj same)
      | inr head => cases same
    | inr tail => exact edge

theorem sink_header_layer_acyclic_iff (leftOwner : A → I) (rightOwner : B → J)
    (core : A → I → Prop) (cross : A → J → Prop) :
    Acyclic (headerCondensation (Sum.map leftOwner rightOwner) (sinkHeaderLayerEdges core cross)) ↔
      Acyclic (headerCondensation leftOwner core) := by
  have edges : sinkHeaderLayerEdges (B := B) core cross =
      relabeledHeaderEdges (sumSwapLabels B A) (sumSwapLabels J I)
        (reachableLayerHeaderEdges (fun _ _ => False) core cross) := by
    funext tail head
    cases tail <;> cases head <;> rfl
  rw [edges, relabeled_header_condensation (sumSwapLabels B A) (sumSwapLabels J I)
    (Sum.map rightOwner leftOwner) (Sum.map leftOwner rightOwner)
    (by intro tail; cases tail <;> rfl)]
  let iso := transportedRelationIso (sumSwapLabels J I)
    (headerCondensation (Sum.map rightOwner leftOwner)
      (reachableLayerHeaderEdges (fun _ _ => False) core cross))
  constructor
  · intro acyclic
    exact ((reachable_layer_header_acyclic_iff rightOwner leftOwner _ _ _).mp
      (graph_iso_acyclic iso.symm acyclic)).2
  · intro acyclic
    exact graph_iso_acyclic iso ((reachable_layer_header_acyclic_iff rightOwner leftOwner _ _ _).mpr
      ⟨(emptyAcyclicHeaderGraph rightOwner).property.2, acyclic⟩)

theorem sink_header_layer_marked_sinks (leftOwner : A → I) (rightOwner : B → J)
    (core : A → I → Prop) (cross : A → J → Prop) :
    MarkedHeaderSinks (Sum.map leftOwner rightOwner) (sinkHeaderLayerEdges core cross) rightSinkRequired := by
  apply (marked_header_sinks_tail_iff _ _ _).mpr
  intro tail head mark edge
  cases tail with
  | inl tail => exact mark
  | inr tail => exact edge

theorem marked_sink_layer_no_right_exit (leftOwner : A → I) (rightOwner : B → J)
    (edges : Sum A B → Sum I J → Prop)
    (sinks : MarkedHeaderSinks (Sum.map leftOwner rightOwner) edges rightSinkRequired)
    (tail : B) (head : Sum I J) : ¬ edges (.inr tail) head :=
  (marked_header_sinks_tail_iff _ _ _).mp sinks (.inr tail) head True.intro

theorem sink_header_layer_roundtrip (leftOwner : A → I) (rightOwner : B → J)
    (edges : Sum A B → Sum I J → Prop)
    (sinks : MarkedHeaderSinks (Sum.map leftOwner rightOwner) edges rightSinkRequired) :
    sinkHeaderLayerEdges (fun tail head => edges (.inl tail) (.inl head))
      (fun tail head => edges (.inl tail) (.inr head)) = edges := by
  funext tail head
  cases tail with
  | inl tail => cases head <;> rfl
  | inr tail =>
    apply propext
    exact ⟨False.elim, marked_sink_layer_no_right_exit leftOwner rightOwner edges sinks tail head⟩

end ReducibleFlow.Formal

