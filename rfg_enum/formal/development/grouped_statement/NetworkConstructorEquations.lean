module
public import NetworkRecognitionModels

/-! Exhaustive equations for the six literal constructor maps. Selecting
these definitions and all their equations makes the interface independent
of compiler-generated matcher sharing and inverse-proof metadata. There
are no data holes and no free graph/count interpretation. -/
@[expose] public section
namespace ReducibleFlow.Formal

theorem network_interior_unit : ElectionSPNetworkInterior .unit = Fin 0 := rfl
theorem network_interior_edge (mode : Fin 3) : ElectionSPNetworkInterior (.edge mode) = Fin 0 := rfl
theorem network_interior_series (left right : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.series left right) =
      Sum (Fin 1) (Sum (ElectionSPNetworkInterior left) (ElectionSPNetworkInterior right)) := rfl
theorem network_interior_parallel (left right : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.parallel left right) =
      Sum (ElectionSPNetworkInterior left) (ElectionSPNetworkInterior right) := rfl
theorem network_interior_add (forward backward : Bool) (body : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.add forward backward body) = ElectionSPNetworkInterior body := rfl
theorem network_interior_exchange (body : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.exchange body) = ElectionSPNetworkInterior body := rfl

theorem network_graph_unit : electionSPNetworkGraph .unit =
    (fun a b => electionSPSeedBoolRelation none a b = true) := rfl
theorem network_graph_edge (mode : Fin 3) : electionSPNetworkGraph (.edge mode) =
    (fun a b => electionSPSeedBoolRelation (some mode) a b = true) := rfl
theorem network_graph_series (left right : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.series left right) = transportedRelation
      (electionSPSeriesNormalization (ElectionSPNetworkInterior left) (ElectionSPNetworkInterior right))
      (electionMSOSeriesUnion (electionSPNetworkGraph left) (electionSPNetworkGraph right)) := rfl
theorem network_graph_parallel (left right : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.parallel left right) =
      electionMSOParallelUnion 2 (electionSPNetworkGraph left) (electionSPNetworkGraph right) := rfl
theorem network_graph_add (forward backward : Bool) (body : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.add forward backward body) =
      electionOriginalPoleClosure (electionSPNetworkGraph body) (.inl 0) (.inl 1) forward backward := rfl
theorem network_graph_exchange (body : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.exchange body) = transportedRelation
      (electionSPPoleSwapLabels (ElectionSPNetworkInterior body)) (electionSPNetworkGraph body) := rfl

theorem network_series_left_pole (L R : Type) (pole : Fin 2) :
    @electionMSOSeriesLeftEmbedding L R (.inl pole) = if pole.val=0 then .inl 0 else .inl 1 := rfl
theorem network_series_left_value (L R : Type) (value : L) :
    @electionMSOSeriesLeftEmbedding L R (.inr value) = .inr (.inl value) := rfl
theorem network_series_right_pole (L R : Type) (pole : Fin 2) :
    @electionMSOSeriesRightEmbedding L R (.inl pole) = if pole.val=0 then .inl 1 else .inl 2 := rfl
theorem network_series_right_value (L R : Type) (value : R) :
    @electionMSOSeriesRightEmbedding L R (.inr value) = .inr (.inr value) := rfl
theorem network_swap_pole (A : Type) (pole : Fin 2) :
    @electionSPPoleSwapCoordinate A (.inl pole) = if pole.val=0 then .inl 1 else .inl 0 := rfl
theorem network_swap_value (A : Type) (value : A) :
    electionSPPoleSwapCoordinate (.inr value) = .inr value := rfl

theorem network_normalize_zero (L R : Type) :
    (electionSPSeriesNormalization L R).forward (.inl 0) = .inl 0 := rfl
theorem network_normalize_one (L R : Type) :
    (electionSPSeriesNormalization L R).forward (.inl 1) = .inr (.inl 0) := rfl
theorem network_normalize_two (L R : Type) :
    (electionSPSeriesNormalization L R).forward (.inl 2) = .inl 1 := rfl
theorem network_normalize_left (L R : Type) (value : L) :
    (electionSPSeriesNormalization L R).forward (.inr (.inl value)) = .inr (.inr (.inl value)) := rfl
theorem network_normalize_right (L R : Type) (value : R) :
    (electionSPSeriesNormalization L R).forward (.inr (.inr value)) = .inr (.inr (.inr value)) := rfl

end ReducibleFlow.Formal
