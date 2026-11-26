module
public import ElevenBareModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Proof-side dictionary interpretation only, never a numerical operand. -/
def bareObservation (tables : BareClass → ElectionRationalCycleTable) : BareClass → CycleFunctional :=
  fun q => electionRationalCycleObservation (tables q)

theorem bare_class_index_key_iff (a b : BareClass) :
    bareClassIndex a=bareClassIndex b ↔
      electionOriginalElevenResidualLiteralKey a=electionOriginalElevenResidualLiteralKey b := by
  cases a <;> cases b <;> decide

theorem bare_cells_source_order : bareSeriesCells.map (fun cell => (cell.1,cell.2.1))=
    electionHeadLiteralSeriesSourceOrderedPairs := rfl

theorem bare_cells_source_targets : ∀ cell∈bareSeriesCells,
    electionOriginalSourceLiteralSeriesTarget cell.1 cell.2.1=some cell.2.2 := by
  intro cell member
  simp only [bareSeriesCells,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

theorem bare_primitive_bridge (bound : Nat) (tables : BareClass → ElectionRationalCycleTable) (q : BareClass) :
    barePrimitive bound (bareObservation tables) q=
      electionRationalCycleObservation (electionAVNetworkSnapshotPrimitive (electionRMTRingBodySourceTableOps bound)
        tables (electionRationalCycleMset bound (tables .c)) (electionRationalCycleMset bound (tables .d)) q) := by
  cases q <;> simp only [barePrimitive,bareObservation,electionAVNetworkSnapshotPrimitive,
    electionRMTRingBodySourceTableOps,c_set_bridge,c_one_bridge,c_zero_bridge,
    c_scale_bridge,c_add_pair,c_add_triple,c_mul_bridge]

theorem bare_promoted_bridge (bound : Nat) (tables : BareClass → ElectionRationalCycleTable) (q : BareClass) :
    barePromoted bound (bareObservation tables) q=
      electionRationalCycleObservation (electionAVNetworkSnapshotPromoted (electionRMTRingBodySourceTableOps bound) tables q) := by
  cases q <;> simp [barePromoted,bareClassIndex,bareObservation,electionAVNetworkSnapshotPromoted,
    electionRMTRingBodySourceTableOps,c_one_bridge,c_add_pair]

theorem bare_series_cells_bridge (bound : Nat) (promoted joined stored : BareClass → ElectionRationalCycleTable)
    (q : BareClass) :
    bareSeriesRun bound (bareObservation promoted) (bareObservation joined) bareSeriesCells (bareObservation stored) q=
      electionRationalCycleObservation (electionAVNetworkSnapshotSeriesLoop
        (electionRMTRingBodySourceTableOps bound) electionRationalCycleX promoted joined
        electionHeadLiteralSeriesSourceOrderedPairs stored q) := by
  cases q <;> simp [bareSeriesRun,bareSeriesCells,bareClassIndex,bareObservation,
    electionAVNetworkSnapshotSeriesLoop,electionHeadLiteralSeriesSourceOrderedPairs,
    electionOriginalSourceLiteralSeriesTarget,electionOriginalElevenResidualLiteralKey,
    electionRMTRingBodySourceTableOps,c_x_bridge,c_add_pair,c_mul_bridge]

theorem bare_step_bridge (bound : Nat) (tables : BareClass → ElectionRationalCycleTable) (q : BareClass) :
    bareStep bound (bareObservation tables) q=
      electionRationalCycleObservation ((electionElevenBareSnapshot bound tables).next q) := by
  let primitive := electionAVNetworkSnapshotPrimitive (electionRMTRingBodySourceTableOps bound) tables
    (electionRationalCycleMset bound (tables .c)) (electionRationalCycleMset bound (tables .d))
  let promoted := electionAVNetworkSnapshotPromoted (electionRMTRingBodySourceTableOps bound) primitive
  let joined := fun r => electionRationalCycleAdd bound [promoted r,tables r]
  have first : barePrimitive bound (bareObservation tables)=bareObservation primitive :=
    funext (bare_primitive_bridge bound tables)
  have second : barePromoted bound (bareObservation primitive)=bareObservation promoted :=
    funext (bare_promoted_bridge bound primitive)
  have third : (fun r => cAdd bound [bareObservation promoted r,bareObservation tables r])=bareObservation joined := by
    funext r
    exact c_add_pair bound (promoted r) (tables r)
  unfold bareStep
  rw [first,second,third]
  have zero : (fun _ : BareClass => cZero)=bareObservation (fun _ => []) := rfl
  rw [zero]
  exact bare_series_cells_bridge bound promoted joined (fun _ => []) q

theorem bare_iteration_bridge (bound fuel : Nat) :
    bareIteration bound fuel=bareObservation (electionElevenBareIteration bound fuel) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change bareStep bound (bareIteration bound fuel)=bareObservation (fun q =>
      (electionElevenBareSnapshot bound (electionElevenBareIteration bound fuel)).next q)
    rw [ih]
    exact funext (bare_step_bridge bound _)

/-- Same full finite-stock solution, with no supplied initial coefficients
or graph classifier. This is bare-series compression, not universal network
state congruence. All physical interpretation proofs remain unchanged. -/
theorem bare_iteration_original (bound : Nat) (positive : 0<bound) (q : BareClass) :
    bareIteration bound (bound+3) q=
      electionRationalCycleObservation (electionElevenBareOriginalSeries bound q) := by
  rw [bare_iteration_bridge]
  funext observe
  exact election_eleven_recursion_ENTIRE_actual_N_PLUS_THREE_BARE_iterations_PRODUCE_ALL_original_S_cycle_indices
    bound positive q observe

theorem bare_closed_fixed (bound : Nat) (positive : 0<bound) :
    bareStep bound (bareIteration bound (bound+3))=bareIteration bound (bound+3) := by
  have original : bareIteration bound (bound+3)=bareObservation (electionElevenBareOriginalSeries bound) :=
    funext (bare_iteration_original bound positive)
  rw [original]
  funext q observe
  rw [bare_step_bridge]
  exact (election_eleven_recursion_ENTIRE_original_BARE_graph_indices_FIX_actual_live_operator
    bound positive q observe).symm

theorem bare_finite_fixed_unique (bound : Nat) (positive : 0<bound)
    (candidate : BareClass → ElectionRationalCycleTable)
    (fixed : ∀ q, bareStep bound (bareObservation candidate) q=bareObservation candidate q) :
    bareObservation candidate=bareIteration bound (bound+3) := by
  have native : ∀ q, ElectionAVNetworkWordSame (candidate q) ((electionElevenBareSnapshot bound candidate).next q) := by
    intro q observe
    have same := congrFun (fixed q) observe
    rw [bare_step_bridge] at same
    exact same.symm
  funext q observe
  have unique := election_eleven_recursion_ENTIRE_original_BARE_equations_HAVE_UNIQUE_complete_cycle_index_solution
    bound positive candidate native q observe
  exact unique.trans (congrFun (bare_iteration_original bound positive q) observe).symm

theorem bare_fuel_stable (bound : Nat) (positive : 0<bound) (fuel : Nat) (enough : bound+3≤fuel) :
    bareIteration bound fuel=bareIteration bound (bound+3) := by
  have run (extra : Nat) : bareIteration bound (bound+3+extra)=bareIteration bound (bound+3) := by
    induction extra with
    | zero => rfl
    | succ extra ih =>
      change bareStep bound (bareIteration bound (bound+3+extra))=_
      rw [ih,bare_closed_fixed bound positive]
  have same : bound+3+(fuel-(bound+3))=fuel := Nat.add_sub_of_le enough
  rw [←same]
  exact run _

/-- The finite-stock algebra contract. Actual physical class interpretation
is separately retained by bare_iteration_original and the native graph
theorems; this contract does not assert a universal eleven-state congruence. -/
structure BareAlgebraSpecification : Prop where
  seed : ∀ bound, bareIteration bound 0=fun _=>cZero
  closed : ∀ bound, 0<bound → bareStep bound (bareIteration bound (bound+3))=bareIteration bound (bound+3)
  stable : ∀ bound, 0<bound → ∀ fuel, bound+3≤fuel → bareIteration bound fuel=bareIteration bound (bound+3)
  unique : ∀ bound, 0<bound → ∀ candidate : BareClass → ElectionRationalCycleTable,
    (∀ q, bareStep bound (bareObservation candidate) q=bareObservation candidate q) →
      bareObservation candidate=bareIteration bound (bound+3)

theorem bare_algebra_package : BareAlgebraSpecification :=
  ⟨fun _=>rfl,bare_closed_fixed,bare_fuel_stable,bare_finite_fixed_unique⟩

end ReducibleFlow.Statement
