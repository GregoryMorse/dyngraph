module

public import LNF.FiniteExecution
public import LNF.Reducible.Repair

public section

/-! Rank-bounded execution of the actual repair walks. Fuel is a derived
arithmetic bound on the old/current parent ranks. The equalities below
hold for every valid input and do not assume successful repair. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def headerRank (J : Jungle V) : Option V → Nat
  | none => 0
  | some v => J.pre (some v)

@[expose] def findLoopHeadFuel (J : Jungle V) (headers : V → Option V) : Nat → V → V → V
  | 0, source, _ => source
  | fuel + 1, source, head =>
    match headers source with
    | none => source
    | some parent =>
      if intervalAncestor J parent head then source else findLoopHeadFuel J headers fuel parent head

theorem findLoopHead_eq_fuel (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (fuel : Nat) (source head : V)
    (bound : J.pre (some source) < fuel) :
    findLoopHead J headers strict source head = findLoopHeadFuel J headers fuel source head := by
  induction fuel generalizing source with
  | zero => omega
  | succ fuel ih =>
    rw [findLoopHead, findLoopHeadFuel]
    cases link : headers source with
    | none => rfl
    | some parent =>
      dsimp only
      by_cases contains : intervalAncestor J parent head
      · simp only [if_pos contains]
      · simp only [if_neg contains]
        have lower := strict source parent link
        exact ih parent (by omega)

theorem findLoopHead_evaluate (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (source head : V) :
    findLoopHead J headers strict source head =
      findLoopHeadFuel J headers (J.pre (some source) + 1) source head :=
  findLoopHead_eq_fuel J headers strict _ source head (Nat.lt_succ_self _)

@[expose] def affectedChainFuel (new : Jungle V) (headers : V → Option V) (origin : V) :
    Nat → Option V → List V
  | _, none => []
  | 0, some _ => []
  | fuel + 1, some head => head :: if intervalAncestor new head origin then [] else
      affectedChainFuel new headers origin fuel (headers head)

theorem affectedChain_eq_fuel (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (fuel : Nat) (origin : V) (current : Option V)
    (bound : headerRank old current < fuel) :
    affectedChain old new headers strict origin current = affectedChainFuel new headers origin fuel current := by
  induction fuel generalizing current with
  | zero => omega
  | succ fuel ih =>
    cases current with
    | none => rw [affectedChain, affectedChainFuel]
    | some head =>
      rw [affectedChain, affectedChainFuel]
      by_cases contains : intervalAncestor new head origin
      · simp only [if_pos contains]
      · simp only [if_neg contains]
        cases link : headers head with
        | none => cases fuel <;> rfl
        | some parent =>
          dsimp only
          have lower := strict head parent link
          have parentBound : headerRank old (some parent) < fuel := by
            simp only [headerRank] at bound ⊢
            omega
          rw [ih _ parentBound]

theorem affectedChain_evaluate (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (origin : V) (current : Option V) :
    affectedChain old new headers strict origin current =
      affectedChainFuel new headers origin (headerRank old current + 1) current :=
  affectedChain_eq_fuel old new headers strict _ origin current (Nat.lt_succ_self _)

@[expose] def clearClimbFuel (new : Jungle V) (headers : V → Option V) (affected : List V) (source : V) :
    Nat → Option V → Option V
  | _, none => none
  | 0, some _ => none
  | fuel + 1, some head =>
    if ClearSkip new affected source head then clearClimbFuel new headers affected source fuel (headers head)
    else some head

theorem clearClimb_eq_fuel (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected : List V) (source : V) (fuel : Nat) (current : Option V)
    (bound : headerRank old current < fuel) :
    clearClimb old new headers strict affected source current =
      clearClimbFuel new headers affected source fuel current := by
  induction fuel generalizing current with
  | zero => omega
  | succ fuel ih =>
    cases current with
    | none => rw [clearClimb, clearClimbFuel]
    | some head =>
      rw [clearClimb, clearClimbFuel]
      by_cases skip : ClearSkip new affected source head
      · simp only [if_pos skip]
        cases link : headers head with
        | none => cases fuel <;> rfl
        | some parent =>
          dsimp only
          have lower := strict head parent link
          have parentBound : headerRank old (some parent) < fuel := by
            simp only [headerRank] at bound ⊢
            omega
          rw [ih _ parentBound]
      · simp only [if_neg skip]

theorem clearClimb_evaluate (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected : List V) (source : V) (current : Option V) :
    clearClimb old new headers strict affected source current =
      clearClimbFuel new headers affected source (headerRank old current + 1) current :=
  clearClimb_eq_fuel old new headers strict affected source _ current (Nat.lt_succ_self _)

@[expose] def freshAncestorsFuel (J : Jungle V) : Nat → Option V → List V → List V
  | _, none, _ => []
  | 0, some _, _ => []
  | fuel + 1, some head, seen => if head ∈ seen then [] else
      head :: freshAncestorsFuel J fuel (J.parent head) (head :: seen)

theorem freshAncestors_eq_fuel (J : Jungle V) (fuel : Nat) (current : Option V) (seen : List V)
    (bound : J.pre current < fuel) : freshAncestors J current seen = freshAncestorsFuel J fuel current seen := by
  induction fuel generalizing current seen with
  | zero => omega
  | succ fuel ih =>
    cases current with
    | none => rw [freshAncestors, freshAncestorsFuel]
    | some head =>
      rw [freshAncestors, freshAncestorsFuel]
      by_cases visited : head ∈ seen
      · simp only [if_pos visited]
      · simp only [if_neg visited]
        have lower := J.parent_strict head
        rw [ih _ _ (by omega)]

theorem freshAncestors_evaluate (J : Jungle V) (current : Option V) (seen : List V) :
    freshAncestors J current seen = freshAncestorsFuel J (J.pre current + 1) current seen :=
  freshAncestors_eq_fuel J _ current seen (Nat.lt_succ_self _)

@[expose] def dynamicCollectionFuel (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (head : V) (seeds : V → Bool) : CollectInputs V where
  vertices := I.vertices
  head := head
  edge := I.edge
  back := staticBack I
  lift := fun v => findLoopHeadFuel I.jungle (effectiveHeaders headers overlay.heads)
    (I.jungle.pre (some v) + 1) v head
  eff := effectiveHeaders headers overlay.heads
  allowed := fun v => decide (intervalAncestor I.jungle head v)
  seeds := seeds

theorem dynamicCollection_eq_fuel (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (seeds : V → Bool) :
    dynamicCollection I headers overlay proper head seeds = dynamicCollectionFuel I headers overlay head seeds := by
  unfold dynamicCollection dynamicCollectionFuel
  have queries : (fun v => findLoopHeadOverlay I.jungle headers overlay.heads
      (properEffective_strict I.jungle headers overlay proper) v head) =
      (fun v => findLoopHeadFuel I.jungle (effectiveHeaders headers overlay.heads)
        (I.jungle.pre (some v) + 1) v head) := by
    funext v
    exact findLoopHead_evaluate I.jungle _ _ v head
  rw [queries]

@[expose] def repairSeedsFuel (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V) (head k : V) : Bool :=
  let eff := effectiveHeaders headers overlay.heads
  let lift := fun z => findLoopHeadFuel I.jungle eff (I.jungle.pre (some z) + 1) z head
  I.vertices.any (fun z => I.edge z head && staticBack I z head &&
    decide ((eff z = none ∨ intervalAncestor I.jungle head (lift z)) ∧
      eff (lift z) ≠ some head ∧ lift z ≠ head ∧ lift z = k))

theorem repairSeeds_eq_fuel (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head k : V) :
    repairSeeds I headers overlay proper head k = repairSeedsFuel I headers overlay head k := by
  unfold repairSeeds repairSeedsFuel
  simp only [findLoopHeadOverlay, findLoopHead_evaluate]

@[expose] def repairStagesFuel (I : CollapseInputs V) (headers : V → Option V) : List V → Overlay V → Option (Overlay V)
  | [], overlay => some overlay
  | head :: rest, overlay =>
    if I.vertices.any (repairSeedsFuel I headers overlay head) then
      match collectValidateFuel (dynamicCollectionFuel I headers overlay head (repairSeedsFuel I headers overlay head)) with
      | none => none
      | some body => repairStagesFuel I headers rest (writeBody overlay head body)
    else repairStagesFuel I headers rest overlay

theorem repairStages_eq_fuel (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    repairStages I registered headers candidates overlay proper = repairStagesFuel I headers candidates overlay := by
  induction candidates generalizing overlay with
  | nil => rfl
  | cons head rest ih =>
    rw [repairStages, repairStagesFuel]
    have seedEq : repairSeeds I headers overlay proper head = repairSeedsFuel I headers overlay head :=
      funext (repairSeeds_eq_fuel I headers overlay proper head)
    rw [← seedEq]
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · simp only [if_pos seeded]
      have collectEq : collectValidate (dynamicCollection I headers overlay proper head (repairSeeds I headers overlay proper head)) =
          collectValidateFuel (dynamicCollectionFuel I headers overlay head (repairSeeds I headers overlay proper head)) := by
        rw [dynamicCollection_eq_fuel, collectValidate_eq_fuel]
      rw [← collectEq]
      split
      · rename_i rejected
        simp only [rejected]
      · rename_i body collected
        simp only [collected]
        exact ih _ (dynamic_collect_preserves_proper I registered headers overlay proper head collected)
    · simp only [if_neg seeded]
      exact ih overlay proper

@[expose] def affectedSetFuel (old new : Jungle V) (headers : V → Option V) (types : V → LoopType)
    (vertices moved : List V) : List V :=
  vertices.filter (fun head => decide (head ∈ moved.flatMap (fun v =>
    (if types v = .reducible then [v] else []) ++
      affectedChainFuel new headers v (headerRank old (headers v) + 1) (headers v))))

theorem affectedSet_eq_fuel (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (types : V → LoopType) (vertices moved : List V) :
    affectedSet old new headers strict types vertices moved = affectedSetFuel old new headers types vertices moved := by
  have walk : affectedFor old new headers strict types = (fun v =>
      (if types v = .reducible then [v] else []) ++
        affectedChainFuel new headers v (headerRank old (headers v) + 1) (headers v)) := by
    funext v
    rw [affectedFor, affectedChain_evaluate]
  unfold affectedSet affectedSetFuel
  rw [walk]

@[expose] def sharedAncestorWalksFuel (J : Jungle V) : List V → List V → List V
  | [], _ => []
  | head :: rest, seen =>
    let visited := freshAncestorsFuel J (J.pre (some head) + 1) (some head) seen
    visited ++ sharedAncestorWalksFuel J rest (visited ++ seen)

theorem sharedAncestorWalks_eq_fuel (J : Jungle V) (starts seen : List V) :
    sharedAncestorWalks J starts seen = sharedAncestorWalksFuel J starts seen := by
  induction starts generalizing seen with
  | nil => rfl
  | cons head rest ih =>
    rw [sharedAncestorWalks, sharedAncestorWalksFuel, freshAncestors_evaluate]
    rw [ih]

@[expose] def writeLiftFuel (old new : Jungle V) (headers : V → Option V) (affected : List V)
    (overlay : Overlay V) (v : V) : Overlay V :=
  let target := clearClimbFuel new headers affected v (headerRank old (headers v) + 1) (headers v)
  if target = headers v then overlay else
    ⟨fun w => if w = v then some target else overlay.heads w, overlay.records ++ [(none, [v])]⟩

theorem writeLift_eq_fuel (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected : List V) (overlay : Overlay V) (v : V) :
    writeLift old new headers strict affected overlay v = writeLiftFuel old new headers affected overlay v := by
  rw [writeLift, writeLiftFuel, clearLift, clearClimb_evaluate]

@[expose] def clearPassFuel (old new : Jungle V) (headers : V → Option V) (affected : List V) :
    List V → Overlay V → Overlay V
  | [], overlay => overlay
  | v :: rest, overlay => clearPassFuel old new headers affected rest (writeLiftFuel old new headers affected overlay v)

theorem clearPass_eq_fuel (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected selected : List V) (overlay : Overlay V) :
    clearPass old new headers strict affected selected overlay = clearPassFuel old new headers affected selected overlay := by
  induction selected generalizing overlay with
  | nil => rfl
  | cons v rest ih =>
    rw [clearPass, clearPassFuel, writeLift_eq_fuel]
    exact ih _

@[expose] def clearingOverlayFuel (old new : Jungle V) (headers : V → Option V) (vertices moved affected : List V) : Overlay V :=
  clearPassFuel old new headers affected (clearingVertices vertices moved affected) emptyOverlay

theorem clearingOverlay_eq_fuel (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (vertices moved affected : List V) :
    clearingOverlay old new headers strict vertices moved affected = clearingOverlayFuel old new headers vertices moved affected :=
  clearPass_eq_fuel old new headers strict affected _ _

@[expose] def rehangRepairFuel (old current : CollapseInputs V) (headers : V → Option V) (types : V → LoopType)
    (moved affected candidates : List V) : Option (RepairResult V) :=
  (repairStagesFuel current headers candidates
    (clearingOverlayFuel old.jungle current.jungle headers old.vertices moved affected)).map
      (fun overlay => { overlay := overlay, demotions := demotedHeaders affected types overlay })

theorem rehangStages_evaluate (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) :
    rehangStages old current oldRegistered oldUnique registered state forest moved region parents =
      repairStagesFuel current state.headers
        (repairCandidates old.jungle current.jungle state.headers
          (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved)
        (clearingOverlayFuel old.jungle current.jungle state.headers old.vertices moved
          (affectedSet old.jungle current.jungle state.headers
            (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved)) := by
  unfold rehangStages
  dsimp only
  rw [repairStages_eq_fuel, clearingOverlay_eq_fuel]

theorem rehangRepair_evaluate (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) :
    rehangRepair old current oldRegistered oldUnique registered state forest moved region parents =
      rehangRepairFuel old current state.headers state.types moved
        (affectedSet old.jungle current.jungle state.headers
          (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved)
        (repairCandidates old.jungle current.jungle state.headers
          (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved) := by
  unfold rehangRepair rehangRepairFuel
  rw [rehangStages_evaluate]

end LNF.Reducible
