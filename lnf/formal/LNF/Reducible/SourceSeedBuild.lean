module

public import LNF.Reducible.SourceRepairRun
import LNF.Reducible.DepthCosts

public section

/-! A physical predecessor-list pass constructs each repair seed set.
The pass visits every raw incoming slot once and retains one copy of each
admissible lifted key. Its result is an arbitrary legal seed order for the
source collector, including a candidate whose resulting set is empty. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourceRepairSeedKey (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head source : V) : Option V :=
  if staticBack I source head then
    let key := repairQuery I headers overlay proper head source
    if key = head ∨ effectiveHeaders headers overlay.heads key = some head then none else some key
  else none

theorem sourceRepairSeedKey_iff (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head source key : V) :
    sourceRepairSeedKey I headers overlay proper head source = some key ↔
      staticBack I source head = true ∧
      repairQuery I headers overlay proper head source = key ∧
      key ≠ head ∧ effectiveHeaders headers overlay.heads key ≠ some head := by
  by_cases back : staticBack I source head = true
  · by_cases excluded : repairQuery I headers overlay proper head source = head ∨
        effectiveHeaders headers overlay.heads
          (repairQuery I headers overlay proper head source) = some head
    · have rejected : sourceRepairSeedKey I headers overlay proper head source = none := by
        simp [sourceRepairSeedKey, back, excluded]
      rw [rejected]
      constructor
      · intro impossible
        cases impossible
      · rintro ⟨_, lifted, different, outside⟩
        rw [lifted] at excluded
        exact False.elim (excluded.elim different outside)
    · have kept : sourceRepairSeedKey I headers overlay proper head source =
          some (repairQuery I headers overlay proper head source) := by
        simp [sourceRepairSeedKey, back, excluded]
      rw [kept, Option.some.injEq]
      constructor
      · intro same
        have constraints : key ≠ head ∧ effectiveHeaders headers overlay.heads key ≠ some head := by
          simpa only [same] using (not_or.mp excluded)
        exact ⟨back, same, constraints.1, constraints.2⟩
      · rintro ⟨_, same, _, _⟩
        exact same
  · have rejected : sourceRepairSeedKey I headers overlay proper head source = none := by
      simp [sourceRepairSeedKey, back]
    rw [rejected]
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨active, _, _, _⟩
      exact False.elim (back active)

@[expose] def sourceRepairSeedBuild (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) : List V → List V
  | [] => []
  | source :: rest =>
    let tail := sourceRepairSeedBuild I headers overlay proper head rest
    match sourceRepairSeedKey I headers overlay proper head source with
    | none => tail
    | some key => if key ∈ tail then tail else key :: tail

theorem sourceRepairSeedBuild_mem (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head key : V) (sources : List V) :
    key ∈ sourceRepairSeedBuild I headers overlay proper head sources ↔
      ∃ source, source ∈ sources ∧ sourceRepairSeedKey I headers overlay proper head source = some key := by
  induction sources with
  | nil => simp [sourceRepairSeedBuild]
  | cons source rest ih =>
    cases selected : sourceRepairSeedKey I headers overlay proper head source with
    | none => simp [sourceRepairSeedBuild, selected, ih, List.mem_cons]
    | some chosen =>
      by_cases present : chosen ∈ sourceRepairSeedBuild I headers overlay proper head rest
      · simp [sourceRepairSeedBuild, selected, present, ih, List.mem_cons]
        intro same
        subst key
        exact ih.mp present
      · simp [sourceRepairSeedBuild, selected, present, ih, List.mem_cons, eq_comm]

theorem sourceRepairSeedBuild_nodup (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (sources : List V) :
    (sourceRepairSeedBuild I headers overlay proper head sources).Nodup := by
  induction sources with
  | nil => exact List.nodup_nil
  | cons source rest ih =>
    cases selected : sourceRepairSeedKey I headers overlay proper head source with
    | none => simpa only [sourceRepairSeedBuild, selected] using ih
    | some chosen =>
      by_cases present : chosen ∈ sourceRepairSeedBuild I headers overlay proper head rest
      · simpa only [sourceRepairSeedBuild, selected, ite_eq_left present] using ih
      · simpa only [sourceRepairSeedBuild, selected, ite_eq_right present] using
          (List.nodup_cons.mpr ⟨present, ih⟩)

theorem sourceRepairSeedBuild_length (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (sources : List V) :
    (sourceRepairSeedBuild I headers overlay proper head sources).length ≤ sources.length := by
  induction sources with
  | nil => exact Nat.le_refl 0
  | cons source rest ih =>
    cases selected : sourceRepairSeedKey I headers overlay proper head source with
    | none => simp only [sourceRepairSeedBuild, selected, List.length_cons]; omega
    | some chosen =>
      by_cases present : chosen ∈ sourceRepairSeedBuild I headers overlay proper head rest
      · simp only [sourceRepairSeedBuild, selected, ite_eq_left present, List.length_cons]; omega
      · simp only [sourceRepairSeedBuild, selected, ite_eq_right present, List.length_cons]; omega

theorem sourceRepairSeedBuild_represents (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (key : V) :
    key ∈ sourceRepairSeedBuild I headers overlay proper head (incoming head) ↔
      repairSeeds I headers overlay proper head key = true := by
  rw [sourceRepairSeedBuild_mem, repairSeeds_iff]
  constructor
  · rintro ⟨source, present, selected⟩
    obtain ⟨back, lifted, different, outside⟩ :=
      (sourceRepairSeedKey_iff I headers overlay proper head source key).mp selected
    exact ⟨source, registered source, (representation head source).mp present,
      back, lifted, different, outside⟩
  · rintro ⟨source, _, edge, back, lifted, different, outside⟩
    exact ⟨source, (representation head source).mpr edge,
      (sourceRepairSeedKey_iff I headers overlay proper head source key).mpr
        ⟨back, lifted, different, outside⟩⟩

omit [DecidableEq V] in
theorem sourceRepairIncoming_length_le_degree (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (head : V) (incoming : V → List V)
    (unique : (incoming head).Nodup)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true) :
    (incoming head).length ≤ inDegree I head := by
  apply List.Nodup.length_le_of_subset unique
  intro source present
  exact List.mem_filter.mpr ⟨registered source, (representation head source).mp present⟩

theorem sourceRepairSeedBuild_degree (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V)
    (incoming : V → List V) (unique : (incoming head).Nodup)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true) :
    (sourceRepairSeedBuild I headers overlay proper head (incoming head)).length ≤ inDegree I head := by
  have count := sourceRepairSeedBuild_length I headers overlay proper head (incoming head)
  have incomingCount := sourceRepairIncoming_length_le_degree I registered head incoming unique representation
  exact Nat.le_trans count incomingCount

/-- One witness records the terminating header climb for every raw
predecessor slot. The Python seed comprehension can call this climb at
most twice per slot; a later source refinement must account for the
conditional calls and the intervening hash operations. -/
inductive SourceSeedWalks (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) : List V → List Nat → Prop where
  | nil : SourceSeedWalks I headers overlay proper head [] []
  | cons {source : V} {rest : List V} {steps : Nat} {tail : List Nat} :
      ClimbRun I.jungle (effectiveHeaders headers overlay.heads) head source
        (repairQuery I headers overlay proper head source) steps →
      SourceSeedWalks I headers overlay proper head rest tail →
      SourceSeedWalks I headers overlay proper head (source :: rest) (steps :: tail)

omit [DecidableEq V] in
theorem sourceSeedWalks_exists (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (sources : List V) :
    ∃ steps, SourceSeedWalks I headers overlay proper head sources steps ∧
      vertexWeightSum (fun count => count + 1) steps ≤
        sources.length * jungleDepth I.jungle I.vertices := by
  induction sources with
  | nil => exact ⟨[], SourceSeedWalks.nil, by simp [vertexWeightSum]⟩
  | cons source rest ih =>
    obtain ⟨tail, tailRun, tailBound⟩ := ih
    obtain ⟨steps, headRun, headBound⟩ :=
      overlay_findLoopHead_depth_bound I registered headers overlay proper source head
    refine ⟨steps :: tail, SourceSeedWalks.cons headRun tailRun, ?_⟩
    simp only [vertexWeightSum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

omit [DecidableEq V] in
theorem sourceSeedWalks_length (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) {sources : List V} {steps : List Nat}
    (walks : SourceSeedWalks I headers overlay proper head sources steps) :
    steps.length = sources.length := by
  induction walks with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

omit [DecidableEq V] in
theorem sourceSeedWalks_bound (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) {sources : List V} {steps : List Nat}
    (walks : SourceSeedWalks I headers overlay proper head sources steps) :
    vertexWeightSum (fun count => count + 1) steps ≤
      sources.length * jungleDepth I.jungle I.vertices := by
  induction walks with
  | nil => simp [vertexWeightSum]
  | @cons source rest count tail run _ ih =>
    have headBudget := Nat.le_trans (climbRun_inspections_le_depth proper run)
      (parentDepth_le_jungleDepth I.jungle I.vertices (registered source))
    simp only [vertexWeightSum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

omit [DecidableEq V] in
theorem sourceRepairSeedBuild_walk_budget (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V) (unique : (incoming head).Nodup)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true) :
    ∃ steps, SourceSeedWalks I headers overlay proper head (incoming head) steps ∧
      2 * vertexWeightSum (fun count => count + 1) steps ≤
        2 * inDegree I head * jungleDepth I.jungle I.vertices := by
  obtain ⟨steps, walks, bound⟩ :=
    sourceSeedWalks_exists I registered headers overlay proper head (incoming head)
  have degree := sourceRepairIncoming_length_le_degree I registered head incoming unique representation
  refine ⟨steps, walks, ?_⟩
  have weighted := Nat.le_trans bound
    (Nat.mul_le_mul_right (jungleDepth I.jungle I.vertices) degree)
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 weighted

omit [DecidableEq V] in
theorem sourceSeedWalks_degree_budget (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V) (unique : (incoming head).Nodup)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {steps : List Nat}
    (walks : SourceSeedWalks I headers overlay proper head (incoming head) steps) :
    2 * vertexWeightSum (fun count => count + 1) steps ≤
      2 * inDegree I head * jungleDepth I.jungle I.vertices := by
  have bound := sourceSeedWalks_bound I registered headers overlay proper head walks
  have degree := sourceRepairIncoming_length_le_degree I registered head incoming unique representation
  have weighted := Nat.le_trans bound
    (Nat.mul_le_mul_right (jungleDepth I.jungle I.vertices) degree)
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 weighted

end LNF.Reducible
