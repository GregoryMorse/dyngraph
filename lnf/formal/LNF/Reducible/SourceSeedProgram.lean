module

public import LNF.Reducible.SourceSeedBuild
public import LNF.Reducible.DeletionCache

public section

/-! The literal two-pass seed comprehension of `_rehang_repair`.
The first set is built before the effective-header filter runs. Its set
enumeration may have any legal order. Events preserve short circuiting,
the one-or-two frozen climb calls, duplicate insertion attempts and the
second set's insertions. Lists represent sets mathematically; the event
charge counts dictionary/set API operations and helper calls, not the
runtime of Lean list membership or a constant-time hashing assumption. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive SourceSeedEvent (V : Type u) where
  | slot : V → SourceSeedEvent V
  | selfTest : V → SourceSeedEvent V
  | backTest : V → SourceSeedEvent V
  | effRead : V → SourceSeedEvent V
  | zeroTest : V → SourceSeedEvent V
  | liftCall : V → SourceSeedEvent V
  | ancestorTest : V → SourceSeedEvent V
  | setInsert : V → SourceSeedEvent V
  | filterSlot : V → SourceSeedEvent V
  | headerTest : V → SourceSeedEvent V
  | keyTest : V → SourceSeedEvent V
  | iterationStop : SourceSeedEvent V
  | setCreate : SourceSeedEvent V
  | predRead : V → SourceSeedEvent V

@[expose] def sourceSeedSetInsert (key : V) (keys : List V) : List V :=
  if key ∈ keys then keys else key :: keys

theorem sourceSeedSetInsert_mem (key value : V) (keys : List V) :
    value ∈ sourceSeedSetInsert key keys ↔ value = key ∨ value ∈ keys := by
  by_cases present : key ∈ keys
  · simp only [sourceSeedSetInsert, ite_eq_left present]
    constructor
    · exact Or.inr
    · rintro (same | included)
      · exact same ▸ present
      · exact included
  · simp [sourceSeedSetInsert, present]

theorem sourceSeedSetInsert_nodup (key : V) (keys : List V) (unique : keys.Nodup) :
    (sourceSeedSetInsert key keys).Nodup := by
  by_cases present : key ∈ keys
  · simpa only [sourceSeedSetInsert, ite_eq_left present] using unique
  · simpa only [sourceSeedSetInsert, ite_eq_right present] using List.nodup_cons.mpr ⟨present, unique⟩

theorem sourceSeedSetInsert_length (key : V) (keys : List V) :
    (sourceSeedSetInsert key keys).length ≤ keys.length + 1 := by
  by_cases present : key ∈ keys <;> simp [sourceSeedSetInsert, present]

@[expose] def sourceSeedFirstSlot (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head source : V) : Option V × List (SourceSeedEvent V) :=
  if source = head then
    (none, [.slot source, .selfTest source])
  else if staticBack I source head then
    let key := repairQuery I headers overlay proper head source
    if effectiveHeaders headers overlay.heads source = none then
      (some key, [.slot source, .selfTest source, .backTest source, .effRead source,
        .zeroTest source, .liftCall source, .setInsert key])
    else if intervalAncestor I.jungle head key then
      (some key, [.slot source, .selfTest source, .backTest source, .effRead source,
        .zeroTest source, .liftCall source, .ancestorTest key, .liftCall source, .setInsert key])
    else
      (none, [.slot source, .selfTest source, .backTest source, .effRead source,
        .zeroTest source, .liftCall source, .ancestorTest key])
  else
    (none, [.slot source, .selfTest source, .backTest source])

theorem sourceSeedFirstSlot_key (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head source : V) :
    (sourceSeedFirstSlot I headers overlay proper head source).1 =
      if staticBack I source head then some (repairQuery I headers overlay proper head source) else none := by
  by_cases back : staticBack I source head = true
  · have different := ((staticBack_iff I source head).mp back).1
    have below := findLoopHeadOverlay_of_subtree I headers overlay proper source head
      ((staticBack_iff I source head).mp back).2
    have interval : intervalAncestor I.jungle head (repairQuery I headers overlay proper head source) :=
      (ancestor_iff_interval I.jungle head _).mp below
    by_cases unheaded : effectiveHeaders headers overlay.heads source = none <;>
      simp [sourceSeedFirstSlot, different, back, unheaded, interval]
  · simp only [sourceSeedFirstSlot, ite_eq_right back]
    by_cases same : source = head
    · simp only [ite_eq_left same]
    · simp only [ite_eq_right same]

@[expose] def sourceSeedFirstPass (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) : List V → List V → List V × List (SourceSeedEvent V)
  | [], keys => (keys, [.iterationStop])
  | source :: rest, keys =>
    let slot := sourceSeedFirstSlot I headers overlay proper head source
    let next := match slot.1 with
      | none => keys
      | some key => sourceSeedSetInsert key keys
    let tail := sourceSeedFirstPass I headers overlay proper head rest next
    (tail.1, slot.2 ++ tail.2)

theorem sourceSeedFirstPass_mem (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head key : V) (sources keys : List V) :
    key ∈ (sourceSeedFirstPass I headers overlay proper head sources keys).1 ↔
      key ∈ keys ∨ ∃ source, source ∈ sources ∧ staticBack I source head = true ∧
        repairQuery I headers overlay proper head source = key := by
  induction sources generalizing keys with
  | nil => simp [sourceSeedFirstPass]
  | cons source rest ih =>
    simp only [sourceSeedFirstPass, sourceSeedFirstSlot_key]
    by_cases back : staticBack I source head = true
    · simp only [ite_eq_left back]
      rw [ih, sourceSeedSetInsert_mem]
      constructor
      · rintro ((same | prior) | later)
        · exact Or.inr ⟨source, List.mem_cons_self, back, same.symm⟩
        · exact Or.inl prior
        · obtain ⟨node, present, active, lifted⟩ := later
          exact Or.inr ⟨node, List.mem_cons_of_mem source present, active, lifted⟩
      · rintro (prior | ⟨node, present, active, lifted⟩)
        · exact Or.inl (Or.inr prior)
        · rcases List.mem_cons.mp present with same | later
          · subst node
            exact Or.inl (Or.inl lifted.symm)
          · exact Or.inr ⟨node, later, active, lifted⟩
    · simp only [ite_eq_right back]
      rw [ih]
      constructor
      · rintro (prior | ⟨node, present, active, lifted⟩)
        · exact Or.inl prior
        · exact Or.inr ⟨node, List.mem_cons_of_mem source present, active, lifted⟩
      · rintro (prior | ⟨node, present, active, lifted⟩)
        · exact Or.inl prior
        · rcases List.mem_cons.mp present with same | later
          · subst node
            exact False.elim (back active)
          · exact Or.inr ⟨node, later, active, lifted⟩

theorem sourceSeedFirstPass_nodup (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (sources keys : List V) (unique : keys.Nodup) :
    (sourceSeedFirstPass I headers overlay proper head sources keys).1.Nodup := by
  induction sources generalizing keys with
  | nil => exact unique
  | cons source rest ih =>
    simp only [sourceSeedFirstPass]
    cases selected : (sourceSeedFirstSlot I headers overlay proper head source).1 with
    | none => exact ih keys unique
    | some key => exact ih _ (sourceSeedSetInsert_nodup key keys unique)

theorem sourceSeedFirstPass_length (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (sources keys : List V) :
    (sourceSeedFirstPass I headers overlay proper head sources keys).1.length ≤ keys.length + sources.length := by
  induction sources generalizing keys with
  | nil => exact Nat.le_refl _
  | cons source rest ih =>
    simp only [sourceSeedFirstPass]
    cases selected : (sourceSeedFirstSlot I headers overlay proper head source).1 with
    | none => have bound := ih keys; simp only [List.length_cons]; omega
    | some key =>
      have bound := ih (sourceSeedSetInsert key keys)
      have inserted := sourceSeedSetInsert_length key keys
      simp only [List.length_cons]
      omega

@[expose] def sourceSeedSecondSlot (headers : V → Option V) (overlay : Overlay V)
    (head : V) (excludeHead : Bool) (key : V) : Bool × List (SourceSeedEvent V) :=
  if effectiveHeaders headers overlay.heads key = some head then
    (false, [.filterSlot key, .effRead key, .headerTest key])
  else if excludeHead then
    if key = head then (false, [.filterSlot key, .effRead key, .headerTest key, .keyTest key])
    else (true, [.filterSlot key, .effRead key, .headerTest key, .keyTest key, .setInsert key])
  else (true, [.filterSlot key, .effRead key, .headerTest key, .setInsert key])

theorem sourceSeedSecondSlot_key (headers : V → Option V) (overlay : Overlay V)
    (head : V) (excludeHead : Bool) (key : V) :
    (sourceSeedSecondSlot headers overlay head excludeHead key).1 = true ↔
      effectiveHeaders headers overlay.heads key ≠ some head ∧ (excludeHead = true → key ≠ head) := by
  cases excludeHead with
  | false =>
    by_cases member : effectiveHeaders headers overlay.heads key = some head <;>
      simp [sourceSeedSecondSlot, member]
  | true =>
    by_cases same : key = head
    · subst key
      by_cases member : effectiveHeaders headers overlay.heads head = some head <;>
        simp [sourceSeedSecondSlot, member]
    · by_cases member : effectiveHeaders headers overlay.heads key = some head <;>
        simp [sourceSeedSecondSlot, member, same]

@[expose] def sourceSeedSecondPass (headers : V → Option V) (overlay : Overlay V)
    (head : V) (excludeHead : Bool) : List V → List V × List (SourceSeedEvent V)
  | [] => ([], [.iterationStop])
  | key :: rest =>
    let slot := sourceSeedSecondSlot headers overlay head excludeHead key
    let tail := sourceSeedSecondPass headers overlay head excludeHead rest
    (if slot.1 then key :: tail.1 else tail.1, slot.2 ++ tail.2)

theorem sourceSeedSecondPass_mem (headers : V → Option V) (overlay : Overlay V)
    (head : V) (excludeHead : Bool) (keys : List V) (key : V) :
    key ∈ (sourceSeedSecondPass headers overlay head excludeHead keys).1 ↔
      key ∈ keys ∧ effectiveHeaders headers overlay.heads key ≠ some head ∧
        (excludeHead = true → key ≠ head) := by
  induction keys with
  | nil => simp [sourceSeedSecondPass]
  | cons value rest ih =>
    by_cases kept : (sourceSeedSecondSlot headers overlay head excludeHead value).1 = true
    · have guards := (sourceSeedSecondSlot_key headers overlay head excludeHead value).mp kept
      simp only [sourceSeedSecondPass, ite_eq_left kept, List.mem_cons]
      constructor
      · rintro (same | later)
        · subst key
          exact ⟨Or.inl rfl, guards.1, guards.2⟩
        · have checked := ih.mp later
          exact ⟨Or.inr checked.1, checked.2⟩
      · rintro ⟨present, outside, different⟩
        rcases present with same | later
        · exact Or.inl same
        · exact Or.inr (ih.mpr ⟨later, outside, different⟩)
    · simp only [sourceSeedSecondPass, ite_eq_right kept]
      constructor
      · intro later
        have checked := ih.mp later
        exact ⟨List.mem_cons_of_mem value checked.1, checked.2⟩
      · rintro ⟨present, outside, different⟩
        rcases List.mem_cons.mp present with same | later
        · subst key
          exact False.elim (kept ((sourceSeedSecondSlot_key headers overlay head excludeHead value).mpr
            ⟨outside, different⟩))
        · exact ih.mpr ⟨later, outside, different⟩

theorem sourceSeedSecondPass_sublist (headers : V → Option V) (overlay : Overlay V)
    (head : V) (excludeHead : Bool) (keys : List V) :
    (sourceSeedSecondPass headers overlay head excludeHead keys).1.Sublist keys := by
  induction keys with
  | nil => exact List.Sublist.refl []
  | cons key rest ih =>
    by_cases kept : (sourceSeedSecondSlot headers overlay head excludeHead key).1 = true
    · simpa only [sourceSeedSecondPass, ite_eq_left kept] using List.Sublist.cons_cons key ih
    · simpa only [sourceSeedSecondPass, ite_eq_right kept] using List.Sublist.cons key ih

theorem sourceSeedSecondPass_represents (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (order : List V)
    (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1)
    (excludeHead : Bool) (key : V) :
    key ∈ (sourceSeedSecondPass headers overlay head excludeHead order).1 ↔
      repairSeeds I headers overlay proper head key = true := by
  rw [sourceSeedSecondPass_mem, enumeration.mem_iff,
    sourceSeedFirstPass_mem, repairSeeds_iff]
  simp only [List.not_mem_nil, false_or]
  constructor
  · rintro ⟨⟨source, present, back, lifted⟩, outside, _⟩
    have different : repairQuery I headers overlay proper head source ≠ head :=
      findLoopHead_ne_query_header I.jungle (effectiveHeaders headers overlay.heads)
        (properEffective_strict I.jungle headers overlay proper) source head ((staticBack_iff I source head).mp back).1
    rw [lifted] at different
    exact ⟨source, registered source, (representation head source).mp present, back, lifted, different, outside⟩
  · rintro ⟨source, _, edge, back, lifted, different, outside⟩
    exact ⟨⟨source, (representation head source).mpr edge, back, lifted⟩, outside, fun _ => different⟩

theorem sourceSeedSecondPass_permutation (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (order : List V)
    (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1)
    (excludeHead : Bool) :
    (sourceSeedSecondPass headers overlay head excludeHead order).1.Perm
      (sourceRepairSeedBuild I headers overlay proper head (incoming head)) := by
  apply (List.perm_ext_iff_of_nodup
    ((enumeration.nodup_iff.mpr (sourceSeedFirstPass_nodup I headers overlay proper head (incoming head) [] List.nodup_nil)).sublist
      (sourceSeedSecondPass_sublist headers overlay head excludeHead order))
    (sourceRepairSeedBuild_nodup I headers overlay proper head (incoming head))).mpr
  intro key
  rw [sourceSeedSecondPass_represents I registered headers overlay proper head incoming representation
    order enumeration excludeHead key,
    sourceRepairSeedBuild_represents I registered headers overlay proper head incoming representation key]

inductive SourceDictionaryEvent (V : Type u) where
  | containsOverlay : V → SourceDictionaryEvent V
  | readOverlay : V → SourceDictionaryEvent V
  | readBase : V → SourceDictionaryEvent V

@[expose] def sourceEffProgram (headers : V → Option V) (overlay : Overlay V) (key : V) :
    Option V × List (SourceDictionaryEvent V) :=
  match overlay.heads key with
  | none => (headers key, [.containsOverlay key, .readBase key])
  | some value => (value, [.containsOverlay key, .readOverlay key])

omit [DecidableEq V] in
theorem sourceEffProgram_value (headers : V → Option V) (overlay : Overlay V) (key : V) :
    (sourceEffProgram headers overlay key).1 = effectiveHeaders headers overlay.heads key := by
  cases current : overlay.heads key <;> simp [sourceEffProgram, effectiveHeaders, current]

omit [DecidableEq V] in
theorem sourceEffProgram_operations (headers : V → Option V) (overlay : Overlay V) (key : V) :
    (sourceEffProgram headers overlay key).2.length = 2 := by
  cases current : overlay.heads key <;> simp [sourceEffProgram, current]

@[expose] def sourceQueryInspections (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head source : V) : Nat :=
  (checkedLoopHead I.jungle (effectiveHeaders headers overlay.heads)
    (properEffective_strict I.jungle headers overlay proper) source head).2.length

omit [DecidableEq V] in
theorem sourceQueryInspections_walk (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head source : V) {steps : Nat}
    (run : ClimbRun I.jungle (effectiveHeaders headers overlay.heads) head source
      (repairQuery I headers overlay proper head source) steps) :
    sourceQueryInspections I headers overlay proper head source = steps + 1 := by
  obtain ⟨actual, checked, length⟩ := checkedLoopHead_run I.jungle (effectiveHeaders headers overlay.heads)
    (properEffective_strict I.jungle headers overlay proper) source head
  have same := (climbRun_unique run checked).2
  exact length.trans (congrArg (fun count => count + 1) same.symm)

omit [DecidableEq V] in
theorem sourceQueryInspections_sum (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) {sources : List V} {steps : List Nat}
    (walks : SourceSeedWalks I headers overlay proper head sources steps) :
    vertexWeightSum (sourceQueryInspections I headers overlay proper head) sources =
      vertexWeightSum (fun count => count + 1) steps := by
  induction walks with
  | nil => rfl
  | @cons source rest count tail run _ ih =>
    rw [vertexWeightSum_cons, vertexWeightSum_cons,
      sourceQueryInspections_walk I headers overlay proper head source run, ih]

/-- Two dictionary API operations implement `eff`. A lift event is charged
by its proved number of header inspections. Other events count one named
API operation or helper/scalar call; their machine costs remain explicit
refinement obligations. -/
@[expose] def sourceSeedEventWeight (units : V → Nat) : SourceSeedEvent V → Nat
  | .effRead _ => 2
  | .liftCall source => units source
  | _ => 1

@[expose] def sourceSeedEventsWork (units : V → Nat) (events : List (SourceSeedEvent V)) : Nat :=
  vertexWeightSum (sourceSeedEventWeight units) events

theorem sourceSeedFirstSlot_work (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head source : V) (units : V → Nat) :
    sourceSeedEventsWork units (sourceSeedFirstSlot I headers overlay proper head source).2 ≤
      8 + 2 * units source := by
  by_cases same : source = head
  · simp only [sourceSeedFirstSlot, ite_eq_left same, sourceSeedEventsWork,
      vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedEventWeight]
    omega
  · by_cases back : staticBack I source head = true
    · by_cases unheaded : effectiveHeaders headers overlay.heads source = none
      · simp only [sourceSeedFirstSlot, ite_eq_right same, ite_eq_left back, ite_eq_left unheaded,
          sourceSeedEventsWork, vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedEventWeight]
        omega
      · by_cases ancestor : intervalAncestor I.jungle head (repairQuery I headers overlay proper head source)
        · simp only [sourceSeedFirstSlot, ite_eq_right same, ite_eq_left back, ite_eq_right unheaded,
            ite_eq_left ancestor, sourceSeedEventsWork, vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedEventWeight]
          omega
        · simp only [sourceSeedFirstSlot, ite_eq_right same, ite_eq_left back, ite_eq_right unheaded,
            ite_eq_right ancestor, sourceSeedEventsWork, vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedEventWeight]
          omega
    · simp only [sourceSeedFirstSlot, ite_eq_right same, ite_eq_right back,
        sourceSeedEventsWork, vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedEventWeight]
      omega

theorem sourceSeedFirstPass_work (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (sources keys : List V) (units : V → Nat) :
    sourceSeedEventsWork units (sourceSeedFirstPass I headers overlay proper head sources keys).2 ≤
      1 + 8 * sources.length + 2 * vertexWeightSum units sources := by
  induction sources generalizing keys with
  | nil => simp [sourceSeedFirstPass, sourceSeedEventsWork, vertexWeightSum, sourceSeedEventWeight]
  | cons source rest ih =>
    have slot := sourceSeedFirstSlot_work I headers overlay proper head source units
    simp only [sourceSeedFirstPass, sourceSeedEventsWork, vertexWeightSum_append]
    have tail := ih (match (sourceSeedFirstSlot I headers overlay proper head source).1 with
      | none => keys | some key => sourceSeedSetInsert key keys)
    simp only [sourceSeedEventsWork] at slot tail
    simp only [List.length_cons, vertexWeightSum_cons]
    omega

theorem sourceSeedSecondSlot_work (headers : V → Option V) (overlay : Overlay V)
    (head : V) (excludeHead : Bool) (key : V) (units : V → Nat) :
    sourceSeedEventsWork units (sourceSeedSecondSlot headers overlay head excludeHead key).2 ≤ 6 := by
  by_cases member : effectiveHeaders headers overlay.heads key = some head
  · simp only [sourceSeedSecondSlot, ite_eq_left member, sourceSeedEventsWork,
      vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedEventWeight]
    omega
  · simp only [sourceSeedSecondSlot, ite_eq_right member]
    cases excludeHead with
    | false => simp [sourceSeedEventsWork, vertexWeightSum, sourceSeedEventWeight]
    | true =>
      by_cases same : key = head
      · simp only [ite_true, ite_eq_left same,
          sourceSeedEventsWork, vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedEventWeight]
        omega
      · simp only [ite_true, ite_eq_right same,
          sourceSeedEventsWork, vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedEventWeight]
        omega

theorem sourceSeedSecondPass_work (headers : V → Option V) (overlay : Overlay V)
    (head : V) (excludeHead : Bool) (keys : List V) (units : V → Nat) :
    sourceSeedEventsWork units (sourceSeedSecondPass headers overlay head excludeHead keys).2 ≤
      1 + 6 * keys.length := by
  induction keys with
  | nil => simp [sourceSeedSecondPass, sourceSeedEventsWork, vertexWeightSum, sourceSeedEventWeight]
  | cons key rest ih =>
    have slot := sourceSeedSecondSlot_work headers overlay head excludeHead key units
    simp only [sourceSeedSecondPass, sourceSeedEventsWork, vertexWeightSum_append]
    simp only [sourceSeedEventsWork] at slot ih
    simp only [List.length_cons]
    omega

@[expose] def sourceSeedProgram (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (sources order : List V) (excludeHead : Bool) : List V × List (SourceSeedEvent V) :=
  let first := sourceSeedFirstPass I headers overlay proper head sources []
  let second := sourceSeedSecondPass headers overlay head excludeHead order
  (second.1, [.predRead head, .setCreate] ++ first.2 ++ [.setCreate] ++ second.2)

theorem sourceSeedProgram_work (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (sources order : List V) (excludeHead : Bool)
    (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head sources []).1)
    (units : V → Nat) :
    sourceSeedEventsWork units (sourceSeedProgram I headers overlay proper head sources order excludeHead).2 ≤
      5 + 14 * sources.length + 2 * vertexWeightSum units sources := by
  have first := sourceSeedFirstPass_work I headers overlay proper head sources [] units
  have second := sourceSeedSecondPass_work headers overlay head excludeHead order units
  have count := sourceSeedFirstPass_length I headers overlay proper head sources []
  have lengths := enumeration.length_eq
  simp only [List.length_nil, Nat.zero_add] at count
  simp only [sourceSeedProgram, sourceSeedEventsWork, vertexWeightSum_append,
    vertexWeightSum_cons, vertexWeightSum_nil, sourceSeedEventWeight]
  simp only [sourceSeedEventsWork] at first second
  omega

theorem sourceSeedProgram_walk_work (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (sources order : List V) (excludeHead : Bool)
    (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head sources []).1)
    {steps : List Nat} (walks : SourceSeedWalks I headers overlay proper head sources steps) :
    sourceSeedEventsWork (sourceQueryInspections I headers overlay proper head)
      (sourceSeedProgram I headers overlay proper head sources order excludeHead).2 ≤
        5 + 14 * sources.length + 2 * vertexWeightSum (fun count => count + 1) steps := by
  have work := sourceSeedProgram_work I headers overlay proper head sources order excludeHead enumeration
    (sourceQueryInspections I headers overlay proper head)
  rw [sourceQueryInspections_sum I headers overlay proper head walks] at work
  exact work

@[expose] def sourceSeedBackTest (I : CollapseInputs V) (source head : V) : Bool :=
  decide (I.jungle.parent head ≠ some source) && decide (intervalAncestor I.jungle head source)

theorem sourceSeedBackTest_guard (I : CollapseInputs V) (source head : V)
    (different : source ≠ head) : sourceSeedBackTest I source head = staticBack I source head := by
  apply Bool.eq_iff_iff.mpr
  simp only [sourceSeedBackTest, Bool.and_eq_true, decide_eq_true_eq, staticBack_iff]
  constructor
  · rintro ⟨_, interval⟩
    exact ⟨different, (ancestor_iff_interval I.jungle head source).mpr interval⟩
  · rintro ⟨_, ancestor⟩
    have interval := (ancestor_iff_interval I.jungle head source).mp ancestor
    refine ⟨?_, interval⟩
    intro parent
    have smaller := I.jungle.parent_strict head
    rw [parent] at smaller
    omega

theorem sourceSeedProgram_permutation (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (order : List V)
    (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1)
    (excludeHead : Bool) :
    (sourceSeedProgram I headers overlay proper head (incoming head) order excludeHead).1.Perm
      (sourceRepairSeedBuild I headers overlay proper head (incoming head)) :=
  sourceSeedSecondPass_permutation I registered headers overlay proper head incoming representation order enumeration excludeHead

/-- Changing the physical seed-set enumeration preserves these exact
collector pops, scans and result. The Boolean validation is derived from
membership, rather than an accepted collector certificate. -/
theorem sourceCollectRun_seed_permutation (I : CollectInputs V) (incoming : V → List V)
    {seeds other pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (same : other.Perm seeds) (run : SourceCollectRun I incoming seeds pops rows result) :
    SourceCollectRun I incoming other pops rows result := by
  have checks : (sourceSeedScan I other).2 = (sourceSeedScan I seeds).2 := by
    apply Bool.eq_iff_iff.mpr
    rw [sourceSeedScan_all_iff, sourceSeedScan_all_iff]
    constructor
    · intro valid key present
      exact valid key (same.mem_iff.mpr present)
    · intro valid key present
      exact valid key (same.mem_iff.mp present)
  cases run with
  | rejectSeed rejected => exact SourceCollectRun.rejectSeed (checks.trans rejected)
  | start passed loop => exact SourceCollectRun.start (checks.trans passed) loop

end LNF.Reducible
