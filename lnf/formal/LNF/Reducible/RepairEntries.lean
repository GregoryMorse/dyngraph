module

public import LNF.Reducible.DeletionDominance
import LNF.Reducible.CaptureFamilies
import LNF.Reducible.ClearFamilies

public section

/-! Frozen-family predecessor boundaries for repair. The collector closes
nonback predecessors directly. Back-source saturation is a separate final
obligation because inner headers may be processed later. Capture membership
is monotone under the primitive nonback boundary, without a current oracle,
HU assumption, correct captured body, or globally distinct candidate order. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The real nonback predecessor boundary for every transitive family. -/
@[expose] def NonbackEntries (I : CollapseInputs V) (headers : V → Option V) : Prop :=
  ∀ head source target, I.edge source target = true → staticBack I source target = false →
    source ≠ head → TransitiveMembers headers head target → TransitiveMembers headers head source

/-- Every current back source belongs to the family of its current target. -/
@[expose] def SaturatedBackMembers (I : CollapseInputs V) (headers : V → Option V) : Prop :=
  ∀ source head, I.edge source head = true → staticBack I source head = true →
    TransitiveMembers headers head source

/-- Complete real predecessor closure, excluding the family header itself. -/
@[expose] def FamilyEntries (I : CollapseInputs V) (headers : V → Option V) : Prop :=
  ∀ head source target, I.edge source target = true → source ≠ head →
    TransitiveMembers headers head target → TransitiveMembers headers head source

omit [DecidableEq V] in
/-- Nonempty functional-header paths compose as transitive membership. -/
theorem transitive_members_compose (headers : V → Option V) {outer inner v : V}
    (nested : TransitiveMembers headers outer inner) (member : TransitiveMembers headers inner v) :
    TransitiveMembers headers outer v := by
  induction member with
  | direct edge => exact TransitiveMembers.inner nested edge
  | inner _ edge ih => exact TransitiveMembers.inner ih edge


/-- A body write frames the entire prefix of the header relation in both
directions, including the capture header's old containing families. -/
theorem body_write_earlier_members_iff (J : Jungle V) (old updated : V → Option V)
    (head : V) (body : List V) (writes : ∀ v, updated v = if v ∈ body then some head else old v)
    (oldStrict : StrictHeaders J old) (newStrict : StrictHeaders J updated) (outer v : V)
    (earlier : J.pre (some v) ≤ J.pre (some head)) :
    TransitiveMembers updated outer v ↔ TransitiveMembers old outer v := by
  constructor
  · intro member
    revert earlier
    induction member with
    | @direct target edge =>
      intro before
      exact TransitiveMembers.direct
        ((body_write_rank_frame J old updated head body writes newStrict target before).symm.trans edge)
    | @inner parent target _ edge ih =>
      intro before
      have parentBefore := Nat.le_trans (Nat.le_of_lt (newStrict target parent edge)) before
      exact TransitiveMembers.inner (ih parentBefore)
        ((body_write_rank_frame J old updated head body writes newStrict target before).symm.trans edge)
  · intro member
    exact body_write_earlier_members J old updated head body writes oldStrict newStrict outer v member earlier

/-- Every gained family member is inherited from a captured key, at the
capture header or one of that header's old containing families. -/
theorem body_write_all_members_gain (J : Jungle V) (old updated : V → Option V)
    (head : V) (body : List V) (writes : ∀ v, updated v = if v ∈ body then some head else old v)
    (oldStrict : StrictHeaders J old) (newStrict : StrictHeaders J updated) (outer v : V)
    (member : TransitiveMembers updated outer v) :
    TransitiveMembers old outer v ∨
      ((outer = head ∨ TransitiveMembers old outer head) ∧
        ∃ key, key ∈ body ∧ (key = v ∨ TransitiveMembers old key v)) := by
  induction member with
  | @direct target edge =>
    by_cases included : target ∈ body
    · have same : outer = head := Option.some.inj (edge.symm.trans (by rw [writes target, if_pos included]))
      exact Or.inr ⟨Or.inl same, target, included, Or.inl rfl⟩
    · have oldEdge : HeaderEdge old outer target := by
        rw [HeaderEdge, writes target, if_neg included] at edge
        exact edge
      exact Or.inl (TransitiveMembers.direct oldEdge)
  | @inner parent target previous edge ih =>
    by_cases included : target ∈ body
    · have same : parent = head := Option.some.inj (edge.symm.trans (by rw [writes target, if_pos included]))
      subst parent
      have oldParent := (body_write_earlier_members_iff J old updated head body writes oldStrict newStrict
        outer head (Nat.le_refl _)).mp previous
      exact Or.inr ⟨Or.inr oldParent, target, included, Or.inl rfl⟩
    · have oldEdge : HeaderEdge old parent target := by
        rw [HeaderEdge, writes target, if_neg included] at edge
        exact edge
      rcases ih with oldMember | ⟨anchor, key, captured, same | inherited⟩
      · exact Or.inl (TransitiveMembers.inner oldMember oldEdge)
      · exact Or.inr ⟨anchor, key, captured, Or.inr (TransitiveMembers.direct (same.symm ▸ oldEdge))⟩
      · exact Or.inr ⟨anchor, key, captured, Or.inr (TransitiveMembers.inner inherited oldEdge)⟩

/-- Current real tree edges are nonback, so their predecessors remain in
any family whose header is earlier than the start of that tree path. -/
theorem nonback_tree_anchor (I : CollapseInputs V) (valid : ValidInput I)
    (headers : V → Option V) (entries : NonbackEntries I headers) (outer head key : V)
    (earlier : I.jungle.pre (some outer) < I.jungle.pre (some head))
    (below : I.jungle.Anc head key) (member : TransitiveMembers headers outer key) :
    TransitiveMembers headers outer head := by
  revert member
  induction below with
  | refl => exact fun member => member
  | @tail source target history tree ih =>
    intro member
    have forward := I.jungle.parent_strict target
    rw [tree] at forward
    have nonback : staticBack I source target = false := by
      apply Bool.eq_false_iff.mpr
      intro back
      have reverse := ((ancestor_iff_interval I.jungle target source).mp ((staticBack_iff I source target).mp back).2).1
      omega
    have startBefore := ((ancestor_iff_interval I.jungle head source).mp history).1
    have different : source ≠ outer := by intro same; subst source; omega
    exact ih (entries outer source target (valid.realTree source target tree) nonback different member)

/-- Under the actual nonback boundary, every completed repair capture
preserves every existing transitive family, including late inner captures. -/
theorem repair_collect_members_mono (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntries I (effectiveHeaders headers overlay.heads)) (head : V) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body)
    (outer v : V) (member : TransitiveMembers (effectiveHeaders headers overlay.heads) outer v) :
    TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer v := by
  have oldStrict := properEffective_strict I.jungle headers overlay proper
  have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
  have newStrict := properEffective_strict I.jungle headers (writeBody overlay head body) nextProper
  have writes := writeBody_effective_headers headers overlay head body
  by_cases same : outer = head
  · subst outer
    exact body_write_keeps_members _ _ head body writes member
  · by_cases earlier : I.jungle.pre (some outer) < I.jungle.pre (some head)
    · have keptHead : ∀ key, key ∈ body → TransitiveMembers (effectiveHeaders headers overlay.heads) outer key →
          TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer head := by
        intro key included oldMember
        have below := (repair_collected_natural I valid registered headers overlay proper head collected included).2.1
        have nested := nonback_tree_anchor I valid _ entries outer head key earlier below oldMember
        exact body_write_earlier_members I.jungle _ _ head body writes oldStrict newStrict outer head nested (Nat.le_refl _)
      induction member with
      | @direct target edge =>
        by_cases included : target ∈ body
        · exact TransitiveMembers.inner (keptHead target included (TransitiveMembers.direct edge))
            (by rw [HeaderEdge, writes, if_pos included])
        · exact TransitiveMembers.direct (by rw [HeaderEdge, writes, if_neg included]; exact edge)
      | @inner parent target previous edge ih =>
        by_cases included : target ∈ body
        · exact TransitiveMembers.inner (keptHead target included (TransitiveMembers.inner previous edge))
            (by rw [HeaderEdge, writes, if_pos included])
        · exact TransitiveMembers.inner ih (by rw [HeaderEdge, writes, if_neg included]; exact edge)
    · have unequal : I.jungle.pre (some outer) ≠ I.jungle.pre (some head) := by
        intro equal
        exact same (Option.some.inj (I.jungle.pre_injective _ _ equal))
      have later : I.jungle.pre (some head) < I.jungle.pre (some outer) := by omega
      exact (dynamic_collect_later_members_frame I registered headers overlay proper head outer collected later v).mp member

/-- The frozen lifted representative owns its source through actual header
paths, independently of any current oracle stage agreement. -/
theorem repair_lift_group (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head source : V) :
    let key := (repairCollection I headers overlay proper head).lift source
    key = source ∨ TransitiveMembers (effectiveHeaders headers overlay.heads) key source := by
  dsimp only
  obtain ⟨n, run, _⟩ := findLoopHead_run I.jungle (effectiveHeaders headers overlay.heads)
    (properEffective_strict I.jungle headers overlay proper) source head
  have history := climbRun_header_path run
  change Reach (HeaderEdge (effectiveHeaders headers overlay.heads))
    ((repairCollection I headers overlay proper head).lift source) source at history
  by_cases same : (repairCollection I headers overlay proper head).lift source = source
  · exact Or.inl same
  · exact Or.inr ((header_members_iff_transitive I.jungle (effectiveHeaders headers overlay.heads)
      (fun p v edge => properEffective_strict I.jungle headers overlay proper v p edge) _ source).mp ⟨same, history⟩)

/-- Every nonback predecessor of an actual captured representative is the
capture header or a member of its post-write family. Enqueue exclusions are
resolved through the frozen source group, rather than ignored. -/
theorem repair_body_predecessor_member (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body)
    (target source : V) (included : target ∈ body) (edge : I.edge source target = true)
    (nonback : staticBack I source target = false) :
    source = head ∨ TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) head source := by
  let C := repairCollection I headers overlay proper head
  have writes := writeBody_effective_headers headers overlay head body
  by_cases atHead : source = head
  · exact Or.inl atHead
  · right
    by_cases self : source = target
    · subst source
      exact body_write_captures_group _ _ head body writes target included (Or.inl rfl)
    · have group := repair_lift_group I headers overlay proper head source
      by_cases keyHead : C.lift source = head
      · have oldMember : TransitiveMembers (effectiveHeaders headers overlay.heads) head source := by
          change C.lift source = source ∨ TransitiveMembers (effectiveHeaders headers overlay.heads) (C.lift source) source at group
          rw [keyHead] at group
          exact group.elim (fun same => False.elim (atHead same.symm)) id
        exact body_write_keeps_members _ _ head body writes oldMember
      · by_cases headed : C.eff (C.lift source) = some head
        · have keyMember : TransitiveMembers (effectiveHeaders headers overlay.heads) head (C.lift source) :=
            TransitiveMembers.direct headed
          have oldMember : TransitiveMembers (effectiveHeaders headers overlay.heads) head source := by
            change C.lift source = source ∨ TransitiveMembers (effectiveHeaders headers overlay.heads) (C.lift source) source at group
            exact group.elim (fun same => same ▸ keyMember) (transitive_members_compose _ keyMember)
          exact body_write_keeps_members _ _ head body writes oldMember
        · have raw : rawCandidate C source target = true := (rawCandidate_iff C source target).mpr ⟨edge, self, nonback⟩
          have expansion : expand C (C.lift source) target = true := (expand_iff C _ _).mpr
            ⟨(liftedRead_iff C _ _).mpr ⟨source, registered source, raw, rfl⟩, keyHead, headed⟩
          have keyIncluded : C.lift source ∈ body := (collected_body_exact C registered collected _).mpr
            (PredClosure.pred expansion ((collected_body_exact C registered collected target).mp included))
          exact body_write_captures_group _ _ head body writes (C.lift source) keyIncluded group

/-- Every actual capture preserves the simultaneous nonback boundaries.
Gained groups are accounted for at the capture head and its old ancestors. -/
theorem repair_collect_nonback_entries (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntries I (effectiveHeaders headers overlay.heads)) (head : V) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body) :
    NonbackEntries I (effectiveHeaders headers (writeBody overlay head body).heads) := by
  have oldStrict := properEffective_strict I.jungle headers overlay proper
  have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
  have newStrict := properEffective_strict I.jungle headers (writeBody overlay head body) nextProper
  have writes := writeBody_effective_headers headers overlay head body
  intro outer source target edge nonback different member
  rcases body_write_all_members_gain I.jungle _ _ head body writes oldStrict newStrict outer target member with
    oldMember | ⟨parent, key, captured, group⟩
  · exact repair_collect_members_mono I valid registered headers overlay proper entries head collected outer source
      (entries outer source target edge nonback different oldMember)
  · have acquired : source = head ∨
        TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) head source := by
      rcases group with same | inherited
      · subst target
        exact repair_body_predecessor_member I registered headers overlay proper head collected key source captured edge nonback
      · by_cases atKey : source = key
        · subst source
          exact Or.inr (body_write_captures_group _ _ head body writes key captured (Or.inl rfl))
        · exact Or.inr (body_write_captures_group _ _ head body writes key captured
            (Or.inr (entries key source target edge nonback atKey inherited)))
    rcases parent with same | oldParent
    · subst outer
      exact acquired.elim (fun atHead => False.elim (different atHead)) id
    · have keptParent := (body_write_earlier_members_iff I.jungle _ _ head body writes oldStrict newStrict
        outer head (Nat.le_refl _)).mpr oldParent
      rcases acquired with atHead | inside
      · exact atHead.symm ▸ keptParent
      · exact transitive_members_compose _ keptParent inside

/-- Actual deletion clearing derives every nonback boundary from the
primitive old forest and real-edge subset; no current oracle is supplied. -/
theorem deletion_clearing_nonback_entries (old current : CollapseInputs V) (oldValid : ValidInput old)
    (registered : ∀ v, v ∈ old.vertices) (unique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V)
    (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true) :
    let strict := maintained_strict_headers old registered unique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    NonbackEntries current (effectiveHeaders state.headers
      (clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected).heads) := by
  dsimp only
  intro head source target edge _ different member
  have initial := (maintained_clearing_members_exact old registered unique state forest current.jungle
    moved region parents head target).mp member
  exact (maintained_clearing_members_exact old registered unique state forest current.jungle
    moved region parents head source).mpr
      ⟨initial.1, old_member_real_predecessor old oldValid registered unique state forest head source target
        different (inclusion source target edge) initial.2⟩

/-- Arbitrary actual successful candidate orders preserve simultaneous
nonback entries and every initial family. Repeats require no extra premise. -/
theorem repairStages_entry_members (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (candidates : List V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntries I (effectiveHeaders headers overlay.heads)) {result : Overlay V}
    (success : repairStages I registered headers candidates overlay proper = some result) :
    NonbackEntries I (effectiveHeaders headers result.heads) ∧
      ∀ head v, TransitiveMembers (effectiveHeaders headers overlay.heads) head v →
        TransitiveMembers (effectiveHeaders headers result.heads) head v := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact ⟨entries, fun _ _ member => member⟩
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        have nextEntries := repair_collect_nonback_entries I valid registered headers overlay proper entries head collected
        have continued : repairStages I registered headers rest (writeBody overlay head body) nextProper = some result := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at success
        obtain ⟨finalEntries, kept⟩ := ih _ nextProper nextEntries continued
        exact ⟨finalEntries, fun outer v member => kept outer v
          (repair_collect_members_mono I valid registered headers overlay proper entries head collected outer v member)⟩
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper entries continued

/-- Every real current back source is already inherited or is an actual
repair seed's group. This resolves both seed enqueue exclusions exactly. -/
theorem repair_back_source_cases (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head source : V) (edge : I.edge source head = true) (back : staticBack I source head = true) :
    TransitiveMembers (effectiveHeaders headers overlay.heads) head source ∨
      repairSeeds I headers overlay proper head ((repairCollection I headers overlay proper head).lift source) = true := by
  let C := repairCollection I headers overlay proper head
  have group := repair_lift_group I headers overlay proper head source
  change C.lift source = source ∨ TransitiveMembers (effectiveHeaders headers overlay.heads) (C.lift source) source at group
  have different := (staticBack_iff I source head).mp back |>.1
  by_cases atHead : C.lift source = head
  · rw [atHead] at group
    exact Or.inl (group.elim (fun same => False.elim (different same.symm)) id)
  · by_cases headed : C.eff (C.lift source) = some head
    · have keyMember : TransitiveMembers (effectiveHeaders headers overlay.heads) head (C.lift source) :=
        TransitiveMembers.direct headed
      exact Or.inl (group.elim (fun same => same ▸ keyMember) (transitive_members_compose _ keyMember))
    · exact Or.inr ((repairSeeds_iff I headers overlay proper head _).mpr
        ⟨source, registered source, edge, back, rfl, atHead, headed⟩)

/-- Empty seeds already imply every back source is inherited at this header. -/
theorem repair_empty_seeds_back_members (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (empty : I.vertices.any (repairSeeds I headers overlay proper head) ≠ true)
    (source : V) (edge : I.edge source head = true) (back : staticBack I source head = true) :
    TransitiveMembers (effectiveHeaders headers overlay.heads) head source := by
  rcases repair_back_source_cases I registered headers overlay proper head source edge back with member | seeded
  · exact member
  · exact False.elim (empty (List.any_eq_true.mpr
      ⟨_, registered ((repairCollection I headers overlay proper head).lift source), seeded⟩))

/-- A successful actual capture saturates all current back sources at its
header, including old inherited groups and newly admitted lifted groups. -/
theorem repair_collect_back_members (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body)
    (source : V) (edge : I.edge source head = true) (back : staticBack I source head = true) :
    TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) head source := by
  have writes := writeBody_effective_headers headers overlay head body
  rcases repair_back_source_cases I registered headers overlay proper head source edge back with member | seeded
  · exact body_write_keeps_members _ _ head body writes member
  · have included := (collected_body_exact (repairCollection I headers overlay proper head) registered collected _).mpr
      (PredClosure.seed seeded)
    exact body_write_captures_group _ _ head body writes _ included
      (repair_lift_group I headers overlay proper head source)

/-- Each candidate's actual back-source coverage survives all later
captures by all-family monotonicity, regardless of order or repetitions. -/
theorem repairStages_back_members (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (candidates : List V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntries I (effectiveHeaders headers overlay.heads)) {result : Overlay V}
    (success : repairStages I registered headers candidates overlay proper = some result) :
    ∀ head source, head ∈ candidates → I.edge source head = true → staticBack I source head = true →
      TransitiveMembers (effectiveHeaders headers result.heads) head source := by
  induction candidates generalizing overlay with
  | nil =>
    intro head source included
    exact False.elim (List.not_mem_nil included)
  | cons candidate rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper candidate) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper candidate) with
      | none =>
        rw [repairStages_rejected I registered headers candidate rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper candidate collected
        have nextEntries := repair_collect_nonback_entries I valid registered headers overlay proper entries candidate collected
        have continued : repairStages I registered headers rest (writeBody overlay candidate body) nextProper = some result := by
          rwa [repairStages_collected I registered headers candidate rest overlay proper seeded body collected] at success
        have kept := (repairStages_entry_members I valid registered headers rest _ nextProper nextEntries continued).2
        intro head source included edge back
        rcases List.mem_cons.mp included with same | later
        · subst head
          exact kept candidate source (repair_collect_back_members I registered headers overlay proper candidate collected source edge back)
        · exact ih _ nextProper nextEntries continued head source later edge back
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      have kept := (repairStages_entry_members I valid registered headers rest overlay proper entries continued).2
      intro head source included edge back
      rcases List.mem_cons.mp included with same | later
      · subst head
        exact kept candidate source (repair_empty_seeds_back_members I registered headers overlay proper candidate seeded source edge back)
      · exact ih overlay proper entries continued head source later edge back

/-- Final back-source saturation turns the simultaneous nonback boundary
into complete real predecessor closure for every transitive family. -/
theorem nonback_back_family_entries (I : CollapseInputs V) (headers : V → Option V)
    (entries : NonbackEntries I headers) (backMembers : SaturatedBackMembers I headers) :
    FamilyEntries I headers := by
  intro head source target edge different member
  by_cases back : staticBack I source target = true
  · exact transitive_members_compose headers member (backMembers source target edge back)
  · exact entries head source target edge (Bool.eq_false_iff.mpr back) different member

/-- Complete predecessor closure and back-source saturation capture every
current natural member. This is a lower bound, with no accepted oracle,
HU assumption, correct output forest, or member-completeness premise. -/
theorem entries_natural_members_lower (I : CollapseInputs V) (headers : V → Option V)
    (entries : FamilyEntries I headers) (backMembers : SaturatedBackMembers I headers)
    {head v : V} (natural : NaturalMembers I head v) : TransitiveMembers headers head v := by
  have propagate : ∀ {a b}, Reach (inside (fun x y => I.edge x y = true) (I.jungle.Anc head)) a b →
      (b = head ∨ TransitiveMembers headers head b) → (a = head ∨ TransitiveMembers headers head a) := by
    intro a b walk
    induction walk with
    | refl => exact fun member => member
    | @tail source target _ step ih =>
      intro finished
      by_cases atHead : source = head
      · exact ih (Or.inl atHead)
      · rcases finished with same | member
        · subst target
          have back := (staticBack_iff I source head).mpr ⟨atHead, step.1⟩
          exact ih (Or.inr (backMembers source head step.2.2 back))
        · exact ih (Or.inr (entries head source target step.2.2 atHead member))
  exact (propagate natural.2.2 (Or.inl rfl)).elim (fun same => False.elim (natural.1 same)) id

omit [DecidableEq V] in
/-- Complete real entry closure and ancestry exclude both real and virtual
current entries that avoid a family header, including re-rooted components. -/
theorem family_entries_member_dominated (I : CollapseInputs V) (headers : V → Option V)
    (links : ∀ v parent, headers v = some parent → I.jungle.Anc parent v)
    (entries : FamilyEntries I headers) {head v : V} (member : TransitiveMembers headers head v) :
    Dominates (collapseGraph I) none (some head) (some v) := by
  refine Or.inr (Or.inr ?_)
  intro avoiding
  have outside : ∀ {node}, Reach (deleteVertex (collapseGraph I) (some head)) none node →
      ¬ ∃ vertex, node = some vertex ∧ TransitiveMembers headers head vertex := by
    intro node walk
    induction walk with
    | refl =>
      rintro ⟨vertex, impossible, _⟩
      contradiction
    | @tail a b _ edge ih =>
      rintro ⟨vertex, rfl, inside⟩
      rcases edge.2.2 with ⟨source, target, sourceNode, targetNode, real⟩ | ⟨_, target, targetNode, root⟩
      · have same : target = vertex := Option.some.inj targetNode.symm
        subst target
        have different : source ≠ head := by
          intro same
          exact edge.1 (sourceNode.trans (congrArg some same))
        exact ih ⟨source, sourceNode, entries head source vertex real different inside⟩
      · have same : target = vertex := Option.some.inj targetNode.symm
        subst target
        have below := transitive_members_ancestor_of_links I.jungle headers links inside
        have same := real_root_ancestor I.jungle root below
        exact edge.2.1 (congrArg some same.symm)
  exact outside avoiding ⟨v, rfl, member⟩

/-- An actual entry-closed forest containing all back sources proves HU
reducibility through the checked edge partition characterization. -/
theorem entries_saturation_hu (I : CollapseInputs V) (valid : ValidInput I) (headers : V → Option V)
    (links : ∀ v parent, headers v = some parent → I.jungle.Anc parent v)
    (entries : FamilyEntries I headers) (backMembers : SaturatedBackMembers I headers) :
    HUreducible (collapseGraph I) none := by
  apply back_dominated_augmented_hu I valid
  intro source head edge back
  exact family_entries_member_dominated I headers links entries (backMembers source head edge back)

end LNF.Reducible
