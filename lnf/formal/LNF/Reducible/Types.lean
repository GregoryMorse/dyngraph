module

public import LNF.Reducible.Membership

public section

/-! Exact static header types. Seedless/self stages create no members;
REDUCIBLE headers are exactly those with a nonempty stored direct body. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u}

structure TypeInvariant (processed : List V) (state : CollapseState V) : Prop where
  untouched : ∀ h, h ∉ processed → state.types h = .nonheader
  selfEmpty : ∀ h, state.types h = .self → state.bodies h = []
  reducibleExact : ∀ h, state.types h = .reducible ↔ state.bodies h ≠ []

theorem initial_type_invariant : TypeInvariant ([] : List V) initialState := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro h impossible
    contradiction
  · intro h
    simp [initialState]

theorem fresh_header_body_empty (processed : List V) (state : CollapseState V)
    (members : MemberInvariant processed state) (h : V) (fresh : h ∉ processed) :
    state.bodies h = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v included
  exact fresh (members.named v h ((members.bodies h v).mp included))

variable [DecidableEq V]

theorem seeded_body_nonempty (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (state : CollapseState V) (h : V) (seeded : I.vertices.any (staticSeeds I state h) = true)
    {body : List V} (success : collectValidate (staticCollection I state h) = some body) : body ≠ [] := by
  obtain ⟨k, _, seed⟩ := List.any_eq_true.mp seeded
  have included := (collected_body_exact (staticCollection I state h) registered success k).mpr
    (PredClosure.seed seed)
  intro empty
  rw [empty] at included
  exact List.not_mem_nil included

theorem captured_type_invariant (processed : List V) (state : CollapseState V) (h : V)
    (types : TypeInvariant processed state) (body : List V) (nonempty : body ≠ []) :
    TypeInvariant (h :: processed) (captureBody state h body) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p outside
    have different : p ≠ h := fun same => outside (List.mem_cons.mpr (Or.inl same))
    have old : p ∉ processed := fun present => outside (List.mem_cons_of_mem h present)
    simp [captureBody, different, types.untouched p old]
  · intro p self
    by_cases current : p = h
    · subst p
      simp [captureBody] at self
    · have oldSelf : state.types p = .self := by simpa [captureBody, current] using self
      simpa [captureBody, current] using types.selfEmpty p oldSelf
  · intro p
    by_cases current : p = h
    · subst p
      simp [captureBody, nonempty]
    · simpa [captureBody, current] using types.reducibleExact p

theorem seedless_type_invariant (I : CollapseInputs V) (processed : List V) (state : CollapseState V)
    (h : V) (types : TypeInvariant processed state) (empty : state.bodies h = []) :
    TypeInvariant (h :: processed) (markSeedless I state h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p outside
    have different : p ≠ h := fun same => outside (List.mem_cons.mpr (Or.inl same))
    have old : p ∉ processed := fun present => outside (List.mem_cons_of_mem h present)
    simp [markSeedless, different, types.untouched p old]
  · intro p self
    by_cases current : p = h
    · subst p
      exact empty
    · have oldSelf : state.types p = .self := by simpa [markSeedless, current] using self
      exact types.selfEmpty p oldSelf
  · intro p
    by_cases current : p = h
    · subst p
      cases selfEdge : I.edge h h <;> simp [markSeedless, selfEdge, empty]
    · simpa [markSeedless, current] using types.reducibleExact p

theorem collapseStep_type_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state next : CollapseState V) (h : V)
    (members : MemberInvariant processed state) (types : TypeInvariant processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (success : collapseStep I state h = some next) : TypeInvariant (h :: processed) next := by
  by_cases seeded : I.vertices.any (staticSeeds I state h) = true
  · rw [collapseStep, if_pos seeded] at success
    cases collected : collectValidate (staticCollection I state h) with
    | none => simp [collected] at success
    | some body =>
      simp only [collected, Option.map_some, Option.some.injEq] at success
      rw [← success]
      exact captured_type_invariant processed state h types body
        (seeded_body_nonempty I registered state h seeded collected)
  · rw [collapseStep, if_neg seeded] at success
    have same := Option.some.inj success
    rw [← same]
    have fresh := stage_header_unprocessed I.jungle processed h previous
    exact seedless_type_invariant I processed state h types (fresh_header_body_empty processed state members h fresh)

theorem collapseStages_type_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (order processed : List V) (state finalState : CollapseState V)
    (ordered : order.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (separated : ∀ h, h ∈ order → ∀ p, p ∈ processed →
      I.jungle.pre (some h) < I.jungle.pre (some p))
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (types : TypeInvariant processed state) (success : collapseStages I order state = some finalState) :
    TypeInvariant (order.reverse ++ processed) finalState := by
  induction order generalizing processed state with
  | nil =>
    have same : state = finalState := Option.some.inj success
    rw [← same]
    simpa using types
  | cons h rest ih =>
    have sorted := List.pairwise_cons.mp ordered
    have previous := separated h List.mem_cons_self
    cases executed : collapseStep I state h with
    | none => simp [collapseStages, executed] at success
    | some next =>
      have nextStructure := collapseStep_invariant I registered processed state next h structureInv previous executed
      have nextMembers := collapseStep_member_invariant I registered processed state next h structureInv members previous executed
      have nextTypes := collapseStep_type_invariant I registered processed state next h members types previous executed
      have nextSeparated : ∀ v, v ∈ rest → ∀ p, p ∈ h :: processed →
          I.jungle.pre (some v) < I.jungle.pre (some p) := by
        intro v inRest p inPast
        rcases List.mem_cons.mp inPast with atHead | old
        · subst p; exact sorted.1 v inRest
        · exact separated v (List.mem_cons_of_mem h inRest) p old
      have nextSuccess : collapseStages I rest next = some finalState := by
        simpa only [collapseStages, executed] using success
      have result := ih (h :: processed) next sorted.2 nextSeparated nextStructure nextMembers nextTypes nextSuccess
      simpa [List.reverse_cons, List.append_assoc] using result

theorem collapse_type_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state) :
    TypeInvariant (reversePreorder I).reverse state := by
  have separated : ∀ h, h ∈ reversePreorder I → ∀ p, p ∈ ([] : List V) →
      I.jungle.pre (some h) < I.jungle.pre (some p) := by
    intro h _ p absent
    exact False.elim (List.not_mem_nil absent)
  have result := collapseStages_type_invariant I registered (reversePreorder I) [] initialState state
    (reversePreorder_strict I unique) separated (initial_stage_invariant I.jungle) initial_member_invariant
    initial_type_invariant success
  simpa using result

theorem collapse_self_members_empty (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state)
    (h : V) (self : state.types h = .self) :
    state.bodies h = [] ∧ ∀ v, ¬ TransitiveMembers state.headers h v := by
  have empty := (collapse_type_invariant I registered unique success).selfEmpty h self
  refine ⟨empty, ?_⟩
  intro v member
  induction member with
  | @direct v edge =>
    have included := (collapse_direct_members_exact I registered unique success h v).mpr edge
    rw [empty] at included
    exact List.not_mem_nil included
  | inner _ _ ih => exact ih

def ClassifiedTypes (I : CollapseInputs V) (processed : List V) (state : CollapseState V) : Prop :=
  ∀ h, h ∈ processed → state.types h =
    if (state.bodies h).isEmpty then (if I.edge h h then .self else .nonheader) else .reducible

omit [DecidableEq V] in
theorem initial_classified_types (I : CollapseInputs V) : ClassifiedTypes I [] initialState := by
  intro h absent
  exact False.elim (List.not_mem_nil absent)

theorem captured_classified_types (I : CollapseInputs V) (processed : List V)
    (state : CollapseState V) (h : V) (body : List V) (nonempty : body ≠ [])
    (old : ClassifiedTypes I processed state) : ClassifiedTypes I (h :: processed) (captureBody state h body) := by
  have nonempty' : body.isEmpty = false := by
    cases body with
    | nil => exact False.elim (nonempty rfl)
    | cons => rfl
  intro p present
  by_cases current : p = h
  · subst p
    simp [captureBody, nonempty']
  · have inPast : p ∈ processed := (List.mem_cons.mp present).resolve_left current
    simpa [captureBody, current] using old p inPast

theorem seedless_classified_types (I : CollapseInputs V) (processed : List V)
    (state : CollapseState V) (h : V) (empty : state.bodies h = [])
    (old : ClassifiedTypes I processed state) : ClassifiedTypes I (h :: processed) (markSeedless I state h) := by
  intro p present
  by_cases current : p = h
  · subst p
    simp [markSeedless, empty]
  · have inPast : p ∈ processed := (List.mem_cons.mp present).resolve_left current
    simpa [markSeedless, current] using old p inPast

theorem collapseStep_classified_types (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state next : CollapseState V) (h : V)
    (members : MemberInvariant processed state) (old : ClassifiedTypes I processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (success : collapseStep I state h = some next) : ClassifiedTypes I (h :: processed) next := by
  by_cases seeded : I.vertices.any (staticSeeds I state h) = true
  · rw [collapseStep, if_pos seeded] at success
    cases collected : collectValidate (staticCollection I state h) with
    | none => simp [collected] at success
    | some body =>
      simp only [collected, Option.map_some, Option.some.injEq] at success
      rw [← success]
      exact captured_classified_types I processed state h body
        (seeded_body_nonempty I registered state h seeded collected) old
  · rw [collapseStep, if_neg seeded] at success
    have same := Option.some.inj success
    rw [← same]
    have fresh := stage_header_unprocessed I.jungle processed h previous
    exact seedless_classified_types I processed state h (fresh_header_body_empty processed state members h fresh) old

theorem collapseStages_classified_types (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (order processed : List V) (state finalState : CollapseState V)
    (ordered : order.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (separated : ∀ h, h ∈ order → ∀ p, p ∈ processed →
      I.jungle.pre (some h) < I.jungle.pre (some p))
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (old : ClassifiedTypes I processed state) (success : collapseStages I order state = some finalState) :
    ClassifiedTypes I (order.reverse ++ processed) finalState := by
  induction order generalizing processed state with
  | nil =>
    have same : state = finalState := Option.some.inj success
    rw [← same]
    simpa using old
  | cons h rest ih =>
    have sorted := List.pairwise_cons.mp ordered
    have previous := separated h List.mem_cons_self
    cases executed : collapseStep I state h with
    | none => simp [collapseStages, executed] at success
    | some next =>
      have nextStructure := collapseStep_invariant I registered processed state next h structureInv previous executed
      have nextMembers := collapseStep_member_invariant I registered processed state next h structureInv members previous executed
      have nextTypes := collapseStep_classified_types I registered processed state next h members old previous executed
      have nextSeparated : ∀ v, v ∈ rest → ∀ p, p ∈ h :: processed →
          I.jungle.pre (some v) < I.jungle.pre (some p) := by
        intro v inRest p inPast
        rcases List.mem_cons.mp inPast with atHead | older
        · subst p; exact sorted.1 v inRest
        · exact separated v (List.mem_cons_of_mem h inRest) p older
      have nextSuccess : collapseStages I rest next = some finalState := by
        simpa only [collapseStages, executed] using success
      have result := ih (h :: processed) next sorted.2 nextSeparated nextStructure nextMembers nextTypes nextSuccess
      simpa [List.reverse_cons, List.append_assoc] using result

theorem collapse_types_exact (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state) (h : V) :
    state.types h =
      if (state.bodies h).isEmpty then (if I.edge h h then .self else .nonheader) else .reducible := by
  have separated : ∀ g, g ∈ reversePreorder I → ∀ p, p ∈ ([] : List V) →
      I.jungle.pre (some g) < I.jungle.pre (some p) := by
    intro g _ p absent
    exact False.elim (List.not_mem_nil absent)
  have result := collapseStages_classified_types I registered (reversePreorder I) [] initialState state
    (reversePreorder_strict I unique) separated (initial_stage_invariant I.jungle) initial_member_invariant
    (initial_classified_types I) success
  have processed : h ∈ (reversePreorder I).reverse ++ [] := by
    simpa using List.mem_reverse.mpr ((reversePreorder_registered I h).mpr (registered h))
  exact result h processed

end LNF.Reducible