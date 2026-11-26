module

public import LNF.Reducible.Membership
public import LNF.Reducible.Input

public section

/-! Back-edge capture in the actual static execution. Absorbed sources remain
transitive members when enclosing groups are merged later. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

@[expose] def BackMembers (I : CollapseInputs V) (processed : List V) (state : CollapseState V) : Prop :=
  ∀ h, h ∈ processed → ∀ w, I.edge w h = true → staticBack I w h = true →
    Reach (HeaderEdge state.headers) h w

theorem initial_back_members (I : CollapseInputs V) : BackMembers I [] initialState := by
  intro h absent
  exact False.elim (List.not_mem_nil absent)

theorem captured_back_members (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state : CollapseState V) (h : V)
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (oldBack : BackMembers I processed state)
    {body : List V} (success : collectValidate (staticCollection I state h) = some body) :
    BackMembers I (h :: processed) (captureBody state h body) := by
  have representatives := fun v included => static_body_representatives I state h registered
    structureInv.partition success (k := v) included
  have preserve := capture_preserves_old_link state h body members.roots representatives
  intro v present w edge back
  rcases List.mem_cons.mp present with current | old
  · subst v
    have classification := (staticBack_iff I w h).mp back
    have seed := (staticSeeds_iff I state h (state.owner w)).mpr
      ⟨w, registered w, edge, classification.1, classification.2, rfl⟩
    have included := (collected_body_exact (staticCollection I state h) registered success _).mpr
      (PredClosure.seed seed)
    have captured : HeaderEdge (captureBody state h body).headers h (state.owner w) :=
      capture_header_exact state h body _ included
    exact reach_trans (reach_edge captured) (reach_mono preserve (members.chains w))
  · exact reach_mono preserve (oldBack v old w edge back)

theorem seedless_back_members (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state : CollapseState V) (h : V)
    (oldBack : BackMembers I processed state)
    (noSeeds : I.vertices.any (staticSeeds I state h) = false) :
    BackMembers I (h :: processed) (markSeedless I state h) := by
  intro v present w edge back
  rcases List.mem_cons.mp present with current | old
  · subst v
    have classification := (staticBack_iff I w h).mp back
    have seed := (staticSeeds_iff I state h (state.owner w)).mpr
      ⟨w, registered w, edge, classification.1, classification.2, rfl⟩
    exact False.elim ((List.any_eq_false.mp noSeeds) _ (registered _) seed)
  · exact oldBack v old w edge back

theorem collapseStep_back_members (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state next : CollapseState V) (h : V)
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (oldBack : BackMembers I processed state) (success : collapseStep I state h = some next) :
    BackMembers I (h :: processed) next := by
  by_cases seeded : I.vertices.any (staticSeeds I state h) = true
  · rw [collapseStep, if_pos seeded] at success
    cases collected : collectValidate (staticCollection I state h) with
    | none => simp [collected] at success
    | some body =>
      simp only [collected, Option.map_some, Option.some.injEq] at success
      rw [← success]
      exact captured_back_members I registered processed state h structureInv members oldBack collected
  · rw [collapseStep, if_neg seeded] at success
    have same := Option.some.inj success
    rw [← same]
    exact seedless_back_members I registered processed state h oldBack (Bool.eq_false_iff.mpr seeded)

theorem collapseStages_back_members (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (order processed : List V) (state finalState : CollapseState V)
    (ordered : order.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (separated : ∀ h, h ∈ order → ∀ p, p ∈ processed →
      I.jungle.pre (some h) < I.jungle.pre (some p))
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (oldBack : BackMembers I processed state)
    (success : collapseStages I order state = some finalState) :
    BackMembers I (order.reverse ++ processed) finalState := by
  induction order generalizing processed state with
  | nil =>
    have same : state = finalState := Option.some.inj success
    rw [← same]
    simpa using oldBack
  | cons h rest ih =>
    have sorted := List.pairwise_cons.mp ordered
    have previous := separated h List.mem_cons_self
    cases executed : collapseStep I state h with
    | none => simp [collapseStages, executed] at success
    | some next =>
      have nextStructure := collapseStep_invariant I registered processed state next h structureInv previous executed
      have nextMembers := collapseStep_member_invariant I registered processed state next h structureInv members previous executed
      have nextBack := collapseStep_back_members I registered processed state next h structureInv members oldBack executed
      have nextSeparated : ∀ v, v ∈ rest → ∀ p, p ∈ h :: processed →
          I.jungle.pre (some v) < I.jungle.pre (some p) := by
        intro v inRest p inPast
        rcases List.mem_cons.mp inPast with atHead | old
        · subst p; exact sorted.1 v inRest
        · exact separated v (List.mem_cons_of_mem h inRest) p old
      have nextSuccess : collapseStages I rest next = some finalState := by
        simpa only [collapseStages, executed] using success
      have result := ih (h :: processed) next sorted.2 nextSeparated nextStructure nextMembers nextBack nextSuccess
      simpa [List.reverse_cons, List.append_assoc] using result

theorem collapse_back_members (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state) :
    BackMembers I (reversePreorder I).reverse state := by
  have separated : ∀ h, h ∈ reversePreorder I → ∀ p, p ∈ ([] : List V) →
      I.jungle.pre (some h) < I.jungle.pre (some p) := by
    intro h _ p absent
    exact False.elim (List.not_mem_nil absent)
  have result := collapseStages_back_members I registered (reversePreorder I) [] initialState state
    (reversePreorder_strict I unique) separated (initial_stage_invariant I.jungle) initial_member_invariant
    (initial_back_members I) success
  simpa using result

theorem collapse_success_back_dominated (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state) : BackDominated I := by
  have captured := collapse_back_members I registered unique success
  have strict := collapse_header_strict I registered unique success
  intro w h edge back
  have processed : h ∈ (reversePreorder I).reverse :=
    List.mem_reverse.mpr ((reversePreorder_registered I h).mpr (registered h))
  have history := captured h processed w edge back
  have different := ((staticBack_iff I w h).mp back).1
  have member := (header_members_iff_transitive I.jungle state.headers strict h w).mp
    ⟨Ne.symm different, history⟩
  exact collapse_header_dominance I registered unique success member

theorem collapse_success_augmented_hu (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state) :
    HUreducible (collapseGraph I) none :=
  back_dominated_augmented_hu I valid (collapse_success_back_dominated I registered unique success)

end LNF.Reducible