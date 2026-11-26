module

public import LNF.Reducible.Collapse

public section

/-! Whole-execution structural invariants of the static collapse. Successful
stages establish freshness from reverse preorder, rather than assuming that
an unprocessed header is a representative. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u}

structure StageInvariant (J : Jungle V) (processed : List V) (state : CollapseState V) : Prop where
  partition : ∀ v, state.owner (state.owner v) = state.owner v
  subtree : ∀ v, J.Anc (state.owner v) v
  origins : ∀ v, state.owner v = v ∨ state.owner v ∈ processed
  links : ∀ v p, state.headers v = some p → J.Anc p v ∧ p ≠ v

theorem initial_stage_invariant (J : Jungle V) : StageInvariant J [] initialState := by
  refine ⟨fun _ => rfl, fun v => ancestor_refl J v, fun _ => Or.inl rfl, ?_⟩
  intro v p impossible
  contradiction

theorem stage_header_root (J : Jungle V) (processed : List V) (state : CollapseState V)
    (invariant : StageInvariant J processed state) (h : V)
    (previous : ∀ p, p ∈ processed → J.pre (some h) < J.pre (some p)) :
    state.owner h = h := by
  rcases invariant.origins h with root | old
  · exact root
  · have later := previous _ old
    have ancestor := ((ancestor_iff_interval J _ _).mp (invariant.subtree h)).1
    omega

theorem stage_header_unprocessed (J : Jungle V) (processed : List V) (h : V)
    (previous : ∀ p, p ∈ processed → J.pre (some h) < J.pre (some p)) :
    h ∉ processed := by
  intro present
  exact Nat.lt_irrefl _ (previous h present)

theorem stage_fresh_owner (J : Jungle V) (processed : List V) (state : CollapseState V)
    (invariant : StageInvariant J processed state) (h : V) (fresh : h ∉ processed)
    (v : V) (same : state.owner v = h) : v = h := by
  rcases invariant.origins v with identity | old
  · exact identity.symm.trans same
  · exact False.elim (fresh (same ▸ old))

variable [DecidableEq V]

theorem seedless_stage_invariant (I : CollapseInputs V) (processed : List V)
    (state : CollapseState V) (h : V) (invariant : StageInvariant I.jungle processed state) :
    StageInvariant I.jungle (h :: processed) (markSeedless I state h) := by
  refine ⟨invariant.partition, invariant.subtree, ?_, invariant.links⟩
  intro v
  rcases invariant.origins v with identity | old
  · exact Or.inl identity
  · exact Or.inr (List.mem_cons_of_mem h old)

theorem captured_stage_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state : CollapseState V) (h : V)
    (invariant : StageInvariant I.jungle processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    {body : List V} (success : collectValidate (staticCollection I state h) = some body) :
    StageInvariant I.jungle (h :: processed) (captureBody state h body) := by
  have root := stage_header_root I.jungle processed state invariant h previous
  have fresh := stage_header_unprocessed I.jungle processed h previous
  have freshOwner := stage_fresh_owner I.jungle processed state invariant h fresh
  have excluded := static_body_excludes_header I state h registered freshOwner success
  have bodySubtree := fun v included => static_body_subtree I state h registered success (k := v) included
  refine ⟨capture_preserves_partition state h body invariant.partition root,
    capture_group_subtree I.jungle state h body invariant.subtree bodySubtree, ?_, ?_⟩
  · intro v
    by_cases captured : state.owner v = h ∨ state.owner v ∈ body
    · change (if state.owner v = h ∨ state.owner v ∈ body then h else state.owner v) = v ∨
        (if state.owner v = h ∨ state.owner v ∈ body then h else state.owner v) ∈ h :: processed
      rw [if_pos captured]
      exact Or.inr List.mem_cons_self
    · change (if state.owner v = h ∨ state.owner v ∈ body then h else state.owner v) = v ∨
        (if state.owner v = h ∨ state.owner v ∈ body then h else state.owner v) ∈ h :: processed
      rw [if_neg captured]
      rcases invariant.origins v with identity | old
      · exact Or.inl identity
      · exact Or.inr (List.mem_cons_of_mem h old)
  · intro v p link
    by_cases included : v ∈ body
    · have same := Option.some.inj ((capture_header_exact state h body v included).symm.trans link)
      subst p
      refine ⟨bodySubtree v included, ?_⟩
      intro identity
      exact excluded (identity.symm ▸ included)
    · exact invariant.links v p ((capture_headers_frame state h body v included).symm.trans link)

theorem collapseStep_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state next : CollapseState V) (h : V)
    (invariant : StageInvariant I.jungle processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (success : collapseStep I state h = some next) :
    StageInvariant I.jungle (h :: processed) next := by
  by_cases seeded : I.vertices.any (staticSeeds I state h) = true
  · rw [collapseStep, if_pos seeded] at success
    cases collected : collectValidate (staticCollection I state h) with
    | none => simp [collected] at success
    | some body =>
      simp only [collected, Option.map_some, Option.some.injEq] at success
      rw [← success]
      exact captured_stage_invariant I registered processed state h invariant previous collected
  · rw [collapseStep, if_neg seeded] at success
    have same := Option.some.inj success
    rw [← same]
    exact seedless_stage_invariant I processed state h invariant

omit [DecidableEq V] in
theorem reversePreorder_strict (I : CollapseInputs V) (unique : I.vertices.Nodup) :
    (reversePreorder I).Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)) := by
  have ordered := reversePreorder_order I
  have different : (reversePreorder I).Pairwise (fun a b => a ≠ b) :=
    (List.mergeSort_perm I.vertices _).nodup_iff.mpr unique
  apply List.Pairwise.imp₂ ?_ ordered different
  intro a b weak distinct
  have unequal : I.jungle.pre (some b) ≠ I.jungle.pre (some a) := by
    intro same
    exact distinct (Option.some.inj (I.jungle.pre_injective _ _ same)).symm
  exact Nat.lt_of_le_of_ne weak unequal

theorem collapseStages_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (order processed : List V) (state finalState : CollapseState V)
    (ordered : order.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (separated : ∀ h, h ∈ order → ∀ p, p ∈ processed →
      I.jungle.pre (some h) < I.jungle.pre (some p))
    (invariant : StageInvariant I.jungle processed state)
    (success : collapseStages I order state = some finalState) :
    StageInvariant I.jungle (order.reverse ++ processed) finalState := by
  induction order generalizing processed state with
  | nil =>
    have same : state = finalState := Option.some.inj success
    rw [← same]
    simpa using invariant
  | cons h rest ih =>
    have sorted := List.pairwise_cons.mp ordered
    have previous := separated h List.mem_cons_self
    cases executed : collapseStep I state h with
    | none => simp [collapseStages, executed] at success
    | some next =>
      have nextInvariant := collapseStep_invariant I registered processed state next h
        invariant previous executed
      have nextSeparated : ∀ v, v ∈ rest → ∀ p, p ∈ h :: processed →
          I.jungle.pre (some v) < I.jungle.pre (some p) := by
        intro v inRest p inPast
        rcases List.mem_cons.mp inPast with atHead | old
        · subst p
          exact sorted.1 v inRest
        · exact separated v (List.mem_cons_of_mem h inRest) p old
      have nextSuccess : collapseStages I rest next = some finalState := by
        simpa only [collapseStages, executed] using success
      have result := ih (h :: processed) next sorted.2 nextSeparated nextInvariant nextSuccess
      simpa [List.reverse_cons, List.append_assoc] using result

theorem collapse_stage_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state) :
    StageInvariant I.jungle (reversePreorder I).reverse state := by
  have separated : ∀ h, h ∈ reversePreorder I → ∀ p, p ∈ ([] : List V) →
      I.jungle.pre (some h) < I.jungle.pre (some p) := by
    intro h _ p absent
    exact False.elim (List.not_mem_nil absent)
  have result := collapseStages_invariant I registered (reversePreorder I) [] initialState state
    (reversePreorder_strict I unique) separated (initial_stage_invariant I.jungle) success
  simpa using result

end LNF.Reducible