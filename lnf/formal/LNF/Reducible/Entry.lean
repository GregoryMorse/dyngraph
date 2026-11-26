module

public import LNF.Reducible.Stages

public section

/-! Real-edge group boundaries and absorbed back edges. These are proved
from the discrete partition through every successful actual collapse step.
No dominance or loop-body correctness conclusion is assumed as an invariant. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

structure EntryInvariant (I : CollapseInputs V) (processed : List V)
    (state : CollapseState V) : Prop where
  entries : ∀ w v, I.edge w v = true → state.owner w ≠ state.owner v → v = state.owner v
  back : ∀ v, v ∈ processed → ∀ w, I.edge w v = true → staticBack I w v = true →
    state.owner w = state.owner v

theorem initial_entry_invariant (I : CollapseInputs V) : EntryInvariant I [] initialState := by
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  intro v absent
  exact False.elim (List.not_mem_nil absent)

theorem capture_owner_hit (state : CollapseState V) (h : V) (body : List V) (v : V)
    (captured : state.owner v = h ∨ state.owner v ∈ body) :
    (captureBody state h body).owner v = h := by
  simp only [captureBody, if_pos captured]

theorem capture_owner_miss (state : CollapseState V) (h : V) (body : List V) (v : V)
    (outside : ¬ (state.owner v = h ∨ state.owner v ∈ body)) :
    (captureBody state h body).owner v = state.owner v := by
  simp only [captureBody, if_neg outside]

theorem capture_owner_coarsens (state : CollapseState V) (h : V) (body : List V) (w v : V)
    (same : state.owner w = state.owner v) :
    (captureBody state h body).owner w = (captureBody state h body).owner v := by
  exact congrArg (fun k => if k = h ∨ k ∈ body then h else k) same

theorem static_body_predecessor_capture (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state : CollapseState V) (h : V)
    (structureInv : StageInvariant I.jungle processed state)
    (entryInv : EntryInvariant I processed state)
    (completeBefore : ∀ v, I.jungle.pre (some h) < I.jungle.pre (some v) → v ∈ processed)
    {body : List V} (success : collectValidate (staticCollection I state h) = some body)
    (excludes : h ∉ body) (v w : V) (included : v ∈ body) (edge : I.edge w v = true) :
    state.owner w = h ∨ state.owner w ∈ body := by
  have representative := static_body_representatives I state h registered structureInv.partition success included
  have ancestor := static_body_subtree I state h registered success included
  have different : h ≠ v := fun same => excludes (same.symm ▸ included)
  have processedV := completeBefore v (proper_ancestor_pre_lt ancestor different)
  by_cases self : w = v
  · subst w
    exact Or.inr (representative.symm ▸ included)
  · by_cases back : staticBack I w v = true
    · have same := (entryInv.back v processedV w edge back).trans representative
      exact Or.inr (same.symm ▸ included)
    · by_cases atHead : state.owner w = h
      · exact Or.inl atHead
      · have notBack : ¬ (w ≠ v ∧ I.jungle.Anc v w) :=
          fun classified => back ((staticBack_iff I w v).mpr classified)
        have expansion : expand (staticCollection I state h) (state.owner w) v = true :=
          (static_expansion_iff I state h (state.owner w) v).mpr
            ⟨atHead, w, registered w, edge, self, notBack, rfl⟩
        have closure := (collected_body_exact (staticCollection I state h) registered success v).mp included
        exact Or.inr ((collected_body_exact (staticCollection I state h) registered success _).mpr
          (PredClosure.pred expansion closure))

theorem captured_entry_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state : CollapseState V) (h : V)
    (structureInv : StageInvariant I.jungle processed state)
    (entryInv : EntryInvariant I processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (completeBefore : ∀ v, I.jungle.pre (some h) < I.jungle.pre (some v) → v ∈ processed)
    {body : List V} (success : collectValidate (staticCollection I state h) = some body) :
    EntryInvariant I (h :: processed) (captureBody state h body) := by
  have root := stage_header_root I.jungle processed state structureInv h previous
  have fresh := stage_header_unprocessed I.jungle processed h previous
  have freshOwner := stage_fresh_owner I.jungle processed state structureInv h fresh
  have excludes := static_body_excludes_header I state h registered freshOwner success
  refine ⟨?_, ?_⟩
  · intro w v edge cross
    have oldCross : state.owner w ≠ state.owner v :=
      fun same => cross (capture_owner_coarsens state h body w v same)
    have target := entryInv.entries w v edge oldCross
    by_cases captured : state.owner v = h ∨ state.owner v ∈ body
    · have newTarget := capture_owner_hit state h body v captured
      rcases captured with atHead | inBody
      · exact (target.trans atHead).trans newTarget.symm
      · have included : v ∈ body := target.symm ▸ inBody
        have source := static_body_predecessor_capture I registered processed state h structureInv
          entryInv completeBefore success excludes v w included edge
        exact False.elim (cross ((capture_owner_hit state h body w source).trans newTarget.symm))
    · exact target.trans (capture_owner_miss state h body v captured).symm
  · intro v present w edge back
    rcases List.mem_cons.mp present with current | old
    · subst v
      have classification := (staticBack_iff I w h).mp back
      have seed : staticSeeds I state h (state.owner w) = true :=
        (staticSeeds_iff I state h (state.owner w)).mpr
          ⟨w, registered w, edge, classification.1, classification.2, rfl⟩
      have included := (collected_body_exact (staticCollection I state h) registered success _).mpr
        (PredClosure.seed seed)
      exact (capture_owner_hit state h body w (Or.inr included)).trans
        (capture_owner_hit state h body h (Or.inl root)).symm
    · exact capture_owner_coarsens state h body w v (entryInv.back v old w edge back)

theorem seedless_entry_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state : CollapseState V) (h : V)
    (entryInv : EntryInvariant I processed state)
    (noSeeds : I.vertices.any (staticSeeds I state h) = false) :
    EntryInvariant I (h :: processed) (markSeedless I state h) := by
  refine ⟨entryInv.entries, ?_⟩
  intro v present w edge back
  rcases List.mem_cons.mp present with current | old
  · subst v
    have classification := (staticBack_iff I w h).mp back
    have seed : staticSeeds I state h (state.owner w) = true :=
      (staticSeeds_iff I state h (state.owner w)).mpr
        ⟨w, registered w, edge, classification.1, classification.2, rfl⟩
    exact False.elim ((List.any_eq_false.mp noSeeds) _ (registered _) seed)
  · exact entryInv.back v old w edge back

theorem collapseStep_entry_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state next : CollapseState V) (h : V)
    (structureInv : StageInvariant I.jungle processed state)
    (entryInv : EntryInvariant I processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (completeBefore : ∀ v, I.jungle.pre (some h) < I.jungle.pre (some v) → v ∈ processed)
    (success : collapseStep I state h = some next) : EntryInvariant I (h :: processed) next := by
  by_cases seeded : I.vertices.any (staticSeeds I state h) = true
  · rw [collapseStep, if_pos seeded] at success
    cases collected : collectValidate (staticCollection I state h) with
    | none => simp [collected] at success
    | some body =>
      simp only [collected, Option.map_some, Option.some.injEq] at success
      rw [← success]
      exact captured_entry_invariant I registered processed state h structureInv entryInv previous
        completeBefore collected
  · rw [collapseStep, if_neg seeded] at success
    have same := Option.some.inj success
    rw [← same]
    exact seedless_entry_invariant I registered processed state h entryInv (Bool.eq_false_iff.mpr seeded)

theorem order_covers_before (I : CollapseInputs V) (h : V) (rest processed : List V)
    (covered : ∀ v, v ∈ processed ∨ v ∈ h :: rest)
    (later : ∀ v, v ∈ rest → I.jungle.pre (some v) < I.jungle.pre (some h))
    (v : V) (earlier : I.jungle.pre (some h) < I.jungle.pre (some v)) : v ∈ processed := by
  rcases covered v with old | pending
  · exact old
  · rcases List.mem_cons.mp pending with same | remaining
    · subst v
      exact False.elim (Nat.lt_irrefl _ earlier)
    · have opposite := later v remaining
      omega

theorem collapseStages_entry_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (order processed : List V) (state finalState : CollapseState V)
    (ordered : order.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (separated : ∀ h, h ∈ order → ∀ p, p ∈ processed →
      I.jungle.pre (some h) < I.jungle.pre (some p))
    (covered : ∀ v, v ∈ processed ∨ v ∈ order)
    (structureInv : StageInvariant I.jungle processed state)
    (entryInv : EntryInvariant I processed state)
    (success : collapseStages I order state = some finalState) :
    EntryInvariant I (order.reverse ++ processed) finalState := by
  induction order generalizing processed state with
  | nil =>
    have same : state = finalState := Option.some.inj success
    rw [← same]
    simpa using entryInv
  | cons h rest ih =>
    have sorted := List.pairwise_cons.mp ordered
    have previous := separated h List.mem_cons_self
    have completeBefore := order_covers_before I h rest processed covered sorted.1
    cases executed : collapseStep I state h with
    | none => simp [collapseStages, executed] at success
    | some next =>
      have nextStructure := collapseStep_invariant I registered processed state next h structureInv previous executed
      have nextEntry := collapseStep_entry_invariant I registered processed state next h structureInv entryInv
        previous completeBefore executed
      have nextSeparated : ∀ v, v ∈ rest → ∀ p, p ∈ h :: processed →
          I.jungle.pre (some v) < I.jungle.pre (some p) := by
        intro v inRest p inPast
        rcases List.mem_cons.mp inPast with atHead | old
        · subst p; exact sorted.1 v inRest
        · exact separated v (List.mem_cons_of_mem h inRest) p old
      have nextCovered : ∀ v, v ∈ h :: processed ∨ v ∈ rest := by
        intro v
        rcases covered v with old | pending
        · exact Or.inl (List.mem_cons_of_mem h old)
        · rcases List.mem_cons.mp pending with current | remaining
          · exact Or.inl (List.mem_cons.mpr (Or.inl current))
          · exact Or.inr remaining
      have nextSuccess : collapseStages I rest next = some finalState := by
        simpa only [collapseStages, executed] using success
      have result := ih (h :: processed) next sorted.2 nextSeparated nextCovered nextStructure nextEntry nextSuccess
      simpa [List.reverse_cons, List.append_assoc] using result

theorem collapse_entry_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state) :
    EntryInvariant I (reversePreorder I).reverse state := by
  have separated : ∀ h, h ∈ reversePreorder I → ∀ p, p ∈ ([] : List V) →
      I.jungle.pre (some h) < I.jungle.pre (some p) := by
    intro h _ p absent
    exact False.elim (List.not_mem_nil absent)
  have covered : ∀ v, v ∈ ([] : List V) ∨ v ∈ reversePreorder I :=
    fun v => Or.inr ((reversePreorder_registered I v).mpr (registered v))
  have result := collapseStages_entry_invariant I registered (reversePreorder I) [] initialState state
    (reversePreorder_strict I unique) separated covered (initial_stage_invariant I.jungle)
    (initial_entry_invariant I) success
  simpa using result

end LNF.Reducible