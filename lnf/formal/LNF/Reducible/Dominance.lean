module

public import LNF.Reducible.Entry
public import LNF.Reducible.Forest
import LNF.Dominance

public section

/-! Header dominance derived from proved group boundaries. The graph is fixed
throughout static collapse; no dominance premise is smuggled into its state
representation or its successful-stage structural invariant. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem real_root_ancestor (J : Jungle V) {h v : V} (root : J.parent v = none)
    (ancestor : J.Anc h v) : h = v := by
  cases ancestor with
  | refl => rfl
  | @tail w _ history edge =>
    have impossible : (none : Option V) = some w := root.symm.trans edge
    contradiction

@[expose] def collapseGraph (I : CollapseInputs V) : Option V → Option V → Prop :=
  augmented (fun w v => I.edge w v = true) I.jungle

def Owned (state : CollapseState V) (h : V) (node : Option V) : Prop :=
  ∃ v, node = some v ∧ state.owner v = h

def DominantLinks (I : CollapseInputs V) (state : CollapseState V) : Prop :=
  ∀ v h, state.headers v = some h → Dominates (collapseGraph I) none (some h) (some v)

variable [DecidableEq V]

theorem group_edge_entry (I : CollapseInputs V) (state : CollapseState V)
    (entries : ∀ w v, I.edge w v = true → state.owner w ≠ state.owner v → v = state.owner v)
    (subtree : ∀ v, I.jungle.Anc (state.owner v) v) (h : V)
    {a b : Option V} (edge : collapseGraph I a b) (target : Owned state h b) :
    b = some h ∨ Owned state h a := by
  obtain ⟨v, targetNode, owner⟩ := target
  subst b
  rcases edge with ⟨w, q, sourceNode, targetNode, real⟩ | ⟨virtual, q, targetNode, root⟩
  · have same : q = v := Option.some.inj targetNode.symm
    subst q
    by_cases sourceInside : state.owner w = h
    · exact Or.inr ⟨w, sourceNode, sourceInside⟩
    · have different : state.owner w ≠ state.owner v := fun same => sourceInside (same.trans owner)
      have entry := entries w v real different
      exact Or.inl (congrArg some (entry.trans owner))
  · have same : q = v := Option.some.inj targetNode.symm
    subst q
    have ancestor : I.jungle.Anc h v := owner ▸ subtree v
    have same := real_root_ancestor I.jungle root ancestor
    exact Or.inl (congrArg some same.symm)

theorem group_dominates_members (I : CollapseInputs V) (state : CollapseState V)
    (entries : ∀ w v, I.edge w v = true → state.owner w ≠ state.owner v → v = state.owner v)
    (subtree : ∀ v, I.jungle.Anc (state.owner v) v) (h v : V) (owner : state.owner v = h) :
    Dominates (collapseGraph I) none (some h) (some v) := by
  apply Or.inr
  apply Or.inr
  intro avoiding
  have staysOutside : ∀ {node}, Reach (deleteVertex (collapseGraph I) (some h)) none node →
      ¬ Owned state h node := by
    intro node walk
    induction walk with
    | refl =>
      rintro ⟨w, impossible, _⟩
      contradiction
    | @tail a b _ edge ih =>
      intro inside
      rcases group_edge_entry I state entries subtree h edge.2.2 inside with atHead | sourceInside
      · exact edge.2.1 atHead
      · exact ih sourceInside
  exact staysOutside avoiding ⟨v, rfl, owner⟩

omit [DecidableEq V] in
theorem initial_dominant_links (I : CollapseInputs V) : DominantLinks I initialState := by
  intro v h impossible
  contradiction

theorem captured_dominant_links (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state : CollapseState V) (h : V)
    (structureInv : StageInvariant I.jungle processed state)
    (entryInv : EntryInvariant I processed state) (oldLinks : DominantLinks I state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (completeBefore : ∀ v, I.jungle.pre (some h) < I.jungle.pre (some v) → v ∈ processed)
    {body : List V} (success : collectValidate (staticCollection I state h) = some body) :
    DominantLinks I (captureBody state h body) := by
  have nextStructure := captured_stage_invariant I registered processed state h structureInv previous success
  have nextEntry := captured_entry_invariant I registered processed state h structureInv entryInv previous
    completeBefore success
  intro v p link
  by_cases included : v ∈ body
  · have same := Option.some.inj ((capture_header_exact state h body v included).symm.trans link)
    subst p
    have representative := static_body_representatives I state h registered structureInv.partition success included
    have owner := capture_owner_hit state h body v (Or.inr (representative.symm ▸ included))
    exact group_dominates_members I _ nextEntry.entries nextStructure.subtree h v owner
  · exact oldLinks v p ((capture_headers_frame state h body v included).symm.trans link)

theorem collapseStep_dominant_links (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state next : CollapseState V) (h : V)
    (structureInv : StageInvariant I.jungle processed state)
    (entryInv : EntryInvariant I processed state) (oldLinks : DominantLinks I state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (completeBefore : ∀ v, I.jungle.pre (some h) < I.jungle.pre (some v) → v ∈ processed)
    (success : collapseStep I state h = some next) : DominantLinks I next := by
  by_cases seeded : I.vertices.any (staticSeeds I state h) = true
  · rw [collapseStep, if_pos seeded] at success
    cases collected : collectValidate (staticCollection I state h) with
    | none => simp [collected] at success
    | some body =>
      simp only [collected, Option.map_some, Option.some.injEq] at success
      rw [← success]
      exact captured_dominant_links I registered processed state h structureInv entryInv oldLinks previous
        completeBefore collected
  · rw [collapseStep, if_neg seeded] at success
    have same := Option.some.inj success
    rw [← same]
    exact oldLinks

theorem collapseStages_dominant_links (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (order processed : List V) (state finalState : CollapseState V)
    (ordered : order.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (separated : ∀ h, h ∈ order → ∀ p, p ∈ processed →
      I.jungle.pre (some h) < I.jungle.pre (some p))
    (covered : ∀ v, v ∈ processed ∨ v ∈ order)
    (structureInv : StageInvariant I.jungle processed state)
    (entryInv : EntryInvariant I processed state) (oldLinks : DominantLinks I state)
    (success : collapseStages I order state = some finalState) : DominantLinks I finalState := by
  induction order generalizing processed state with
  | nil =>
    have same : state = finalState := Option.some.inj success
    rw [← same]
    exact oldLinks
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
      have nextLinks := collapseStep_dominant_links I registered processed state next h structureInv entryInv oldLinks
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
      exact ih (h :: processed) next sorted.2 nextSeparated nextCovered nextStructure nextEntry nextLinks nextSuccess

theorem collapse_dominant_links (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state) :
    DominantLinks I state := by
  have separated : ∀ h, h ∈ reversePreorder I → ∀ p, p ∈ ([] : List V) →
      I.jungle.pre (some h) < I.jungle.pre (some p) := by
    intro h _ p absent
    exact False.elim (List.not_mem_nil absent)
  have covered : ∀ v, v ∈ ([] : List V) ∨ v ∈ reversePreorder I :=
    fun v => Or.inr ((reversePreorder_registered I v).mpr (registered v))
  exact collapseStages_dominant_links I registered (reversePreorder I) [] initialState state
    (reversePreorder_strict I unique) separated covered (initial_stage_invariant I.jungle)
    (initial_entry_invariant I) (initial_dominant_links I) success

/-- Every header of a successful collapse dominates every transitive member,
with real and virtual edges interpreted exactly in the augmented graph. -/
theorem collapse_header_dominance (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state)
    {h v : V} (member : TransitiveMembers state.headers h v) :
    Dominates (collapseGraph I) none (some h) (some v) := by
  have links := collapse_dominant_links I registered unique success
  induction member with
  | direct edge => exact links _ _ edge
  | inner _ edge ih => exact dominates_trans ih (links _ _ edge)

end LNF.Reducible