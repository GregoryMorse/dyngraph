module
public import Peel

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem root_successor_dominates {E : V → V → Prop} {r b d w : V}
    (successor : ∀ v, E r v → v = b) (different : w ≠ r)
    (dom : Dominates E b d w) : Dominates E r d w := by
  apply dominates_iff_paths.mpr
  intro xs path
  cases path with
  | nil => exact False.elim (different rfl)
  | @cons _ v _ ys edge tail _ =>
      have same := successor v edge
      subst v
      exact List.mem_cons.mpr (Or.inr (dominates_iff_paths.mp dom ys tail))

theorem hu_root_successor {E : V → V → Prop} {r b : V}
    (successor : ∀ v, E r v → v = b) (valid : HUreducible E b) : HUreducible E r := by
  classical
  apply cycle_headers_hu
  intro a xs cycle
  by_cases contains : r ∈ xs
  · exact ⟨r, contains, fun w _ => dominates_root E r w⟩
  · obtain ⟨d, member, dom⟩ := hu_has_cycle_headers valid a xs cycle
    refine ⟨d, member, ?_⟩
    intro w hw
    have different : w ≠ r := fun same => contains (same ▸ hw)
    exact root_successor_dominates successor different (dom w hw)

theorem return_flow_from_return {E : V → V → Prop} {S : V → Prop} {b : {q // S q}}
    (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d) :
    Flow (returnRelation E S b) none := by
  intro q
  cases q with
  | none => exact .refl
  | some w =>
      have pure : Reach (returnRelation E S b) (some b) (some w) :=
        reach_mono (fun _ _ edge => edge.2.2)
          (return_pure_reach (b := b) (a := b) (w := w)
            (blockStrong b.val w.val b.property w.property))
      exact reach_trans (reach_edge (show returnRelation E S b none (some b) from rfl)) pure

theorem everywhere_return {E : V → V → Prop} {S : V → Prop}
    {b : {q // S q}} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b.val)
    (strong : Strong E)
    (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d)
    (outsideRoot : ¬ S h)
    (escape : ∀ u v, S u → ¬ S v → E u v → ∀ xs, Path E v xs b.val → h ∈ xs ++ [b.val])
    (everywhere : ∀ root, T1T2Collapse E root) :
    ∀ root, T1T2Collapse (returnRelation E S b) root := by
  have allSome : ∀ x : {q // S q}, HUreducible (returnRelation E S b) (some x) :=
    fun x => peel_return_hu_necessity vertices complete entry strong blockStrong
      outsideRoot escape (collapse_hu (everywhere x.val))
  intro root
  cases root with
  | some x =>
      exact (finite_collapse_iff_hu (returnVertices S vertices)
        (return_vertices_complete S vertices complete)
        (return_flow (b := b) (x := x) strong blockStrong outsideRoot)).mpr (allSome x)
  | none =>
      have successor : ∀ q, returnRelation E S b none q → q = some b := by
        intro q edge
        cases q with
        | none => exact False.elim edge
        | some q => exact congrArg some edge
      exact (finite_collapse_iff_hu (returnVertices S vertices)
        (return_vertices_complete S vertices complete)
        (return_flow_from_return blockStrong)).mpr (hu_root_successor successor (allSome b))

theorem top_block_everywhere_return {E : V → V → Prop} {h t : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) (different : t ≠ h) :
    ∃ b : {q // DeletedSCC E h t q},
      ∀ root, T1T2Collapse (returnRelation E (DeletedSCC E h t) b) root := by
  obtain ⟨k, hk, _, entry, _⟩ := reducible_scc_header vertices complete (strong h)
    (everywhere h) different
  let b : {q // DeletedSCC E h t q} := ⟨k, hk⟩
  refine ⟨b, everywhere_return vertices complete entry strong
    (fun _ _ ha hb => deleted_scc_strong ha hb) (fun member => member.1 rfl) ?_ everywhere⟩
  intro u v hu hv edge xs path
  exact (top_block_escape entry hk hu hv edge path).2

end ReducibleFlow.Formal

