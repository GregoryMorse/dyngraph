module
public import FlatMarkedActualLimbo

@[expose] public section

/-! Actual residual-cone DAG/unique-source/sink shots and current-portal
pool hits. This supplies the remaining one-shell factor extraction. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

abbrev FlatMarkedConeData (V : Type u) (portal : V) :=
  Sigma (fun dag : {dag : DAGraph V // ∀ a, Source dag.val a ↔ a = portal} =>
    CoverPredicate (Sink dag.val.val))

theorem flat_marked_cone_unique_source {E : V → V → Prop} {h x : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h)
    (a : {v // DominatorCone E h x v}) :
    Source (inducedRelation E (DominatorCone E h x)) a ↔
      a = ⟨x, dominator_cone_self E h x⟩ := by
  constructor
  · intro source
    have same : a.val = x := by
      classical
      by_cases same : a.val = x
      · exact same
      · have neRoot : a.val ≠ h := fun equal => dominator_cone_excludes_root different (equal ▸ a.property)
        have incoming : ∀ v, v ≠ h → ∃ b, E b v := by
          intro v different
          have path := strong h v
          cases path with
          | refl => exact False.elim (different rfl)
          | tail previous edge => exact ⟨_, edge⟩
        obtain ⟨b, edge⟩ := incoming a.val neRoot
        by_cases member : DominatorCone E h x b
        · exact False.elim (source ⟨b, member⟩ edge)
        · exact False.elim (same (cone_common_entry b a.val member a.property edge))
    exact Subtype.ext same
  · intro same b edge
    have target : a.val = x := congrArg Subtype.val same
    have original : E b.val a.val := edge
    exact flat_cone_no_shot_root strong flat different b.property (Eq.mp (congrArg (fun v => E b.val v) target) original)

theorem flat_marked_cone_sink_shoots_next_focus {E : V → V → Prop} {h x e a : V}
    (strong : Strong E) (focus : ConeFocus E h x e) (member : DominatorCone E h x a)
    (sink : Sink (inside E (DominatorCone E h x)) a) : E a e := by
  classical
  apply Classical.byContradiction
  intro absent
  have noEdge : ∀ b, ¬ E a b := by
    intro b edge
    by_cases inside : DominatorCone E h x b
    · exact sink b ⟨member, inside, edge⟩
    · exact absent ((focus.2.2.2 a b member inside edge) ▸ edge)
  have confined : ∀ b, Reach E a b → b = a := by
    intro b path
    induction path with
    | refl => rfl
    | @tail p q _ edge ih => exact False.elim (noEdge q (ih ▸ edge))
  have same := confined h (strong a h)
  exact dominator_cone_excludes_root focus.1 (same.symm ▸ member)

noncomputable def flatMarkedActualConeData {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e) :
    FlatMarkedConeData {v // DominatorCone E h x v} ⟨x, dominator_cone_self E h x⟩ := by
  let region := DominatorCone E h x
  let relation := inducedRelation E region
  have noRoot : ∀ a : {v // region v}, a.val ≠ h := fun a same =>
    dominator_cone_excludes_root focus.1 (same ▸ a.property)
  have acyclic : Acyclic relation := by
    intro a b edge back
    exact flat a.val b.val ⟨noRoot a, noRoot b, edge⟩
      (reach_map Subtype.val (fun a b edge => ⟨noRoot a, noRoot b, edge⟩) back)
  refine ⟨⟨⟨relation, acyclic⟩, flat_marked_cone_unique_source strong flat focus.1⟩,
    ⟨(fun a => E a.val e), ?_⟩⟩
  intro a sink
  have originalSink : Sink (inside E region) a.val := by
    intro b edge
    exact sink ⟨b, edge.2.1⟩ edge.2.2
  exact flat_marked_cone_sink_shoots_next_focus strong focus a.property originalSink

/-- Every incoming portal edge comes from the physical pool or limbo.
In particular an empty limbo forces a nonempty pool hit of the portal. -/
theorem flat_marked_portal_pool_or_limbo_hit {E : V → V → Prop} {h x : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h) :
    ∃ a, E a x ∧ (DeletedSCC E x h a ∨ FlatMarkedLimboRegion E h x a) := by
  have path := strong h x
  cases path with
  | refl => exact False.elim (different rfl)
  | @tail a x previous edge =>
    classical
    have outside : ¬ DominatorCone E h x a := fun member =>
      flat_cone_no_shot_root strong flat different member edge
    by_cases core : DeletedSCC E x h a
    · exact ⟨a, edge, Or.inl core⟩
    · exact ⟨a, edge, Or.inr ⟨outside, core⟩⟩

theorem flat_marked_empty_limbo_portal_pool_hit {E : V → V → Prop} {h x : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h)
    (empty : ∀ v, ¬ FlatMarkedLimboRegion E h x v) :
    ∃ a, DeletedSCC E x h a ∧ E a x := by
  obtain ⟨a, edge, core | limbo⟩ := flat_marked_portal_pool_or_limbo_hit strong flat different
  · exact ⟨a, core, edge⟩
  · exact False.elim (empty a limbo)

theorem flat_marked_actual_cone_cells {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (a b : {v // DominatorCone E h x v}) :
    (flatMarkedActualConeData strong flat focus).fst.val.val a b = E a.val b.val ∧
      (flatMarkedActualConeData strong flat focus).snd.val a = E a.val e := ⟨rfl, rfl⟩

end ReducibleFlow.Formal

