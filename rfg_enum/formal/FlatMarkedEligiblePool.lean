module
public import FlatMarkedActualCone

@[expose] public section

/-! The exact permitted one-shell pool: the entry h is allowed; other
pool vertices cannot be reached from the next focus in the h-deleted DAG.
This removes forbidden cells from the coarser full-core limbo extraction. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

def FlatMarkedEligibleShellPool (E : V → V → Prop) (h x e p : V) : Prop :=
  DeletedSCC E x h p ∧ (p = h ∨ ¬ Reach (deleteVertex E h) e p)

theorem flat_marked_limbo_reaches_current_portal (vertices : FiniteListing V)
    {E : V → V → Prop} {h x a : V} (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (different : x ≠ h)
    (member : FlatMarkedLimboRegion E h x a) : Reach (deleteVertex E h) a x := by
  let region := FlatMarkedLimboRegion E h x
  let data := flatMarkedActualLimboData strong flat different
  let point : {v // region v} := ⟨a, member⟩
  obtain ⟨sink, atSink, path⟩ := dag_reaches_sink (subtypeListing vertices region) data.fst.property point
  have noRoot : ∀ v : {v // region v}, v.val ≠ h := fun v same => v.property.2 (same.symm ▸
    (show DeletedSCC E x h h from ⟨Ne.symm different, sameSCC_refl _ h⟩))
  have prefixPath : Reach (deleteVertex E h) a sink.val :=
    reach_map Subtype.val (fun u v edge => ⟨noRoot u, noRoot v, edge⟩) path
  have shot : E sink.val x := data.snd.fst.property sink atSink
  exact .tail prefixPath ⟨noRoot sink, different, shot⟩

theorem flat_marked_pool_support_from_portal_path {E : V → V → Prop} {h x e p : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (core : DeletedSCC E x h p) (path : Reach (deleteVertex E h) p x) :
    FlatMarkedEligibleShellPool E h x e p := by
  classical
  refine ⟨core, ?_⟩
  by_cases root : p = h
  · exact Or.inl root
  · right
    intro reached
    by_cases terminal : e = h
    · have same : p = h := deleted_sink_reach_eq (fun q edge => edge.1 rfl) (terminal ▸ reached)
      exact root same
    · exact (flat_focus_strict_forward strong flat focus terminal).2 (reach_trans reached path)

theorem flat_marked_portal_hit_eligible {E : V → V → Prop} {h x e p : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (core : DeletedSCC E x h p) (edge : E p x) : FlatMarkedEligibleShellPool E h x e p := by
  classical
  by_cases root : p = h
  · exact ⟨core, Or.inl root⟩
  · exact flat_marked_pool_support_from_portal_path strong flat focus core
      (reach_edge ⟨root, focus.1, edge⟩)

theorem flat_marked_limbo_hit_eligible (vertices : FiniteListing V)
    {E : V → V → Prop} {h x e p a : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (core : DeletedSCC E x h p) (limbo : FlatMarkedLimboRegion E h x a) (edge : E p a) :
    FlatMarkedEligibleShellPool E h x e p := by
  classical
  by_cases root : p = h
  · exact ⟨core, Or.inl root⟩
  · have noRoot : a ≠ h := fun same => limbo.2 (same.symm ▸
      (show DeletedSCC E x h h from ⟨Ne.symm focus.1, sameSCC_refl _ h⟩))
    exact flat_marked_pool_support_from_portal_path strong flat focus core
      (reach_trans (reach_edge ⟨root, noRoot, edge⟩)
        (flat_marked_limbo_reaches_current_portal vertices strong flat focus.1 limbo))

/-- The actual Y pool is restricted to eligible physical labels; source
coverage is still derived, and every retained matrix cell is the original arc. -/
noncomputable def flatMarkedActualEligibleLimboData (vertices : FiniteListing V)
    {E : V → V → Prop} {h x e : V} (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e) :
    FlatMarkedLimboData {v // FlatMarkedLimboRegion E h x v} {v // FlatMarkedEligibleShellPool E h x e v} := by
  let old := flatMarkedActualLimboData strong flat focus.1
  refine ⟨old.fst, old.snd.fst, ⟨(fun p a => E p.val a.val), ?_⟩⟩
  intro a source
  have originalSource : Source (inside E (FlatMarkedLimboRegion E h x)) a.val := by
    intro b edge
    exact source ⟨b, edge.1⟩ edge.2.2
  obtain ⟨p, core, edge⟩ := flat_marked_limbo_source_hit_by_core strong flat focus.1 a.property originalSource
  exact ⟨⟨p, flat_marked_limbo_hit_eligible vertices strong flat focus core a.property edge⟩, edge⟩

theorem flat_marked_empty_limbo_eligible_portal_hit {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (empty : ∀ v, ¬ FlatMarkedLimboRegion E h x v) :
    ∃ p, FlatMarkedEligibleShellPool E h x e p ∧ E p x := by
  obtain ⟨p, core, edge⟩ := flat_marked_empty_limbo_portal_pool_hit strong flat focus.1 empty
  exact ⟨p, flat_marked_portal_hit_eligible strong flat focus core edge, edge⟩

/-- Removing ineligible core labels loses no physical edge: ALL their
portal-shot and pool-to-limbo cells are forced zero by original flatness. -/
theorem flat_marked_ineligible_core_cells_zero (vertices : FiniteListing V)
    {E : V → V → Prop} {h x e p : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (core : DeletedSCC E x h p) (ineligible : ¬ FlatMarkedEligibleShellPool E h x e p) :
    ¬ E p x ∧ ∀ a, FlatMarkedLimboRegion E h x a → ¬ E p a :=
  ⟨fun edge => ineligible (flat_marked_portal_hit_eligible strong flat focus core edge),
    fun _a limbo edge => ineligible (flat_marked_limbo_hit_eligible vertices strong flat focus core limbo edge)⟩

end ReducibleFlow.Formal

