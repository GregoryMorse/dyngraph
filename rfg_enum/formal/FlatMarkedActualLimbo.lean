module
public import FlatMarkedLimboTargetWitness

@[expose] public section

/-! Actual one-shell limbo walls and extraction into the already counted
independent Y population. Limbo sinks shoot the CURRENT portal. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

def FlatMarkedLimboRegion (E : V → V → Prop) (h x v : V) : Prop :=
  ¬ DominatorCone E h x v ∧ ¬ DeletedSCC E x h v

theorem flat_marked_limbo_escape_current_portal {E : V → V → Prop} {h x a b : V}
    (member : FlatMarkedLimboRegion E h x a) (outside : ¬ FlatMarkedLimboRegion E h x b)
    (edge : E a b) : b = x := by
  classical
  by_cases cone : DominatorCone E h x b
  · exact cone_common_entry a b member.1 cone edge
  · have core : DeletedSCC E x h b := Classical.byContradiction (fun absent => outside ⟨cone, absent⟩)
    exact False.elim (member.1 (root_scc_entry_sender_in_cone member.2 core edge))

theorem flat_marked_limbo_sink_shoots_current_portal {E : V → V → Prop} {h x a : V}
    (strong : Strong E) (different : x ≠ h) (member : FlatMarkedLimboRegion E h x a)
    (sink : Sink (inside E (FlatMarkedLimboRegion E h x)) a) : E a x := by
  classical
  apply Classical.byContradiction
  intro absent
  have noEdge : ∀ b, ¬ E a b := by
    intro b edge
    by_cases inside : FlatMarkedLimboRegion E h x b
    · exact sink b ⟨member, inside, edge⟩
    · exact absent ((flat_marked_limbo_escape_current_portal member inside edge) ▸ edge)
  have confined : ∀ b, Reach E a b → b = a := by
    intro b path
    induction path with
    | refl => rfl
    | @tail p q _ edge ih => exact False.elim (noEdge q (ih ▸ edge))
  have same : h = a := confined h (strong a h)
  exact member.2 (same ▸ (show DeletedSCC E x h h from ⟨Ne.symm different, sameSCC_refl _ h⟩))

theorem flat_marked_limbo_source_hit_by_core {E : V → V → Prop} {h x a : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h)
    (member : FlatMarkedLimboRegion E h x a)
    (source : Source (inside E (FlatMarkedLimboRegion E h x)) a) :
    ∃ b, DeletedSCC E x h b ∧ E b a := by
  have ne : a ≠ h := fun same => member.2 (same.symm ▸
    (show DeletedSCC E x h h from ⟨Ne.symm different, sameSCC_refl _ h⟩))
  have path := strong h a
  cases path with
  | refl => exact False.elim (ne rfl)
  | @tail b a previous edge =>
    classical
    by_cases core : DeletedSCC E x h b
    · exact ⟨b, core, edge⟩
    · by_cases cone : DominatorCone E h x b
      · exact False.elim (member.2 (flat_escape_target_scc strong flat different cone member.1 edge))
      · exact False.elim (source b ⟨⟨cone, core⟩, member, edge⟩)

noncomputable def flatMarkedActualLimboData {E : V → V → Prop} {h x : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h) :
    FlatMarkedLimboData {v // FlatMarkedLimboRegion E h x v} {v // DeletedSCC E x h v} := by
  let region := FlatMarkedLimboRegion E h x
  let relation := inducedRelation E region
  have noRoot : ∀ v : {v // region v}, v.val ≠ h := fun v same => v.property.2 (same.symm ▸
    (show DeletedSCC E x h h from ⟨Ne.symm different, sameSCC_refl _ h⟩))
  have acyclic : Acyclic relation := by
    intro a b edge back
    exact flat a.val b.val ⟨noRoot a, noRoot b, edge⟩
      (reach_map Subtype.val (fun a b edge => ⟨noRoot a, noRoot b, edge⟩) back)
  refine ⟨⟨relation, acyclic⟩, ⟨(fun a => E a.val x), ?_⟩,
    ⟨(fun b a => E b.val a.val), ?_⟩⟩
  · intro a sink
    have originalSink : Sink (inside E region) a.val := by
      intro b edge
      exact sink ⟨b, edge.2.1⟩ edge.2.2
    exact flat_marked_limbo_sink_shoots_current_portal strong different a.property originalSink
  · intro a source
    have originalSource : Source (inside E region) a.val := by
      intro b edge
      exact source ⟨b, edge.1⟩ edge.2.2
    obtain ⟨b, member, edge⟩ := flat_marked_limbo_source_hit_by_core strong flat different a.property originalSource
    exact ⟨⟨b, member⟩, edge⟩

/-- Extraction retains every physical limbo and pool cell, not merely its
source/sink population or a count-equivalent representative. -/
theorem flat_marked_actual_limbo_cells {E : V → V → Prop} {h x : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h)
    (a b : {v // FlatMarkedLimboRegion E h x v}) (p : {v // DeletedSCC E x h v}) :
    (flatMarkedActualLimboData strong flat different).fst.val a b = E a.val b.val ∧
    (flatMarkedActualLimboData strong flat different).snd.fst.val a = E a.val x ∧
    (flatMarkedActualLimboData strong flat different).snd.snd.val p a = E p.val a.val :=
  ⟨rfl, rfl, rfl⟩

end ReducibleFlow.Formal

