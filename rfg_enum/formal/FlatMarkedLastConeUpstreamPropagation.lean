module
public import FlatMarkedLastConeAllCoreProduct

@[expose] public section

/-! Reach-derived return invariants propagate through actual upstream shells.
Their permitted pools cannot save any descendant cone only-return obstruction. -/
namespace ReducibleFlow.Formal
universe u
variable {C L P : Type u}

structure FlatMarkedReachableConeReturn {V : Type u} (E : V → V → Prop) (entry mark r : V) : Prop where
  entryDifferent : entry ≠ r
  markDifferent : mark ≠ r
  onlyEntry : ∀ b, E r b → b = entry
  markReach : Reach (deleteVertex E entry) mark r
  onlyReach : ∀ a, OnlyOutputNeighbor (deleteVertex E entry) r a → Reach (deleteVertex E entry) mark a

theorem flat_marked_last_cone_actual_reachable_return_invariant
    (cones : FiniteListing C) {portal r : C} {entry : P}
    (data : FlatMarkedShellData C L P portal entry entry) (different : portal ≠ r)
    (sink : Sink data.cone.fst.val.val r) :
    FlatMarkedReachableConeReturn (flatMarkedShellRelation data) (.inr (.inr entry)) (.inl portal) (.inl r) := by
  refine ⟨(by intro same; cases same), (fun same => different (Sum.inl.inj same)),
    flat_marked_last_cone_return_only_entry data sink,
    flat_marked_shell_portal_reaches_cone cones data r, ?_⟩
  intro a only
  rcases a with c | (l | p)
  · exact flat_marked_shell_portal_reaches_cone cones data c
  · exact False.elim (different only.1.2.2.1.symm)
  · exact False.elim (different only.1.2.2.1.symm)

public theorem reachablePoolNoEscape {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) (p : P) (different : p ≠ entry)
    (reached : Reach (deleteVertex data.core.val entry) focus p) :
    ¬ data.portalHits p ∧ ∀ l, ¬ data.limbo.snd.snd.val p l := by
  constructor
  · intro hit
    exact (data.portalSupported p hit).elim different (fun absent => absent reached)
  · intro l hit
    exact (data.limboSupported p l hit).elim different (fun absent => absent reached)

theorem flat_marked_actual_upstream_shell_reachable_return_invariant
    (cones : FiniteListing C) {portal : C} {entry focus r : P}
    (data : FlatMarkedShellData C L P portal entry focus)
    (invariant : FlatMarkedReachableConeReturn data.core.val entry focus r) :
    FlatMarkedReachableConeReturn (flatMarkedShellRelation data) (.inr (.inr entry)) (.inl portal) (.inr (.inr r)) := by
  have noEscape := reachablePoolNoEscape data r (Ne.symm invariant.entryDifferent) invariant.markReach
  refine ⟨(fun same => invariant.entryDifferent (Sum.inr.inj (Sum.inr.inj same))),
    (by intro same; cases same),flat_marked_shell_return_only_entry data invariant.onlyEntry noEscape.1 noEscape.2,
    (flat_marked_shell_portal_core_reach_iff cones data r (Ne.symm invariant.entryDifferent)).mpr invariant.markReach,?_⟩
  intro a only
  obtain ⟨p,same,childOnly,_,_⟩ := (flat_marked_shell_old_onlyR_iff data invariant.markDifferent a).mp only
  rw [same]
  exact (flat_marked_shell_portal_core_reach_iff cones data p childOnly.1.1).mpr (invariant.onlyReach p childOnly)

theorem flat_marked_actual_upstream_shell_return_remaining_Strong_iff
    (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal : C} {entry focus r : P} (data : FlatMarkedShellData C L P portal entry focus)
    (invariant : FlatMarkedReachableConeReturn data.core.val entry focus r) :
    Strong (inducedRelation (flatMarkedShellRelation data) (fun v => v ≠ .inr (.inr r))) ↔
      Strong (inducedRelation data.core.val (fun v => v ≠ r)) := by
  have noEscape := reachablePoolNoEscape data r (Ne.symm invariant.entryDifferent) invariant.markReach
  rw [flat_marked_shell_return_remaining_strong_iff cones limbos cores data invariant.entryDifferent invariant.markDifferent
      invariant.onlyEntry noEscape.1 noEscape.2,
    flat_marked_arbitrary_physical_return_remaining_strong_iff cores data.core invariant.entryDifferent invariant.onlyEntry]
  constructor
  · intro saved p only
    have excluded := reachablePoolNoEscape data p only.1.1 (invariant.onlyReach p only)
    rcases saved p only with entryShot | portalShot | ⟨l,limboShot⟩
    · exact entryShot
    · exact False.elim (excluded.1 portalShot)
    · exact False.elim (excluded.2 l limboShot)
  · intro saved p only
    exact Or.inl (saved p only)

theorem flat_marked_actual_upstream_shell_return_FULL_indegree
    (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal : C} {entry focus r : P} (data : FlatMarkedShellData C L P portal entry focus)
    (different : focus ≠ r) :
    graphInDegree (sumListing cones (sumListing limbos cores)) (flatMarkedShellRelation data) (.inr (.inr r)) =
      graphInDegree cores data.core.val r := by
  have flags : (fun a => flatMarkedShellRelation data a (.inr (.inr r))) =
      Sum.elim (fun _ : C => False) (Sum.elim (fun _ : L => False) (fun p => data.core.val p r)) := by
    funext a
    apply propext
    rcases a with c | (l | p)
    · change (r = focus ∧ data.cone.snd.val c) ↔ False
      exact ⟨fun edge => different edge.1.symm,False.elim⟩
    · exact Iff.rfl
    · exact Iff.rfl
  unfold graphInDegree
  rw [flags,selection_size_marked_sum,selection_size_marked_sum]
  have coneZero : selectionSize cones.elements (fun _ : C => False) = 0 :=
    (selection_size_zero_iff_absent cones _).mpr (fun _ impossible => impossible)
  have limboZero : selectionSize limbos.elements (fun _ : L => False) = 0 :=
    (selection_size_zero_iff_absent limbos _).mpr (fun _ impossible => impossible)
  rw [coneZero,limboZero,Nat.zero_add,Nat.zero_add]

end ReducibleFlow.Formal

