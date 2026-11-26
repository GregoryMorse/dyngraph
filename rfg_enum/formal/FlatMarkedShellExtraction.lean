module
public import FlatMarkedShellRegionRecovery

@[expose] public section

/-! Extraction of the entire independent shell from the actual physical peel. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

noncomputable def flatMarkedActualShellData (vertices : FiniteListing V)
    {E : V → V → Prop} {h x e : V} (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (loopless : Loopless E)
    (focus : ConeFocus E h x e) (valid : T1T2Collapse E e) :
    FlatMarkedShellData {v // DominatorCone E h x v} {v // FlatMarkedLimboRegion E h x v}
      {v // DeletedSCC E x h v} ⟨x, dominator_cone_self E h x⟩
      ⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩ ⟨e, cone_focus_root_scc strong flat focus⟩ := by
  have support : ∀ p : {v // DeletedSCC E x h v},
      FlatMarkedEligibleShellPool E h x e p.val →
      p = ⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩ ∨
      ¬ Reach (deleteVertex (flatMarkedFocusCore flat loopless focus.1).val
        ⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩) ⟨e, cone_focus_root_scc strong flat focus⟩ p := by
    intro p eligible
    rcases eligible.2 with same | absent
    · exact Or.inl (Subtype.ext same)
    · right
      intro path
      exact absent (reach_map Subtype.val (fun a b edge =>
        ⟨fun same => edge.1 (Subtype.ext same), fun same => edge.2.1 (Subtype.ext same), edge.2.2⟩) path)
  refine { cone := flatMarkedActualConeData strong flat focus
           limbo := flatMarkedActualLimboData strong flat focus.1
           core := flatMarkedFocusCore flat loopless focus.1
           nextValid := flat_marked_focus_core_next_valid vertices strong flat loopless focus valid
           portalHits := fun p => E p.val x
           portalSupported := ?_
           limboSupported := ?_
           portalCovered := ?_ }
  · intro p edge
    exact support p (flat_marked_portal_hit_eligible strong flat focus p.property edge)
  · intro p l edge
    exact support p (flat_marked_limbo_hit_eligible vertices strong flat focus p.property l.property edge)
  · intro empty
    obtain ⟨p, core, edge⟩ := flat_marked_empty_limbo_portal_pool_hit strong flat focus.1
      (fun v member => empty ⟨v, member⟩)
    exact ⟨⟨p, core⟩, edge⟩

def flatMarkedShellPhysicalVertex (E : V → V → Prop) (h x : V) :
    Sum {v // DominatorCone E h x v}
      (Sum {v // FlatMarkedLimboRegion E h x v} {v // DeletedSCC E x h v}) → V
  | .inl c => c.val
  | .inr (.inl l) => l.val
  | .inr (.inr p) => p.val

theorem flat_marked_actual_shell_all_cells (vertices : FiniteListing V)
    {E : V → V → Prop} {h x e : V} (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (loopless : Loopless E)
    (focus : ConeFocus E h x e) (valid : T1T2Collapse E e)
    (a b : Sum {v // DominatorCone E h x v}
      (Sum {v // FlatMarkedLimboRegion E h x v} {v // DeletedSCC E x h v})) :
    flatMarkedShellRelation (flatMarkedActualShellData vertices strong flat loopless focus valid) a b ↔
      E (flatMarkedShellPhysicalVertex E h x a) (flatMarkedShellPhysicalVertex E h x b) := by
  rcases a with a | (a | a) <;> rcases b with b | (b | b)
  · exact Iff.rfl
  · change False ↔ E a.val b.val
    constructor
    · exact False.elim
    · intro edge
      exact b.property.2 (flat_escape_target_scc strong flat focus.1 a.property b.property.1 edge)
  · change (b = ⟨e, cone_focus_root_scc strong flat focus⟩ ∧ E a.val e) ↔ E a.val b.val
    constructor
    · rintro ⟨rfl, edge⟩; exact edge
    · intro edge
      have same := focus.2.2.2 a.val b.val a.property (root_scc_outside_cone focus.1 b.property) edge
      exact ⟨Subtype.ext same, Eq.mp (congrArg (fun v => E a.val v) same) edge⟩
  · change (b = ⟨x, dominator_cone_self E h x⟩ ∧ E a.val x) ↔ E a.val b.val
    constructor
    · rintro ⟨rfl, edge⟩; exact edge
    · intro edge
      have same := cone_common_entry a.val b.val a.property.1 b.property edge
      exact ⟨Subtype.ext same, Eq.mp (congrArg (fun v => E a.val v) same) edge⟩
  · exact Iff.rfl
  · change False ↔ E a.val b.val
    constructor
    · exact False.elim
    · intro edge
      exact a.property.1 (root_scc_entry_sender_in_cone a.property.2 b.property edge)
  · change (b = ⟨x, dominator_cone_self E h x⟩ ∧ E a.val x) ↔ E a.val b.val
    constructor
    · rintro ⟨rfl, edge⟩; exact edge
    · intro edge
      have same := cone_common_entry a.val b.val (root_scc_outside_cone focus.1 a.property) b.property edge
      exact ⟨Subtype.ext same, Eq.mp (congrArg (fun v => E a.val v) same) edge⟩
  · exact Iff.rfl
  · exact Iff.rfl

noncomputable def flatMarkedShellPhysicalLabels (E : V → V → Prop) (h x : V) (different : x ≠ h) :
    LabelIso (Sum {v // DominatorCone E h x v}
      (Sum {v // FlatMarkedLimboRegion E h x v} {v // DeletedSCC E x h v})) V := by
  classical
  let backward : V → Sum {v // DominatorCone E h x v}
      (Sum {v // FlatMarkedLimboRegion E h x v} {v // DeletedSCC E x h v}) := fun v => if cone : DominatorCone E h x v then Sum.inl ⟨v, cone⟩
    else if core : DeletedSCC E x h v then Sum.inr (Sum.inr ⟨v, core⟩)
    else Sum.inr (Sum.inl ⟨v, cone, core⟩)
  refine { forward := flatMarkedShellPhysicalVertex E h x
           backward := backward
           left_inverse := ?_
           right_inverse := ?_ }
  · intro v
    rcases v with c | (l | p)
    · dsimp [flatMarkedShellPhysicalVertex, backward]
      rw [dite_eq_left c.property]
    · dsimp [flatMarkedShellPhysicalVertex, backward]
      rw [dite_eq_right l.property.1, dite_eq_right l.property.2]
    · dsimp [flatMarkedShellPhysicalVertex, backward]
      rw [dite_eq_right (root_scc_outside_cone different p.property), dite_eq_left p.property]
  · intro v
    dsimp [backward]
    split
    · rfl
    · split <;> rfl

noncomputable def flatMarkedActualShellGraphIso (vertices : FiniteListing V)
    {E : V → V → Prop} {h x e : V} (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (loopless : Loopless E)
    (focus : ConeFocus E h x e) (valid : T1T2Collapse E e) :
    GraphIso (flatMarkedShellRelation (flatMarkedActualShellData vertices strong flat loopless focus valid)) E where
  forward := (flatMarkedShellPhysicalLabels E h x focus.1).forward
  backward := (flatMarkedShellPhysicalLabels E h x focus.1).backward
  left_inverse := (flatMarkedShellPhysicalLabels E h x focus.1).left_inverse
  right_inverse := (flatMarkedShellPhysicalLabels E h x focus.1).right_inverse
  edge_iff := flat_marked_actual_shell_all_cells vertices strong flat loopless focus valid

theorem flat_marked_actual_shell_assembly_inverse (vertices : FiniteListing V)
    {E : V → V → Prop} {h x e : V} (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (loopless : Loopless E)
    (focus : ConeFocus E h x e) (valid : T1T2Collapse E e) :
    (fun a b => flatMarkedShellRelation (flatMarkedActualShellData vertices strong flat loopless focus valid)
      ((flatMarkedShellPhysicalLabels E h x focus.1).backward a)
      ((flatMarkedShellPhysicalLabels E h x focus.1).backward b)) = E := by
  let iso := flatMarkedActualShellGraphIso vertices strong flat loopless focus valid
  funext a b
  change flatMarkedShellRelation (flatMarkedActualShellData vertices strong flat loopless focus valid)
    (iso.backward a) (iso.backward b) = E a b
  apply propext
  have exactCells := iso.edge_iff (iso.backward a) (iso.backward b)
  simpa only [iso.right_inverse] using exactCells

end ReducibleFlow.Formal

