module
public import FlatMarkedPhysicalFrameAssembly
public import FlatMarkedShellReturnSave
public import FlatMarkedShellExtraction

@[expose] public section

/-! Return-location exclusions needed for the complete Is carrier partition.
Only-entry returns cannot lie in limbo. A cone return forces the next focus to
be the physical entry. Deleting a non-entry next focus traps the entire cone,
so such a portal cannot be a saved return. -/
namespace ReducibleFlow.Formal
universe u
variable {C L P : Type u}

theorem flat_marked_shell_only_entry_return_location
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus)
    (r : Sum C (Sum L P))
    (only : ∀ b, flatMarkedShellRelation data r b → b = .inr (.inr entry)) :
    (∃ p, r = .inr (.inr p)) ∨
      (focus = entry ∧ ∃ c, r = .inl c ∧ Sink data.cone.fst.val.val c) := by
  classical
  rcases r with c | (l | p)
  · have sink : Sink data.cone.fst.val.val c := by
      intro b edge
      have impossible := only (.inl b) edge
      cases impossible
    have covered := data.cone.snd.property c sink
    have same := only (.inr (.inr focus)) ⟨rfl,covered⟩
    exact Or.inr ⟨Sum.inr.inj (Sum.inr.inj same),c,rfl,sink⟩
  · by_cases sink : Sink data.limbo.fst.val l
    · have covered := data.limbo.snd.fst.property l sink
      have impossible := only (.inl portal) ⟨rfl,covered⟩
      cases impossible
    · have edge : ∃ b, data.limbo.fst.val l b := by
        apply Classical.byContradiction
        intro absent
        exact sink (fun b edge => absent ⟨b,edge⟩)
      obtain ⟨b,edge⟩ := edge
      have impossible := only (.inr (.inl b)) edge
      cases impossible
  · exact Or.inl ⟨p,rfl⟩

theorem flat_marked_shell_deleted_next_focus_cone_trapped
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus)
    (c : C) (v : Sum C (Sum L P))
    (path : Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr focus))) (.inl c) v) :
    ∃ b, v = .inl b := by
  induction path with
  | refl => exact ⟨c,rfl⟩
  | @tail a b path edge ih =>
    obtain ⟨a,rfl⟩ := ih
    rcases b with b | (l | p)
    · exact ⟨b,rfl⟩
    · exact False.elim edge.2.2
    · exact False.elim (edge.2.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) edge.2.2.1))

theorem flat_marked_shell_nonentry_next_focus_deletion_not_Strong
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus)
    (different : entry ≠ focus) :
    ¬ Strong (inducedRelation (flatMarkedShellRelation data) (fun v => v ≠ .inr (.inr focus))) := by
  intro strong
  let a : {v : Sum C (Sum L P) // v ≠ .inr (.inr focus)} := ⟨.inl portal,by intro same; cases same⟩
  let b : {v : Sum C (Sum L P) // v ≠ .inr (.inr focus)} :=
    ⟨.inr (.inr entry),fun same => different (Sum.inr.inj (Sum.inr.inj same))⟩
  have path := reach_map (fun v : {v : Sum C (Sum L P) // v ≠ .inr (.inr focus)} => v.val)
    (fun v w edge => (show deleteVertex (flatMarkedShellRelation data) (.inr (.inr focus)) v.val w.val from
      ⟨v.property,w.property,edge⟩)) (strong a b)
  obtain ⟨c,same⟩ := flat_marked_shell_deleted_next_focus_cone_trapped data portal (.inr (.inr entry)) path
  cases same

theorem flat_marked_physical_frame_only_entry_return_location
    {V : Type u} {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) (r : V) (notPortal : r ≠ x)
    (only : ∀ b, flatMarkedPhysicalFrameRelation data r b → b = h) :
    (allocation.tag r = none ∨ ∃ n, allocation.tag r = some (n+3)) ∨
      (focus.val = h ∧ allocation.tag r = some 1) := by
  let iso := flatMarkedPhysicalFrameGraphIso data
  have localOnly : ∀ b, flatMarkedShellRelation data (iso.backward r) b →
      b = .inr (.inr (flatMarkedFrameEntry allocation)) := by
    intro b edge
    have mapped := (iso.edge_iff (iso.backward r) b).mp edge
    rw [iso.right_inverse] at mapped
    exact iso_injective iso (only (iso.forward b) mapped)
  rcases flat_marked_shell_only_entry_return_location data (iso.backward r) localOnly with
      ⟨p,same⟩ | ⟨entrySame,c,same,sink⟩
  · have physical : r = p.val := by
      have mapped := congrArg iso.forward same
      rw [iso.right_inverse] at mapped
      exact mapped
    exact Or.inl (physical.symm ▸ p.property)
  · have physical : r = c.val := by
      have mapped := congrArg iso.forward same
      rw [iso.right_inverse] at mapped
      exact mapped
    have cone : allocation.tag r = some 0 ∨ allocation.tag r = some 1 := physical.symm ▸ c.property
    have nonzero : allocation.tag r ≠ some 0 := fun tagged => notPortal ((firstPortal r).mp tagged)
    exact Or.inr ⟨congrArg Subtype.val entrySame,cone.resolve_left nonzero⟩

theorem flat_marked_physical_frame_nonentry_next_focus_deletion_not_Strong
    {V : Type u} {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) (different : h ≠ focus.val) :
    ¬ Strong (inducedRelation (flatMarkedPhysicalFrameRelation data) (fun v => v ≠ focus.val)) := by
  intro strong
  let iso := flatMarkedPhysicalFrameGraphIso data
  let portal : {v : V // v ≠ focus.val} := ⟨x,by
    intro same
    have tagged := (firstPortal x).mpr rfl
    rw [same] at tagged
    rcases focus.property with empty | ⟨n,later⟩
    · rw [empty] at tagged; cases tagged
    · rw [later] at tagged
      have impossible := Option.some.inj tagged
      omega⟩
  let entry : {v : V // v ≠ focus.val} := ⟨h,different⟩
  have path := reach_map (fun v : {v : V // v ≠ focus.val} => iso.backward v.val)
    (fun a b edge => (show deleteVertex (flatMarkedShellRelation data) (.inr (.inr focus))
        (iso.backward a.val) (iso.backward b.val) from ⟨?_,?_,(iso.symm.edge_iff a.val b.val).mp edge⟩))
    (strong portal entry)
  · have portalBack : iso.backward x = .inl (flatMarkedFramePortal allocation firstPortal) := iso.left_inverse (.inl (flatMarkedFramePortal allocation firstPortal))
    have entryBack : iso.backward h = .inr (.inr (flatMarkedFrameEntry allocation)) := iso.left_inverse (.inr (.inr (flatMarkedFrameEntry allocation)))
    change Reach _ (iso.backward x) (iso.backward h) at path
    rw [portalBack,entryBack] at path
    obtain ⟨c,same⟩ := flat_marked_shell_deleted_next_focus_cone_trapped data
      (flatMarkedFramePortal allocation firstPortal) _ path
    cases same
  · intro same
    have mapped := congrArg iso.forward same
    rw [iso.right_inverse] at mapped
    exact a.property mapped
  · intro same
    have mapped := congrArg iso.forward same
    rw [iso.right_inverse] at mapped
    exact b.property mapped

theorem flat_marked_actual_graph_only_entry_return_location
    {V : Type u} (vertices : FiniteListing V) {E : V → V → Prop} {h x e r : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (loopless : Loopless E)
    (focus : ConeFocus E h x e) (valid : T1T2Collapse E e)
    (only : ∀ b, E r b → b = h) :
    DeletedSCC E x h r ∨ (e = h ∧ DominatorCone E h x r) := by
  let data := flatMarkedActualShellData vertices strong flat loopless focus valid
  let iso := flatMarkedActualShellGraphIso vertices strong flat loopless focus valid
  have localOnly : ∀ b, flatMarkedShellRelation data (iso.backward r) b →
      b = .inr (.inr (⟨h,Ne.symm focus.1,sameSCC_refl _ h⟩ : {v // DeletedSCC E x h v})) := by
    intro b edge
    have mapped := (iso.edge_iff (iso.backward r) b).mp edge
    rw [iso.right_inverse] at mapped
    exact iso_injective iso (only (iso.forward b) mapped)
  rcases flat_marked_shell_only_entry_return_location data (iso.backward r) localOnly with
      ⟨p,same⟩ | ⟨entrySame,c,same,sink⟩
  · have physical : r = p.val := by
      have mapped := congrArg iso.forward same
      rw [iso.right_inverse] at mapped
      exact mapped
    exact Or.inl (physical.symm ▸ p.property)
  · have physical : r = c.val := by
      have mapped := congrArg iso.forward same
      rw [iso.right_inverse] at mapped
      exact mapped
    exact Or.inr ⟨congrArg Subtype.val entrySame,physical.symm ▸ c.property⟩

theorem flat_marked_actual_graph_nonentry_next_portal_deletion_not_Strong
    {V : Type u} (vertices : FiniteListing V) {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (loopless : Loopless E)
    (focus : ConeFocus E h x e) (valid : T1T2Collapse E e) (different : h ≠ e) :
    ¬ Strong (inducedRelation E (fun v => v ≠ e)) := by
  intro saved
  let data := flatMarkedActualShellData vertices strong flat loopless focus valid
  let iso := flatMarkedActualShellGraphIso vertices strong flat loopless focus valid
  let xPoint : {v : V // v ≠ e} := ⟨x,Ne.symm (cone_focus_root_scc strong flat focus).1⟩
  let hPoint : {v : V // v ≠ e} := ⟨h,different⟩
  let next : {v // DeletedSCC E x h v} := ⟨e,cone_focus_root_scc strong flat focus⟩
  have path := reach_map (fun v : {v : V // v ≠ e} => iso.backward v.val)
    (fun a b edge => (show deleteVertex (flatMarkedShellRelation data) (.inr (.inr next))
        (iso.backward a.val) (iso.backward b.val) from ⟨?_,?_,(iso.symm.edge_iff a.val b.val).mp edge⟩))
    (saved xPoint hPoint)
  · have xBack : iso.backward x = .inl (⟨x,dominator_cone_self E h x⟩ : {v // DominatorCone E h x v}) :=
      iso.left_inverse (.inl (⟨x,dominator_cone_self E h x⟩ : {v // DominatorCone E h x v}))
    have hBack : iso.backward h = .inr (.inr (⟨h,Ne.symm focus.1,sameSCC_refl _ h⟩ : {v // DeletedSCC E x h v})) :=
      iso.left_inverse (.inr (.inr (⟨h,Ne.symm focus.1,sameSCC_refl _ h⟩ : {v // DeletedSCC E x h v})))
    change Reach _ (iso.backward x) (iso.backward h) at path
    rw [xBack,hBack] at path
    obtain ⟨c,same⟩ := flat_marked_shell_deleted_next_focus_cone_trapped data
      (⟨x,dominator_cone_self E h x⟩ : {v // DominatorCone E h x v}) _ path
    cases same
  · intro same
    have mapped := congrArg iso.forward same
    rw [iso.right_inverse] at mapped
    exact a.property mapped
  · intro same
    have mapped := congrArg iso.forward same
    rw [iso.right_inverse] at mapped
    exact b.property mapped

end ReducibleFlow.Formal

