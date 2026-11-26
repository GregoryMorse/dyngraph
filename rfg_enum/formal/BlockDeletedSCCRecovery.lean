module
public import MarkedCleanContractions
public import SCCQuotient

@[expose] public section

/-! Recover the actual root-deleted SCC classes after contraction of a
strong region outside the deleted header.  The deleted header remains an
isolated vertex of the ambient relation and is excluded by DeletedSCC. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem block_deleted_reach_iff {E : V → V → Prop} {S : V → Prop} {h a b : V}
    (strong : ∀ x y, S x → S y → Reach (inside E S) x y) (outside : ¬ S h) :
    Reach (deleteVertex E h) a b ↔
      Reach (deleteVertex (blockRelation E S) (blockVertex S h))
        (blockVertex S a) (blockVertex S b) := by
  constructor
  · intro path
    simpa only [block_vertex_some S ⟨h, outside⟩] using
      block_deleted_outside_projection ⟨h, outside⟩ path
  · intro path
    by_cases different : a ≠ h
    · have distinct : blockVertex S a ≠ blockVertex S h := by
        intro same
        exact different (block_vertex_eq_some.mp
          (same.trans (block_vertex_some S ⟨h, outside⟩)))
      exact quotient_deleted_reach_lift (block_fibers_strong strong) distinct path
    · have same : a = h := Classical.not_not.mp different
      subst a
      have isolated : ∀ q,
          Reach (deleteVertex (blockRelation E S) (blockVertex S h))
            (blockVertex S h) q → q = blockVertex S h := by
        intro q reachable
        induction reachable with
        | refl => rfl
        | tail _ edge ih => exact False.elim (edge.1 ih)
      have eq : b = h := block_vertex_eq_some.mp
        ((isolated _ path).trans (block_vertex_some S ⟨h, outside⟩))
      subst b
      exact .refl

theorem block_deleted_same_scc_iff {E : V → V → Prop} {S : V → Prop} {h a b : V}
    (strong : ∀ x y, S x → S y → Reach (inside E S) x y) (outside : ¬ S h) :
    SameSCC (deleteVertex E h) a b ↔
      SameSCC (deleteVertex (blockRelation E S) (blockVertex S h))
        (blockVertex S a) (blockVertex S b) :=
  and_congr (block_deleted_reach_iff strong outside)
    (block_deleted_reach_iff strong outside)

/-- Every physical vertex is recovered in its full SCC class, including
vertices inside the contracted region.  The excluded header stays excluded. -/
theorem block_deleted_scc_iff {E : V → V → Prop} {S : V → Prop} {h t v : V}
    (strong : ∀ x y, S x → S y → Reach (inside E S) x y) (outside : ¬ S h) :
    DeletedSCC E h t v ↔
      DeletedSCC (blockRelation E S) (blockVertex S h) (blockVertex S t)
        (blockVertex S v) := by
  have distinct : v ≠ h ↔ blockVertex S v ≠ blockVertex S h := by
    constructor
    · intro ne same
      exact ne (block_vertex_eq_some.mp
        (same.trans (block_vertex_some S ⟨h, outside⟩)))
    · intro ne same
      exact ne (congrArg (blockVertex S) same)
  exact and_congr distinct (block_deleted_same_scc_iff strong outside)

/-- Literal inverse-image equality, rather than an inclusion or a chosen
finite prefix of the SCC-deletion tree. -/
theorem block_deleted_scc_full_class {E : V → V → Prop} {S : V → Prop} {h t : V}
    (strong : ∀ x y, S x → S y → Reach (inside E S) x y) (outside : ¬ S h) :
    DeletedSCC E h t = fun v =>
      DeletedSCC (blockRelation E S) (blockVertex S h) (blockVertex S t)
        (blockVertex S v) := by
  funext v
  exact propext (block_deleted_scc_iff strong outside)

theorem marked_clean_collapse_deleted_scc_iff (state : MarkedStrongState.{u})
    (block : MarkedCleanBlock state) (t v : state.carrier) :
    DeletedSCC state.relation state.header t v ↔
      DeletedSCC (block.collapse state).relation (block.collapse state).header
        (blockVertex block.region t) (blockVertex block.region v) :=
  block_deleted_scc_iff block.strong block.outsideHeader

/-- The entire quotient class is the image of the entire original class.
Surjectivity includes the contracted point, using an actual block vertex. -/
theorem block_deleted_scc_image_class {E : V → V → Prop} {S : V → Prop} {h t : V}
    (strong : ∀ x y, S x → S y → Reach (inside E S) x y) (outside : ¬ S h)
    (nonempty : ∃ v, S v) :
    imageSet (blockVertex S) (DeletedSCC E h t) =
      DeletedSCC (blockRelation E S) (blockVertex S h) (blockVertex S t) := by
  funext q
  apply propext
  constructor
  · rintro ⟨v, member, image⟩
    exact image ▸ (block_deleted_scc_iff strong outside).mp member
  · intro member
    obtain ⟨v, image⟩ := block_vertex_onto nonempty q
    exact ⟨v, (block_deleted_scc_iff strong outside).mpr (image ▸ member), image⟩

theorem block_deleted_scc_common_entry {E : V → V → Prop} {S : V → Prop}
    {h t b : V} (strong : ∀ x y, S x → S y → Reach (inside E S) x y)
    (outside : ¬ S h)
    (entry : ∀ x y, ¬ DeletedSCC E h t x → DeletedSCC E h t y → E x y → y = b) :
    ∀ q r, ¬ DeletedSCC (blockRelation E S) (blockVertex S h) (blockVertex S t) q →
      DeletedSCC (blockRelation E S) (blockVertex S h) (blockVertex S t) r →
      blockRelation E S q r → r = blockVertex S b := by
  intro q r absent member edge
  obtain ⟨_, x, y, fx, fy, original⟩ := edge
  have xOutside : ¬ DeletedSCC E h t x := fun hx =>
    absent (fx ▸ (block_deleted_scc_iff strong outside).mp hx)
  have yInside : DeletedSCC E h t y :=
    (block_deleted_scc_iff strong outside).mpr (fy ▸ member)
  exact fy.symm.trans (congrArg (blockVertex S) (entry x y xOutside yInside original))

/-- Each genuine top child retains its actual common-entry image.  Its
entry is derived from the original valid header, rather than assumed for
the quotient hierarchy. -/
theorem marked_clean_collapse_top_child_entry (state : MarkedStrongState.{u})
    (block : MarkedCleanBlock state) (t : state.carrier) (different : t ≠ state.header) :
    ∃ b : {v // DeletedSCC state.relation state.header t v},
      DeletedSCC (block.collapse state).relation (block.collapse state).header
        (blockVertex block.region t) (blockVertex block.region b.val) ∧
      (∀ q r, ¬ DeletedSCC (block.collapse state).relation (block.collapse state).header
        (blockVertex block.region t) q →
        DeletedSCC (block.collapse state).relation (block.collapse state).header
          (blockVertex block.region t) r →
        (block.collapse state).relation q r → r = blockVertex block.region b.val) := by
  obtain ⟨b, entry, _⟩ := top_block_peel state.vertices.elements state.vertices.complete
    state.strong state.headerValid different
  exact ⟨b, (marked_clean_collapse_deleted_scc_iff state block t b.val).mp b.property,
    block_deleted_scc_common_entry block.strong block.outsideHeader entry⟩

/-- A whole SCC is mark-free exactly when its recovered quotient SCC is
mark-free.  Both directions use the actual image of every physical mark. -/
theorem marked_clean_collapse_scc_clean_iff (state : MarkedStrongState.{u})
    (block : MarkedCleanBlock state) (t : state.carrier) :
    (∀ v, DeletedSCC state.relation state.header t v → ¬ state.marks v) ↔
      (∀ q, DeletedSCC (block.collapse state).relation (block.collapse state).header
        (blockVertex block.region t) q → ¬ (block.collapse state).marks q) := by
  constructor
  · intro clean q member ⟨v, marked, image⟩
    have original : DeletedSCC state.relation state.header t v :=
      (marked_clean_collapse_deleted_scc_iff state block t v).mpr (image ▸ member)
    exact clean v original marked
  · intro clean v member marked
    exact clean (blockVertex block.region v)
      ((marked_clean_collapse_deleted_scc_iff state block t v).mp member) ⟨v, marked, rfl⟩

end ReducibleFlow.Formal

