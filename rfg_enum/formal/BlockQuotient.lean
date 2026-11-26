module
public import ReturnAugmentation

@[expose] public section

/-! Contracting strong fibers preserves reducibility.  Internal arcs are
discarded in the quotient; this is the loopless block contraction used
in the manuscript. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

def quotientRelation (E : V → V → Prop) (f : V → Q) (a b : Q) : Prop :=
  a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ E x y

def StrongFibers (E : V → V → Prop) (f : V → Q) : Prop :=
  ∀ a b, f a = f b → Reach (inside E (fun w => f w = f a)) a b

theorem quotient_reach_projection {E : V → V → Prop} {f : V → Q}
    {a b : V} (path : Reach E a b) : Reach (quotientRelation E f) (f a) (f b) := by
  apply reach_map_skipping f ?_ path
  intro x y edge
  by_cases same : f x = f y
  · exact Or.inl same
  · exact Or.inr ⟨same, x, y, rfl, rfl, edge⟩

theorem fiber_reach_inside {E : V → V → Prop} {f : V → Q} {C : Q → Prop}
    (fibers : StrongFibers E f) {a b : V} (member : C (f a)) (same : f a = f b) :
    Reach (inside E (fun w => C (f w))) a b := by
  apply reach_mono ?_ (fibers a b same)
  intro x y edge
  exact ⟨Eq.mpr (congrArg C edge.1) member,
    Eq.mpr (congrArg C edge.2.1) member, edge.2.2⟩

theorem quotient_reach_lift_inside {E : V → V → Prop} {f : V → Q} {C : Q → Prop}
    (fibers : StrongFibers E f) {a b : V}
    (member : C (f a))
    (path : Reach (inside (quotientRelation E f) C) (f a) (f b)) :
    Reach (inside E (fun w => C (f w))) a b := by
  have lift : ∀ q, Reach (inside (quotientRelation E f) C) (f a) q →
      ∀ w, f w = q → Reach (inside E (fun w => C (f w))) a w := by
    intro q reachable
    induction reachable with
    | refl => exact fun w same => fiber_reach_inside fibers member same.symm
    | @tail p q _ edge ih =>
        intro w same
        obtain ⟨x, y, fx, fy, original⟩ := edge.2.2.2
        have first := ih x fx
        have crossed : Reach (inside E (fun v => C (f v))) a y :=
          .tail first ⟨Eq.mpr (congrArg C fx) edge.1,
            Eq.mpr (congrArg C fy) edge.2.1, original⟩
        have finish := fiber_reach_inside (C := C) fibers
          (Eq.mpr (congrArg C fy) edge.2.1) (fy.trans same.symm)
        exact reach_trans crossed finish
  exact lift (f b) path b rfl

theorem quotient_deleted_reach_lift {E : V → V → Prop} {f : V → Q}
    (fibers : StrongFibers E f) {root d w : V} (different : f root ≠ f d)
    (path : Reach (deleteVertex (quotientRelation E f) (f d)) (f root) (f w)) :
    Reach (deleteVertex E d) root w := by
  have restricted : Reach (inside E (fun v => f v ≠ f d)) root w :=
    quotient_reach_lift_inside (C := fun q => q ≠ f d) fibers different path
  apply reach_mono ?_ restricted
  intro a b edge
  exact ⟨fun eq => edge.1 (congrArg f eq),
    fun eq => edge.2.1 (congrArg f eq), edge.2.2⟩

theorem quotient_dominates {E : V → V → Prop} {f : V → Q}
    (fibers : StrongFibers E f) {root d w : V} (dom : Dominates E root d w) :
    Dominates (quotientRelation E f) (f root) (f d) (f w) := by
  by_cases rootEq : f d = f root
  · exact Or.inl rootEq
  by_cases targetEq : f d = f w
  · exact Or.inr (Or.inl targetEq)
  right
  right
  intro path
  have lifted := quotient_deleted_reach_lift fibers (Ne.symm rootEq) path
  rcases dom with same | same | impossible
  · exact rootEq (congrArg f same)
  · exact targetEq (congrArg f same)
  · exact impossible lifted

theorem cycle_vertices_strong {E : Q → Q → Prop} {a : Q} {xs : List Q}
    (cycle : SimpleCycle E a xs) :
    ∀ p q, p ∈ xs → q ∈ xs → Reach (inside E (fun w => w ∈ xs)) p q := by
  have aMem := walk_start_mem_of_nonempty cycle.walk cycle.nonempty
  have cover : ∀ w, w ∈ xs ++ [a] → w ∈ xs := by
    intro w member
    rcases (show w ∈ xs ∨ w = a by simpa using member) with member | same
    · exact member
    · exact same ▸ aMem
  have walk := walk_inside_of_vertices cycle.walk cover
  intro p q hp hq
  exact reach_trans (closed_walk_same_scc walk hp).2 (closed_walk_same_scc walk hq).1

/-- A cycle's full inverse image is strong whenever every fiber is strong.
This avoids assuming that a lifted quotient cycle is itself simple. -/
theorem quotient_cycle_preimage_strong {E : V → V → Prop} {f : V → Q}
    (fibers : StrongFibers E f) {a : Q} {xs : List Q}
    (cycle : SimpleCycle (quotientRelation E f) a xs) :
    ∀ p q, f p ∈ xs → f q ∈ xs →
      Reach (inside E (fun w => f w ∈ xs)) p q := by
  intro p q hp hq
  exact quotient_reach_lift_inside fibers hp (cycle_vertices_strong cycle _ _ hp hq)

theorem quotient_hu {E : V → V → Prop} {f : V → Q} {root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (onto : ∀ q, ∃ v, f v = q) (fibers : StrongFibers E f)
    (reducible : T1T2Collapse E root) : HUreducible (quotientRelation E f) (f root) := by
  apply cycle_headers_hu
  intro a xs cycle
  have aMem := walk_start_mem_of_nonempty cycle.walk cycle.nonempty
  obtain ⟨v, image⟩ := onto a
  have member : f v ∈ xs := image ▸ aMem
  obtain ⟨d, hd, _, dominates⟩ := reducible_strong_set_header vertices complete reducible
    ⟨v, member⟩ (quotient_cycle_preimage_strong fibers cycle)
  refine ⟨f d, hd, ?_⟩
  intro q hq
  obtain ⟨w, fw⟩ := onto q
  have hw : f w ∈ xs := fw ▸ hq
  simpa only [fw] using quotient_dominates fibers (dominates w hw)

/-- Literal T1/T2 preservation, not only its HU helper characterization. -/
theorem quotient_reducible {E : V → V → Prop} {f : V → Q} {root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (onto : ∀ q, ∃ v, f v = q) (fibers : StrongFibers E f)
    (flow : Flow E root) (reducible : T1T2Collapse E root) :
    T1T2Collapse (quotientRelation E f) (f root) := by
  have quotientComplete : ∀ q, q ∈ vertices.map f := by
    intro q
    obtain ⟨v, image⟩ := onto q
    exact List.mem_map.mpr ⟨v, complete v, image⟩
  have quotientFlow : Flow (quotientRelation E f) (f root) := by
    intro q
    obtain ⟨v, image⟩ := onto q
    simpa only [image] using quotient_reach_projection (f := f) (flow v)
  exact (finite_collapse_iff_hu (vertices.map f) quotientComplete quotientFlow).mpr
    (quotient_hu vertices complete onto fibers reducible)

noncomputable def blockVertex (S : V → Prop) (a : V) : Option {w // ¬ S w} := by
  classical
  exact if h : S a then none else some ⟨a, h⟩

def blockRelation (E : V → V → Prop) (S : V → Prop) :=
  quotientRelation E (blockVertex S)

theorem block_vertex_none {S : V → Prop} {a : V} : blockVertex S a = none ↔ S a := by
  classical
  by_cases member : S a <;> simp [blockVertex, member]

theorem block_vertex_some (S : V → Prop) (a : {w // ¬ S w}) :
    blockVertex S a.val = some a := by
  classical
  simp [blockVertex, a.property]

theorem block_vertex_eq_some {S : V → Prop} {a : V} {d : {w // ¬ S w}} :
    blockVertex S a = some d ↔ a = d.val := by
  classical
  by_cases member : S a
  · have different : a ≠ d.val := fun eq => d.property (eq ▸ member)
    simp [blockVertex, member, different]
  · simp only [blockVertex, dif_neg member, Option.some.injEq]
    exact ⟨congrArg Subtype.val, fun eq => Subtype.ext eq⟩

theorem block_vertex_onto {S : V → Prop} (nonempty : ∃ v, S v) :
    ∀ q, ∃ v, blockVertex S v = q := by
  intro q
  cases q with
  | none =>
      obtain ⟨v, member⟩ := nonempty
      exact ⟨v, block_vertex_none.mpr member⟩
  | some v => exact ⟨v.val, block_vertex_some S v⟩

theorem block_fibers_strong {E : V → V → Prop} {S : V → Prop}
    (strong : ∀ a b, S a → S b → Reach (inside E S) a b) :
    StrongFibers E (blockVertex S) := by
  classical
  intro a b same
  by_cases ha : S a
  · have hb : S b := block_vertex_none.mp (same.symm.trans (block_vertex_none.mpr ha))
    apply reach_mono ?_ (strong a b ha hb)
    intro x y edge
    exact ⟨(block_vertex_none.mpr edge.1).trans (block_vertex_none.mpr ha).symm,
      (block_vertex_none.mpr edge.2.1).trans (block_vertex_none.mpr ha).symm, edge.2.2⟩
  · have sameValue : b = a := block_vertex_eq_some.mp
      (same.symm.trans (block_vertex_some S ⟨a, ha⟩))
    subst b
    exact .refl

/-- Manuscript quotient lemma, proved in the stronger form permitting any
strong block, not only one from a selected hierarchy. -/
theorem strong_block_quotient_reducible {E : V → V → Prop} {S : V → Prop} {root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (nonempty : ∃ v, S v)
    (strong : ∀ a b, S a → S b → Reach (inside E S) a b)
    (flow : Flow E root) (reducible : T1T2Collapse E root) :
    T1T2Collapse (blockRelation E S) (blockVertex S root) :=
  quotient_reducible vertices complete (block_vertex_onto nonempty)
    (block_fibers_strong strong) flow reducible

theorem block_deleted_outside_projection {E : V → V → Prop} {S : V → Prop}
    (d : {w // ¬ S w}) {a b : V} (path : Reach (deleteVertex E d.val) a b) :
    Reach (deleteVertex (blockRelation E S) (some d)) (blockVertex S a) (blockVertex S b) := by
  apply reach_map_skipping (blockVertex S) ?_ path
  intro x y edge
  by_cases same : blockVertex S x = blockVertex S y
  · exact Or.inl same
  · exact Or.inr ⟨fun eq => edge.1 (block_vertex_eq_some.mp eq),
      fun eq => edge.2.1 (block_vertex_eq_some.mp eq), same, x, y, rfl, rfl, edge.2.2⟩

theorem block_outside_dominates_lift {E : V → V → Prop} {S : V → Prop}
    (d : {w // ¬ S w}) {root w : V}
    (dom : Dominates (blockRelation E S) (blockVertex S root) (some d) (blockVertex S w)) :
    Dominates E root d.val w := by
  rcases dom with same | same | noPath
  · exact Or.inl (block_vertex_eq_some.mp same.symm).symm
  · exact Or.inr (Or.inl (block_vertex_eq_some.mp same.symm).symm)
  · exact Or.inr (Or.inr (fun path => noPath (block_deleted_outside_projection d path)))

theorem block_deleted_header_projection {E : V → V → Prop} {S : V → Prop}
    {b root w : V}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b)
    (outsideRoot : ¬ S root) (path : Reach (deleteVertex E b) root w) :
    Reach (deleteVertex (blockRelation E S) none) (blockVertex S root) (blockVertex S w) := by
  classical
  induction path with
  | refl => exact .refl
  | @tail p q pre edge ih =>
      have hp := outside_stays_outside entry pre outsideRoot
      have hq : ¬ S q := by
        intro member
        exact edge.2.1 (entry p q hp member edge.2.2)
      by_cases same : blockVertex S p = blockVertex S q
      · simpa only [same] using ih
      · exact .tail ih ⟨fun eq => hp (block_vertex_none.mp eq),
          fun eq => hq (block_vertex_none.mp eq), same, p, q, rfl, rfl, edge.2.2⟩

theorem block_header_dominates_lift {E : V → V → Prop} {S : V → Prop}
    {b root w : V}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b)
    (outsideRoot : ¬ S root)
    (dom : Dominates (blockRelation E S) (blockVertex S root) none (blockVertex S w)) :
    Dominates E root b w := by
  classical
  by_cases member : S w
  · exact common_entry_dominates entry outsideRoot member
  rcases dom with same | same | noPath
  · exact False.elim (outsideRoot (block_vertex_none.mp same.symm))
  · exact False.elim (member (block_vertex_none.mp same.symm))
  · exact Or.inr (Or.inr (fun path =>
      noPath (block_deleted_header_projection entry outsideRoot path)))

/-- In an acyclic outer relation, a path whose endpoints have the same
label cannot leave that fiber and return. -/
theorem acyclic_outer_path_confined {F : V → V → Prop} {A : Q → Q → Prop}
    (f : V → Q) (acyclic : Acyclic A)
    (projection : ∀ a b, F a b → f a = f b ∨ A (f a) (f b))
    {a b : V} (path : Reach F a b) (same : f a = f b) :
    Reach (inside F (fun w => f w = f a)) a b := by
  induction path with
  | refl => exact .refl
  | @tail p q pre edge ih =>
      rcases projection p q edge with equal | crossed
      · have previous : f a = f p := same.trans equal.symm
        exact .tail (ih previous) ⟨previous.symm, same.symm, edge⟩
      · have imagePath : Reach A (f a) (f p) := reach_map_skipping f projection pre
        have returnPath : Reach A (f q) (f p) := same ▸ imagePath
        exact False.elim (acyclic _ _ crossed returnPath)

theorem acyclic_fiber_assembly {F : V → V → Prop} {A : Q → Q → Prop}
    (f : V → Q) (acyclic : Acyclic A)
    (projection : ∀ a b, F a b → f a = f b ∨ A (f a) (f b))
    (fiberAcyclic : ∀ a b, F a b → f a = f b →
      ¬ Reach (inside F (fun w => f w = f a)) b a) : Acyclic F := by
  intro a b edge path
  rcases projection a b edge with same | crossed
  · have confined := acyclic_outer_path_confined f acyclic projection path same.symm
    have relationEq : inside F (fun w => f w = f b) = inside F (fun w => f w = f a) := by
      funext x y
      simp only [same]
    exact fiberAcyclic a b edge same (relationEq ▸ confined)
  · exact acyclic _ _ crossed (reach_map_skipping f projection path)

/-- Substitute the internal HU acyclic part into an outer HU acyclic part. -/
def blockForward (E L : V → V → Prop) (S : V → Prop)
    (A : Option {w // ¬ S w} → Option {w // ¬ S w} → Prop) (a b : V) : Prop :=
  (S a ∧ S b ∧ L a b) ∨ (E a b ∧ A (blockVertex S a) (blockVertex S b))

theorem block_forward_acyclic {E L : V → V → Prop} {S : V → Prop}
    {A : Option {w // ¬ S w} → Option {w // ¬ S w} → Prop}
    (localAcyclic : Acyclic L) (outerAcyclic : Acyclic A)
    (outerSubset : ∀ a b, A a b → blockRelation E S a b) :
    Acyclic (blockForward E L S A) := by
  have projection : ∀ a b, blockForward E L S A a b →
      blockVertex S a = blockVertex S b ∨ A (blockVertex S a) (blockVertex S b) := by
    intro a b edge
    rcases edge with ⟨ha, hb, _⟩ | ⟨_, outer⟩
    · exact Or.inl ((block_vertex_none.mpr ha).trans (block_vertex_none.mpr hb).symm)
    · exact Or.inr outer
  apply acyclic_fiber_assembly (blockVertex S) outerAcyclic projection
  intro a b edge same path
  have localEdge : S a ∧ S b ∧ L a b := by
    rcases edge with localEdge | ⟨_, outer⟩
    · exact localEdge
    · exact False.elim ((outerSubset _ _ outer).1 same)
  have localPath : Reach L b a := by
    apply reach_mono ?_ path
    intro x y edge
    rcases edge.2.2 with ⟨_, _, localEdge⟩ | ⟨_, outer⟩
    · exact localEdge
    · have equal : blockVertex S x = blockVertex S y := edge.1.trans edge.2.1.symm
      exact False.elim ((outerSubset _ _ outer).1 equal)
  exact localAcyclic a b localEdge.2.2 localPath

/-- Uncontract a common-entry block by combining the two HU partitions.
No cycle enumeration or unproved graph substitution principle is used. -/
theorem common_entry_unquotient_hu {E : V → V → Prop} {S : V → Prop} {root b : V}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b)
    (outsideRoot : ¬ S root) (flow : Flow E root)
    (inner : HUreducible (inside E S) b)
    (outer : HUreducible (blockRelation E S) (blockVertex S root)) : HUreducible E root := by
  classical
  obtain ⟨L, localSubset, localAcyclic, localBack⟩ := inner
  obtain ⟨A, outerSubset, outerAcyclic, outerBack⟩ := outer
  let F := blockForward E L S A
  have subset : ∀ a d, F a d → E a d := by
    intro a d edge
    rcases edge with ⟨_, _, retained⟩ | ⟨original, _⟩
    · exact (localSubset a d retained).2.2
    · exact original
  refine ⟨F, subset, block_forward_acyclic localAcyclic outerAcyclic outerSubset, ?_⟩
  intro a d edge omitted
  by_cases ha : S a
  · by_cases hd : S d
    · have missing : ¬ L a d := fun retained => omitted (Or.inl ⟨ha, hd, retained⟩)
      have localDom := localBack a d ⟨ha, hd, edge⟩ missing
      exact (region_dominates_iff entry outsideRoot hd ha (flow b)).mpr localDom
    · have different : blockVertex S a ≠ blockVertex S d := by
        intro same
        exact hd (block_vertex_none.mp (same.symm.trans (block_vertex_none.mpr ha)))
      have missing : ¬ A (blockVertex S a) (blockVertex S d) :=
        fun retained => omitted (Or.inr ⟨edge, retained⟩)
      have outerDom := outerBack _ _ ⟨different, a, d, rfl, rfl, edge⟩ missing
      have encoded : Dominates (blockRelation E S) (blockVertex S root)
          (some (⟨d, hd⟩ : {w // ¬ S w})) (blockVertex S a) := by
        simpa only [block_vertex_some S ⟨d, hd⟩] using outerDom
      exact block_outside_dominates_lift ⟨d, hd⟩ encoded
  · by_cases hd : S d
    · have targetHeader := entry a d ha hd edge
      have different : blockVertex S a ≠ blockVertex S d := by
        intro same
        exact ha (block_vertex_none.mp (same.trans (block_vertex_none.mpr hd)))
      have missing : ¬ A (blockVertex S a) (blockVertex S d) :=
        fun retained => omitted (Or.inr ⟨edge, retained⟩)
      have outerDom := outerBack _ _ ⟨different, a, d, rfl, rfl, edge⟩ missing
      have encoded : Dominates (blockRelation E S) (blockVertex S root) none (blockVertex S a) := by
        simpa only [block_vertex_none.mpr hd] using outerDom
      simpa only [targetHeader] using block_header_dominates_lift entry outsideRoot encoded
    · by_cases same : a = d
      · subst d
        exact dominates_self E root a
      · have different : blockVertex S a ≠ blockVertex S d := by
          intro equal
          have source : blockVertex S a = some (⟨a, ha⟩ : {w // ¬ S w}) :=
            block_vertex_some S ⟨a, ha⟩
          exact same (block_vertex_eq_some.mp (equal.symm.trans source)).symm
        have missing : ¬ A (blockVertex S a) (blockVertex S d) :=
          fun retained => omitted (Or.inr ⟨edge, retained⟩)
        have outerDom := outerBack _ _ ⟨different, a, d, rfl, rfl, edge⟩ missing
        have encoded : Dominates (blockRelation E S) (blockVertex S root)
            (some (⟨d, hd⟩ : {w // ¬ S w})) (blockVertex S a) := by
          simpa only [block_vertex_some S ⟨d, hd⟩] using outerDom
        exact block_outside_dominates_lift ⟨d, hd⟩ encoded

theorem common_entry_unquotient_reducible {E : V → V → Prop} {S : V → Prop} {root b : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b)
    (outsideRoot : ¬ S root) (flow : Flow E root)
    (inner : HUreducible (inside E S) b)
    (outer : T1T2Collapse (blockRelation E S) (blockVertex S root)) : T1T2Collapse E root :=
  (finite_collapse_iff_hu vertices complete flow).mpr
    (common_entry_unquotient_hu entry outsideRoot flow inner (collapse_hu outer))

theorem descent_strong {E : V → V → Prop} {P S : V → Prop} {h b : V}
    (initial : ∀ a d, P a → P d → Reach (inside E P) a d)
    (descent : HierarchyDescent E P h S b) :
    ∀ a d, S a → S d → Reach (inside E S) a d := by
  cases descent with
  | self => exact initial
  | child _ _ _ _ _ => exact fun _ _ ha hd => child_region_strong ha hd

/-- Full manuscript unquotient equivalence for an actual hierarchy block.
Its standalone certificate is derived from the original reducibility,
not introduced as an additional assumption. -/
theorem hierarchy_block_quotient_iff {E : V → V → Prop} {S : V → Prop} {h b root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (original : T1T2Collapse E h)
    (descent : HierarchyDescent E (fun _ => True) h S b)
    (outsideRoot : ¬ S root) :
    T1T2Collapse E root ↔ T1T2Collapse (blockRelation E S) (blockVertex S root) := by
  have initial := (hierarchy_characterization vertices complete (strong h)).mp original
  have blockHierarchy := descent_hierarchy initial descent
  have headerIn := hierarchy_root_in blockHierarchy
  have entry := entry_from_child blockHierarchy
  have blockStrong := descent_strong
    (fun a d _ _ => by simpa only [inside_true_eq] using strong a d) descent
  constructor
  · intro reducible
    exact strong_block_quotient_reducible vertices complete ⟨b, headerIn⟩
      blockStrong (strong root) reducible
  · intro reducible
    exact common_entry_unquotient_reducible vertices complete entry outsideRoot (strong root)
      (hierarchy_hu blockHierarchy) reducible

end ReducibleFlow.Formal

