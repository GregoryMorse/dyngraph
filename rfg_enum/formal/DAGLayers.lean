module
public import DAGCoverage

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def listNatMaximum : List Nat → Nat
  | [] => 0
  | n :: ns => max n (listNatMaximum ns)

theorem list_nat_maximum_member {ns : List Nat} {n : Nat} (member : n ∈ ns) :
    n ≤ listNatMaximum ns := by
  induction ns with
  | nil => cases member
  | cons a ns ih =>
    rcases List.mem_cons.mp member with same | tail
    · subst n
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)

theorem list_nat_maximum_positive {ns : List Nat} (positive : 0 < listNatMaximum ns) :
    listNatMaximum ns ∈ ns := by
  induction ns with
  | nil => exact False.elim (Nat.lt_irrefl 0 positive)
  | cons a ns ih =>
    by_cases first : listNatMaximum ns ≤ a
    · rw [listNatMaximum, Nat.max_eq_left first]
      exact List.mem_cons_self
    · have bigger : a ≤ listNatMaximum ns := by omega
      have tailPositive : 0 < listNatMaximum ns := by omega
      rw [listNatMaximum, Nat.max_eq_right bigger]
      exact List.mem_cons.mpr (Or.inr (ih tailPositive))

theorem list_nat_maximum_zero_map (labels : List V) :
    listNatMaximum (labels.map (fun _ => 0)) = 0 := by
  induction labels with
  | nil => rfl
  | cons a labels ih => simp only [List.map_cons, listNatMaximum, ih, Nat.max_self]

noncomputable def dagDepthBody (listing : FiniteListing V) (E : V → V → Prop)
    (v : V) (previous : ∀ u, E u v → Nat) : Nat := by
  classical
  exact listNatMaximum (listing.elements.map (fun u => if edge : E u v then previous u edge + 1 else 0))

noncomputable def DAGDepth (listing : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) : V → Nat :=
  (finite_acyclic_wellFounded listing.elements listing.complete acyclic).fix (dagDepthBody listing E)

theorem dag_depth_equation (listing : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) (v : V) :
    DAGDepth listing acyclic v = dagDepthBody listing E v (fun u _ => DAGDepth listing acyclic u) :=
  WellFounded.fix_eq _ _ _

theorem dag_depth_edge (listing : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) {a b : V} (edge : E a b) :
    DAGDepth listing acyclic a + 1 ≤ DAGDepth listing acyclic b := by
  classical
  rw [dag_depth_equation listing acyclic b]
  unfold dagDepthBody
  apply list_nat_maximum_member
  exact List.mem_map.mpr ⟨a, listing.complete a, by simp [edge]⟩

theorem acyclic_flow_source {E : V → V → Prop} {root : V}
    (acyclic : Acyclic E) (flow : Flow E root) : Source E root :=
  fun u edge => acyclic u root edge (flow u)

theorem dag_depth_source (listing : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) {root : V} (source : Source E root) : DAGDepth listing acyclic root = 0 := by
  classical
  rw [dag_depth_equation listing acyclic root]
  unfold dagDepthBody
  have entries : (listing.elements.map (fun u =>
      if edge : E u root then DAGDepth listing acyclic u + 1 else 0)) =
      listing.elements.map (fun _ => 0) := by
    apply List.map_congr_left
    intro u _
    rw [dif_neg (source u)]
  rw [entries, list_nat_maximum_zero_map]

theorem dag_depth_positive_predecessor (listing : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) {v : V} (positive : 0 < DAGDepth listing acyclic v) :
    ∃ u, E u v ∧ DAGDepth listing acyclic v = DAGDepth listing acyclic u + 1 := by
  classical
  rw [dag_depth_equation listing acyclic v] at positive
  unfold dagDepthBody at positive
  obtain ⟨u, _, maximum⟩ := List.mem_map.mp (list_nat_maximum_positive positive)
  by_cases edge : E u v
  · refine ⟨u, edge, ?_⟩
    rw [dag_depth_equation listing acyclic v]
    unfold dagDepthBody
    symm
    simpa only [dif_pos edge] using maximum
  · simp only [dif_neg edge] at maximum
    rw [← maximum] at positive
    exact False.elim (Nat.lt_irrefl 0 positive)

theorem dag_walk_depth_bound (listing : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) {a b : V} {xs : List V} (walk : Walk E a xs b) :
    DAGDepth listing acyclic a + xs.length ≤ DAGDepth listing acyclic b := by
  induction walk with
  | nil => simp
  | @cons a c b xs edge _ ih =>
    have increase := dag_depth_edge listing acyclic edge
    simp only [List.length_cons]
    omega

theorem dag_depth_attained (listing : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) {root : V} (flow : Flow E root) (target : V) :
    ∃ xs, Path E root xs target ∧ xs.length = DAGDepth listing acyclic target := by
  apply (finite_acyclic_wellFounded listing.elements listing.complete acyclic).induction target
  intro v ih
  by_cases atRoot : v = root
  · subst v
    exact ⟨[], .nil, (dag_depth_source listing acyclic (acyclic_flow_source acyclic flow)).symm⟩
  · obtain ⟨ws, walk⟩ := reach_has_walk (flow v)
    have nonempty : ws ≠ [] := by
      intro empty
      subst ws
      cases walk
      exact atRoot rfl
    obtain ⟨u, _, edge⟩ := walk_last_edge walk nonempty
    have positive : 0 < DAGDepth listing acyclic v := by
      have lower := dag_depth_edge listing acyclic edge
      omega
    obtain ⟨a, av, depth⟩ := dag_depth_positive_predecessor listing acyclic positive
    obtain ⟨xs, path, size⟩ := ih a av
    refine ⟨xs ++ [a], acyclic_walk_is_path acyclic
      (walk_append (path_to_walk path) (.cons av .nil)), ?_⟩
    simp only [List.length_append, List.length_singleton, size]
    exact depth.symm

/-- Every finite fed DAG has a canonical longest-path rank, and each
non-root vertex has an incoming edge from the immediately preceding rank. -/
theorem dag_longest_path_layers (listing : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) {root : V} (flow : Flow E root) :
    DAGDepth listing acyclic root = 0 ∧
      (∀ a b, E a b → DAGDepth listing acyclic a < DAGDepth listing acyclic b) ∧
      (∀ v, v ≠ root → ∃ u, E u v ∧ DAGDepth listing acyclic v = DAGDepth listing acyclic u + 1) ∧
      (∀ v, (∀ xs, Path E root xs v → xs.length ≤ DAGDepth listing acyclic v) ∧
        ∃ xs, Path E root xs v ∧ xs.length = DAGDepth listing acyclic v) := by
  refine ⟨dag_depth_source listing acyclic (acyclic_flow_source acyclic flow), ?_, ?_, ?_⟩
  · intro a b edge
    have lower := dag_depth_edge listing acyclic edge
    omega
  · intro v different
    obtain ⟨xs, path, size⟩ := dag_depth_attained listing acyclic flow v
    have nonempty : xs ≠ [] := by
      intro empty
      subst xs
      cases path
      exact different rfl
    have positive : 0 < DAGDepth listing acyclic v := by
      have lengthPositive := List.length_pos_iff.mpr nonempty
      omega
    exact dag_depth_positive_predecessor listing acyclic positive
  · intro v
    refine ⟨fun xs path => ?_, dag_depth_attained listing acyclic flow v⟩
    have bound := dag_walk_depth_bound listing acyclic (path_to_walk path)
    omega

theorem dag_longest_path_rank_unique (listing : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) {root : V} (flow : Flow E root) (rank : V → Nat)
    (bounds : ∀ v xs, Path E root xs v → xs.length ≤ rank v)
    (attained : ∀ v, ∃ xs, Path E root xs v ∧ xs.length = rank v) : rank = DAGDepth listing acyclic := by
  funext v
  obtain ⟨xs, path, size⟩ := dag_depth_attained listing acyclic flow v
  obtain ⟨ys, other, otherSize⟩ := attained v
  have first := bounds v xs path
  have second := dag_walk_depth_bound listing acyclic (path_to_walk other)
  omega

theorem dag_depth_zero_iff (listing : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) {root : V} (flow : Flow E root) (v : V) :
    DAGDepth listing acyclic v = 0 ↔ v = root := by
  constructor
  · intro zero
    by_cases same : v = root
    · exact same
    · obtain ⟨u, _, next⟩ := (dag_longest_path_layers listing acyclic flow).2.2.1 v same
      omega
  · intro same
    subst v
    exact dag_depth_source listing acyclic (acyclic_flow_source acyclic flow)

theorem dag_depth_listing_independent (first second : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) {root : V} (flow : Flow E root) :
    DAGDepth first acyclic = DAGDepth second acyclic :=
  dag_longest_path_rank_unique second acyclic flow (DAGDepth first acyclic)
    (fun v xs path => (dag_longest_path_layers first acyclic flow).2.2.2 v |>.1 xs path)
    (dag_depth_attained first acyclic flow)

end ReducibleFlow.Formal

